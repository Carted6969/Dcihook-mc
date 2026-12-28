package com.carted.dchook;

import com.google.gson.Gson;
import com.google.gson.GsonBuilder;
import com.google.gson.JsonObject;
import com.google.gson.JsonParser;
import com.mojang.blaze3d.platform.NativeImage;
import com.mojang.brigadier.arguments.IntegerArgumentType;
import com.mojang.brigadier.arguments.StringArgumentType;
import net.fabricmc.api.ClientModInitializer;
import net.fabricmc.fabric.api.client.command.v2.ClientCommandRegistrationCallback;
import net.fabricmc.fabric.api.client.command.v2.ClientCommands;
import net.fabricmc.fabric.api.client.event.lifecycle.v1.ClientTickEvents;
import net.fabricmc.fabric.api.client.networking.v1.ClientPlayConnectionEvents;
import net.fabricmc.fabric.api.client.rendering.v1.hud.HudElementRegistry;
import net.fabricmc.loader.api.FabricLoader;
import net.minecraft.ChatFormatting;
import net.minecraft.client.Minecraft;
import net.minecraft.client.Screenshot;
import net.minecraft.client.gui.GuiGraphicsExtractor;
import net.minecraft.client.gui.components.Button;
import net.minecraft.client.gui.screens.Screen;
import net.minecraft.client.renderer.RenderPipelines;
import net.minecraft.client.renderer.texture.DynamicTexture;
import net.minecraft.network.chat.ClickEvent;
import net.minecraft.network.chat.Component;
import net.minecraft.network.chat.HoverEvent;
import net.minecraft.network.chat.MutableComponent;
import net.minecraft.network.chat.Style;
import net.minecraft.resources.Identifier;
import org.lwjgl.stb.STBIWriteCallback;
import org.lwjgl.stb.STBImage;
import org.lwjgl.stb.STBImageWrite;
import org.lwjgl.system.MemoryStack;
import org.lwjgl.system.MemoryUtil;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.net.URI;
import java.net.http.HttpClient;
import java.net.http.WebSocket;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.IntBuffer;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Duration;
import java.util.ArrayList;
import java.util.Base64;
import java.util.List;
import java.util.Map;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.CompletionStage;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.Consumer;
import java.util.function.Supplier;

public class DchookClientMod implements ClientModInitializer {
    private static final Logger LOGGER = LoggerFactory.getLogger("dchook");
    private static final Gson GSON = new GsonBuilder().setPrettyPrinting().create();
    private static final Path CONFIG_PATH = FabricLoader.getInstance().getConfigDir().resolve("dchook.json");

    // Binary WebSocket frame types (9-byte header: [type(1B) | id(4B BE) | frameIdx(4B BE) | jpeg...])
    private static final byte BIN_MC_VIDEO_FRAME = 0x01;
    private static final byte BIN_DC_VIDEO_FRAME = 0x02;

    private static final int RECORD_DURATION_SEC = 5;
    private static final int RECORD_MAX_W = 1280;
    private static final int RECORD_MAX_H = 720;
    private static final int RECORD_JPEG_QUALITY = 84;
    private static final int MAX_IN_FLIGHT_CAPTURES = 4;

    public static class Config {
        public String wsUrl = "";
        public String secret = "";
        public String prefix = "[Discord]";
        public String discordView = "on";
        public boolean allowRemoteCapture = true;
        public int videoFps = 30; // 30 or 60
    }

    private static class CachedVideo {
        final int streamId;
        final String attachId;
        final int attachIndex;
        final String author;
        final String name;
        final int totalCount;
        final int width;
        final int height;
        final int fps;
        volatile int expectedFrames;
        volatile boolean complete = false;

        final List<byte[]> jpegFrames = new ArrayList<>();
        final ConcurrentHashMap<Integer, int[]> decodedArgb = new ConcurrentHashMap<>();
        final ConcurrentHashMap<Integer, Boolean> decodingInProgress = new ConcurrentHashMap<>();

        CachedVideo(int streamId, String attachId, int attachIndex, String author, String name,
                    int totalCount, int width, int height, int fps, int expectedFrames) {
            this.streamId = streamId;
            this.attachId = attachId;
            this.attachIndex = attachIndex;
            this.author = author;
            this.name = name;
            this.totalCount = totalCount;
            this.width = width;
            this.height = height;
            this.fps = Math.max(1, fps);
            this.expectedFrames = Math.max(1, expectedFrames);
        }

        synchronized void setJpegFrame(int idx, byte[] jpeg) {
            while (jpegFrames.size() <= idx) {
                jpegFrames.add(null);
            }
            jpegFrames.set(idx, jpeg);
        }

        synchronized byte[] getJpegFrame(int idx) {
            if (idx < 0 || idx >= jpegFrames.size()) return null;
            return jpegFrames.get(idx);
        }

        synchronized int size() {
            return jpegFrames.size();
        }

        synchronized int loadedCount() {
            int c = 0;
            for (byte[] f : jpegFrames) {
                if (f != null) c++;
            }
            return c;
        }

        void clearDecoded() {
            decodedArgb.clear();
            decodingInProgress.clear();
        }
    }

    private static Config config = new Config();
    private static final HttpClient HTTP = HttpClient.newBuilder()
        .connectTimeout(Duration.ofSeconds(10))
        .build();

    // Dedicated executors: serialized WS sender, parallel JPEG encoder, smooth video pre-decoder
    private static final ExecutorService SEND_EXEC = Executors.newSingleThreadExecutor(r -> {
        Thread t = new Thread(r, "dchook-ws-send");
        t.setDaemon(true);
        return t;
    });
    private static final ExecutorService ENCODE_EXEC = Executors.newFixedThreadPool(3, r -> {
        Thread t = new Thread(r, "dchook-encode");
        t.setDaemon(true);
        return t;
    });
    private static final ExecutorService DECODE_EXEC = Executors.newFixedThreadPool(2, r -> {
        Thread t = new Thread(r, "dchook-decode");
        t.setDaemon(true);
        return t;
    });

    private static volatile WebSocket ws;
    private static volatile boolean connecting = false;
    private static long lastAttemptMs = 0;
    private static long tickCounter = 0;

    // Attachment viewer state
    private static final Map<String, Integer> attachCounts = new ConcurrentHashMap<>();
    private static final Map<String, byte[]> imageCache = new ConcurrentHashMap<>();
    private static final Map<String, String> imageNames = new ConcurrentHashMap<>();
    private static final Map<String, String> imageAuthors = new ConcurrentHashMap<>();
    private static final Map<Integer, CachedVideo> streamsById = new ConcurrentHashMap<>();
    private static final Map<String, CachedVideo> videosByKey = new ConcurrentHashMap<>();
    private static final AtomicInteger textureSeq = new AtomicInteger(0);
    private static volatile MediaViewerScreen activeViewer = null;

    // 720p 30/60fps recording state (driven by render-frame HUD hook, NOT 20 TPS tick)
    private static final AtomicInteger jobSeq = new AtomicInteger(1);
    private static volatile boolean recordingVideo = false;
    private static volatile int recJobNum = 0;
    private static volatile int recWidth = 1280;
    private static volatile int recHeight = 720;
    private static volatile int recTargetFps = 30;
    private static volatile int recMaxFrames = 150;
    private static volatile int recFrameIndex = 0;
    private static volatile long recStartNs = 0L;
    private static volatile long recEndNs = 0L;
    private static volatile long recNextFrameNs = 0L;
    private static volatile long recFrameIntervalNs = 33_333_333L;
    private static final AtomicInteger recInFlightGpu = new AtomicInteger(0);
    private static final AtomicInteger recPendingUploads = new AtomicInteger(0);
    private static final AtomicBoolean recEndSent = new AtomicBoolean(false);
    private static volatile boolean recCaptureDone = false;

    // MC 26.3 compatible screenshot / main render target lookup (cached once)
    private static volatile Method cachedTakeScreenshotMethod = null;
    private static volatile int cachedTakeScreenshotMode = 0; // 1=(Consumer), 2=(Target,Consumer), 3=(Target,int,Consumer)
    private static volatile Supplier<Object> cachedTargetSupplier = null;
    private static volatile boolean screenshotLookupFailed = false;

    @Override
    public void onInitializeClient() {
        loadConfig();

        ClientCommandRegistrationCallback.EVENT.register((dispatcher, registryAccess) -> {
            dispatcher.register(ClientCommands.literal("dchook-msg")
                .then(ClientCommands.argument("text", StringArgumentType.greedyString()).executes(ctx -> {
                    String text = StringArgumentType.getString(ctx, "text");
                    JsonObject pkt = new JsonObject();
                    pkt.addProperty("type", "chat");
                    pkt.addProperty("text", text);
                    sendPacket(pkt);
                    return 1;
                })));

            dispatcher.register(ClientCommands.literal("dchook-view")
                .then(ClientCommands.argument("mode", StringArgumentType.word()).executes(ctx -> {
                    String mode = StringArgumentType.getString(ctx, "mode").toLowerCase();
                    if (!"on".equals(mode) && !"off".equals(mode)) {
                        localMsg("Use: /dchook-view on or /dchook-view off");
                        return 0;
                    }
                    config.discordView = mode;
                    saveConfig();
                    localMsg("Discord view: " + mode);
                    return 1;
                })));

            dispatcher.register(ClientCommands.literal("dchook-fps")
                .then(ClientCommands.argument("fps", IntegerArgumentType.integer(30, 60)).executes(ctx -> {
                    int requested = IntegerArgumentType.getInteger(ctx, "fps");
                    int chosen = requested >= 45 ? 60 : 30;
                    config.videoFps = chosen;
                    saveConfig();
                    localMsg("Video quality set to 720p @ " + chosen + " FPS.");
                    return 1;
                })));

            dispatcher.register(ClientCommands.literal("dchook-capture")
                .executes(ctx -> {
                    captureAndSend("");
                    return 1;
                })
                .then(ClientCommands.argument("caption", StringArgumentType.greedyString()).executes(ctx -> {
                    captureAndSend(StringArgumentType.getString(ctx, "caption"));
                    return 1;
                })));

            dispatcher.register(ClientCommands.literal("dchook-video")
                .executes(ctx -> {
                    startVideoRecording("");
                    return 1;
                })
                .then(ClientCommands.argument("caption", StringArgumentType.greedyString()).executes(ctx -> {
                    startVideoRecording(StringArgumentType.getString(ctx, "caption"));
                    return 1;
                })));

            dispatcher.register(ClientCommands.literal("dchook-open")
                .then(ClientCommands.argument("id", StringArgumentType.word()).executes(ctx -> {
                    openAttachmentViewer(StringArgumentType.getString(ctx, "id"));
                    return 1;
                })));
        });

        ClientPlayConnectionEvents.JOIN.register((handler, sender, client) -> {
            loadConfig();
            if (ws != null) {
                sendAuth();
            } else {
                connectIfNeeded();
            }
        });

        ClientTickEvents.END_CLIENT_TICK.register(client -> {
            tickCounter++;
            if (tickCounter % 40 == 0) {
                connectIfNeeded();
            }
        });

        // Per-render-frame hook enables genuine 30 FPS / 60 FPS video capture
        HudElementRegistry.addLast(
            Identifier.fromNamespaceAndPath("dchook", "frame_capture"),
            (graphics, deltaTracker) -> {
                if (recordingVideo) {
                    onRenderFrameCapture(Minecraft.getInstance());
                }
            }
        );

        connectIfNeeded();
    }

    private static void loadConfig() {
        Config loaded = new Config();
        if (Files.exists(CONFIG_PATH)) {
            try {
                Config parsed = GSON.fromJson(Files.readString(CONFIG_PATH), Config.class);
                if (parsed != null) loaded = parsed;
            } catch (Exception e) {
                LOGGER.warn("[DCHook] Could not read config: {}", e.getMessage());
            }
        }
        if (loaded.wsUrl == null) loaded.wsUrl = "";
        if (loaded.secret == null) loaded.secret = "";
        if (loaded.prefix == null || loaded.prefix.isBlank()) loaded.prefix = "[Discord]";
        if (loaded.discordView == null) loaded.discordView = "on";
        loaded.videoFps = (loaded.videoFps >= 45) ? 60 : 30;
        config = loaded;
        saveConfig();
    }

    private static void saveConfig() {
        try {
            Files.createDirectories(CONFIG_PATH.getParent());
            Files.writeString(CONFIG_PATH, GSON.toJson(config));
        } catch (IOException e) {
            LOGGER.warn("[DCHook] Could not save config: {}", e.getMessage());
        }
    }

    private static void connectIfNeeded() {
        if (ws != null || connecting) return;
        long now = System.currentTimeMillis();
        if (now - lastAttemptMs < 5000) return;
        lastAttemptMs = now;

        if (config.wsUrl == null || config.wsUrl.isBlank()) return;

        connecting = true;
        HTTP.newWebSocketBuilder()
            .connectTimeout(Duration.ofSeconds(10))
            .buildAsync(URI.create(config.wsUrl.trim()), new SocketListener())
            .whenComplete((socket, err) -> {
                connecting = false;
                if (err != null) {
                    LOGGER.warn("[DCHook] Connection failed: {}", err.getMessage());
                    ws = null;
                    return;
                }
                ws = socket;
                sendAuth();
            });
    }

    private static void sendAuth() {
        Minecraft mc = Minecraft.getInstance();
        String playerName = mc.player != null ? mc.player.getName().getString() : mc.getUser().getName();
        JsonObject pkt = new JsonObject();
        pkt.addProperty("type", "auth");
        pkt.addProperty("secret", config.secret);
        pkt.addProperty("player", playerName);
        sendPacket(pkt);
    }

    private static boolean sendPacket(JsonObject obj) {
        WebSocket socket = ws;
        if (socket == null) {
            localMsg("Not connected to bridge.");
            return false;
        }
        String payload = obj.toString();
        SEND_EXEC.execute(() -> {
            WebSocket s = ws;
            if (s == null) return;
            try {
                s.sendText(payload, true).join();
            } catch (Exception e) {
                LOGGER.warn("[DCHook] Send text failed: {}", e.getMessage());
                ws = null;
            }
        });
        return true;
    }

    private static void sendBinaryPacket(byte typeByte, int idNum, int frameIdx, byte[] jpegBytes) {
        byte[] pkt = new byte[9 + jpegBytes.length];
        pkt[0] = typeByte;
        pkt[1] = (byte) (idNum >>> 24);
        pkt[2] = (byte) (idNum >>> 16);
        pkt[3] = (byte) (idNum >>> 8);
        pkt[4] = (byte) idNum;
        pkt[5] = (byte) (frameIdx >>> 24);
        pkt[6] = (byte) (frameIdx >>> 16);
        pkt[7] = (byte) (frameIdx >>> 8);
        pkt[8] = (byte) frameIdx;
        System.arraycopy(jpegBytes, 0, pkt, 9, jpegBytes.length);

        SEND_EXEC.execute(() -> {
            WebSocket s = ws;
            if (s == null) return;
            try {
                s.sendBinary(ByteBuffer.wrap(pkt), true).join();
            } catch (Exception e) {
                LOGGER.warn("[DCHook] Send binary failed: {}", e.getMessage());
                ws = null;
            }
        });
    }

    private static boolean takeScreenshotCompat(Minecraft mc, Consumer<NativeImage> callback) {
        if (cachedTakeScreenshotMethod == null && !screenshotLookupFailed) {
            resolveScreenshotApi(mc);
        }
        Method m = cachedTakeScreenshotMethod;
        if (m == null) {
            LOGGER.error("[DCHook] Could not locate Screenshot.takeScreenshot on this Minecraft version.");
            return false;
        }
        try {
            if (cachedTakeScreenshotMode == 1) {
                m.invoke(null, callback);
                return true;
            }
            Object target = cachedTargetSupplier != null ? cachedTargetSupplier.get() : null;
            if (target == null) {
                LOGGER.warn("[DCHook] Main render target was null; skipping frame.");
                return false;
            }
            if (cachedTakeScreenshotMode == 2) {
                m.invoke(null, target, callback);
                return true;
            }
            if (cachedTakeScreenshotMode == 3) {
                m.invoke(null, target, 1, callback);
                return true;
            }
            return false;
        } catch (Exception e) {
            LOGGER.warn("[DCHook] Screenshot invoke failed: {}", e.getMessage());
            return false;
        }
    }

    private static synchronized void resolveScreenshotApi(Minecraft mc) {
        if (cachedTakeScreenshotMethod != null) return;

        Method m1 = null;
        Method m2 = null;
        Method m3 = null;

        for (Method m : Screenshot.class.getMethods()) {
            if (!Modifier.isStatic(m.getModifiers())) continue;
            if (!"takeScreenshot".equals(m.getName())) continue;
            Class<?>[] params = m.getParameterTypes();
            if (params.length == 1 && params[0] == Consumer.class) {
                m1 = m;
            } else if (params.length == 2 && params[1] == Consumer.class) {
                m2 = m;
            } else if (params.length == 3 && params[1] == int.class && params[2] == Consumer.class) {
                m3 = m;
            }
        }

        if (m1 != null) {
            cachedTakeScreenshotMethod = m1;
            cachedTakeScreenshotMode = 1;
            LOGGER.info("[DCHook] Using Screenshot.takeScreenshot(Consumer)");
            return;
        }

        Method chosen = m2 != null ? m2 : m3;
        int mode = m2 != null ? 2 : 3;
        if (chosen == null) {
            screenshotLookupFailed = true;
            LOGGER.error("[DCHook] No compatible Screenshot.takeScreenshot overload found.");
            return;
        }

        Class<?> targetType = chosen.getParameterTypes()[0];
        Supplier<Object> supplier = findTargetSupplier(mc, targetType);
        if (supplier == null) {
            // If takeScreenshot expects a GpuTexture / GpuTextureView, resolve via RenderTarget first
            try {
                Class<?> rtClass = Class.forName("com.mojang.blaze3d.pipeline.RenderTarget");
                if (rtClass != targetType) {
                    Supplier<Object> rtSupplier = findDirectSupplier(mc, rtClass);
                    if (rtSupplier != null) {
                        Object sampleRt = rtSupplier.get();
                        if (sampleRt != null) {
                            Method bestGetter = null;
                            int bestScore = Integer.MIN_VALUE;
                            for (Method gm : sampleRt.getClass().getMethods()) {
                                if (gm.getParameterCount() != 0 || Modifier.isStatic(gm.getModifiers())) continue;
                                if (!targetType.isAssignableFrom(gm.getReturnType())) continue;
                                String n = gm.getName().toLowerCase();
                                int sc = n.contains("color") ? 50 : (n.contains("depth") ? -50 : 10);
                                if (sc > bestScore) {
                                    bestScore = sc;
                                    bestGetter = gm;
                                }
                            }
                            if (bestGetter != null) {
                                final Method getter = bestGetter;
                                supplier = () -> {
                                    try {
                                        Object rt = rtSupplier.get();
                                        return rt != null ? getter.invoke(rt) : null;
                                    } catch (Exception e) {
                                        return null;
                                    }
                                };
                            }
                        }
                    }
                }
            } catch (Exception ignored) {}
        }

        if (supplier == null) {
            screenshotLookupFailed = true;
            LOGGER.error("[DCHook] Found Screenshot.takeScreenshot({}) but could not locate target supplier.", targetType.getName());
            return;
        }

        cachedTargetSupplier = supplier;
        cachedTakeScreenshotMethod = chosen;
        cachedTakeScreenshotMode = mode;
        LOGGER.info("[DCHook] Resolved Screenshot.takeScreenshot({}) cleanly.", targetType.getSimpleName());
    }

    private static Supplier<Object> findTargetSupplier(Minecraft mc, Class<?> targetType) {
        return findDirectSupplier(mc, targetType);
    }

    private static Supplier<Object> findDirectSupplier(Minecraft mc, Class<?> targetType) {
        final Supplier<Object>[] best = new Supplier[1];
        final int[] bestScore = new int[] { Integer.MIN_VALUE };

        scanObjectForTarget(mc, targetType, 30, best, bestScore);

        try {
            Class<?> rsClass = Class.forName("com.mojang.blaze3d.systems.RenderSystem");
            scanStaticForTarget(rsClass, targetType, 25, best, bestScore);
        } catch (Exception ignored) {}

        // 1 level deep into Minecraft sub-objects (gameRenderer, window, levelRenderer, etc.)
        for (Class<?> c = mc.getClass(); c != null && c != Object.class; c = c.getSuperclass()) {
            for (Field f : c.getDeclaredFields()) {
                if (Modifier.isStatic(f.getModifiers())) continue;
                try {
                    f.setAccessible(true);
                    Object sub = f.get(mc);
                    if (sub == null) continue;
                    String pkg = sub.getClass().getName();
                    if (!pkg.startsWith("net.minecraft.") && !pkg.startsWith("com.mojang.")) continue;
                    String fn = f.getName().toLowerCase();
                    int bonus = (fn.contains("render") || fn.contains("window") || fn.contains("main") || fn.contains("gpu")) ? 20 : 5;
                    scanObjectForTarget(sub, targetType, bonus, best, bestScore);
                } catch (Exception ignored) {}
            }
        }

        return best[0];
    }

    private static int scoreTargetCandidate(String name, Object sampleVal, int baseBonus) {
        int score = baseBonus;
        String simple = sampleVal.getClass().getSimpleName().toLowerCase();
        String lower = name.toLowerCase();
        if ("maintarget".equals(simple)) score += 120;
        else if (simple.contains("main")) score += 60;
        if (lower.contains("main")) score += 60;
        if (lower.contains("color") || lower.contains("screen") || lower.contains("window") || lower.contains("backbuffer")) {
            score += 20;
        }
        if (lower.contains("outline") || lower.contains("entity") || lower.contains("weather")
            || lower.contains("cloud") || lower.contains("item") || lower.contains("particle")
            || lower.contains("translucent") || lower.contains("depth") || lower.contains("shadow")) {
            score -= 80;
        }
        return score;
    }

    private static void scanObjectForTarget(Object holder, Class<?> targetType, int baseBonus,
                                            Supplier<Object>[] best, int[] bestScore) {
        if (holder == null) return;
        for (Method m : holder.getClass().getMethods()) {
            if (m.getParameterCount() != 0 || Modifier.isStatic(m.getModifiers())) continue;
            if (!targetType.isAssignableFrom(m.getReturnType())) continue;
            try {
                Object val = m.invoke(holder);
                if (val == null || !targetType.isInstance(val)) continue;
                int score = scoreTargetCandidate(m.getName(), val, baseBonus + 5);
                if (score > bestScore[0]) {
                    bestScore[0] = score;
                    final Method chosen = m;
                    best[0] = () -> {
                        try {
                            return chosen.invoke(holder);
                        } catch (Exception e) {
                            return null;
                        }
                    };
                }
            } catch (Exception ignored) {}
        }

        for (Class<?> c = holder.getClass(); c != null && c != Object.class; c = c.getSuperclass()) {
            for (Field f : c.getDeclaredFields()) {
                if (Modifier.isStatic(f.getModifiers())) continue;
                if (!targetType.isAssignableFrom(f.getType())) continue;
                try {
                    f.setAccessible(true);
                    Object val = f.get(holder);
                    if (val == null || !targetType.isInstance(val)) continue;
                    int score = scoreTargetCandidate(f.getName(), val, baseBonus);
                    if (score > bestScore[0]) {
                        bestScore[0] = score;
                        final Field chosen = f;
                        best[0] = () -> {
                            try {
                                return chosen.get(holder);
                            } catch (Exception e) {
                                return null;
                            }
                        };
                    }
                } catch (Exception ignored) {}
            }
        }
    }

    private static void scanStaticForTarget(Class<?> holderClass, Class<?> targetType, int baseBonus,
                                            Supplier<Object>[] best, int[] bestScore) {
        for (Method m : holderClass.getMethods()) {
            if (m.getParameterCount() != 0 || !Modifier.isStatic(m.getModifiers())) continue;
            if (!targetType.isAssignableFrom(m.getReturnType())) continue;
            try {
                Object val = m.invoke(null);
                if (val == null || !targetType.isInstance(val)) continue;
                int score = scoreTargetCandidate(m.getName(), val, baseBonus + 5);
                if (score > bestScore[0]) {
                    bestScore[0] = score;
                    final Method chosen = m;
                    best[0] = () -> {
                        try {
                            return chosen.invoke(null);
                        } catch (Exception e) {
                            return null;
                        }
                    };
                }
            } catch (Exception ignored) {}
        }
        for (Field f : holderClass.getDeclaredFields()) {
            if (!Modifier.isStatic(f.getModifiers())) continue;
            if (!targetType.isAssignableFrom(f.getType())) continue;
            try {
                f.setAccessible(true);
                Object val = f.get(null);
                if (val == null || !targetType.isInstance(val)) continue;
                int score = scoreTargetCandidate(f.getName(), val, baseBonus);
                if (score > bestScore[0]) {
                    bestScore[0] = score;
                    final Field chosen = f;
                    best[0] = () -> {
                        try {
                            return chosen.get(null);
                        } catch (Exception e) {
                            return null;
                        }
                    };
                }
            } catch (Exception ignored) {}
        }
    }

    private static void captureAndSend(String caption) {
        Minecraft mc = Minecraft.getInstance();
        mc.execute(() -> takeScreenshotCompat(mc, image -> {
            ENCODE_EXEC.execute(() -> {
                try (NativeImage img = image) {
                    Path tmp = Files.createTempFile("dchook-cap-", ".png");
                    img.writeToFile(tmp);
                    byte[] bytes = Files.readAllBytes(tmp);
                    Files.deleteIfExists(tmp);

                    JsonObject pkt = new JsonObject();
                    pkt.addProperty("type", "capture");
                    pkt.addProperty("caption", caption == null ? "" : caption);
                    pkt.addProperty("image", Base64.getEncoder().encodeToString(bytes));
                    sendPacket(pkt);
                } catch (Exception e) {
                    LOGGER.warn("[DCHook] Screenshot failed: {}", e.getMessage());
                }
            });
        }));
    }

    // ============================================================
    // 720p @ 30 / 60 FPS Minecraft Video Recording
    // ============================================================
    private static void startVideoRecording(String caption) {
        if (ws == null) {
            localMsg("Not connected to bridge.");
            return;
        }
        if (recordingVideo) {
            localMsg("Already recording a video.");
            return;
        }
        Minecraft mc = Minecraft.getInstance();
        mc.execute(() -> {
            if (mc.player == null) return;
            int srcW = Math.max(2, mc.getWindow().getWidth());
            int srcH = Math.max(2, mc.getWindow().getHeight());
            double scale = Math.min(1.0, Math.min((double) RECORD_MAX_W / srcW, (double) RECORD_MAX_H / srcH));
            int outW = Math.max(16, ((int) Math.round(srcW * scale)) & ~1);
            int outH = Math.max(16, ((int) Math.round(srcH * scale)) & ~1);
            int fps = config.videoFps >= 45 ? 60 : 30;

            int jobNum = jobSeq.getAndIncrement();
            long nowNs = System.nanoTime();

            recJobNum = jobNum;
            recWidth = outW;
            recHeight = outH;
            recTargetFps = fps;
            recMaxFrames = fps * RECORD_DURATION_SEC;
            recFrameIndex = 0;
            recStartNs = nowNs;
            recEndNs = nowNs + (RECORD_DURATION_SEC * 1_000_000_000L);
            recFrameIntervalNs = 1_000_000_000L / fps;
            recNextFrameNs = nowNs;
            recInFlightGpu.set(0);
            recPendingUploads.set(0);
            recEndSent.set(false);
            recCaptureDone = false;

            JsonObject startPkt = new JsonObject();
            startPkt.addProperty("type", "video_start");
            startPkt.addProperty("jobNum", jobNum);
            startPkt.addProperty("width", outW);
            startPkt.addProperty("height", outH);
            startPkt.addProperty("fps", fps);
            startPkt.addProperty("caption", caption == null ? "" : caption);
            if (!sendPacket(startPkt)) return;

            recordingVideo = true;
            localMsg("Recording " + RECORD_DURATION_SEC + "s clip (" + outW + "x" + outH + " @ " + fps + "fps)...");
        });
    }

    private static void onRenderFrameCapture(Minecraft mc) {
        if (!recordingVideo || mc.player == null) return;
        long nowNs = System.nanoTime();

        if (nowNs >= recEndNs || recFrameIndex >= recMaxFrames) {
            finishCapturePhase();
            return;
        }

        if (nowNs < recNextFrameNs) return;
        if (recInFlightGpu.get() >= MAX_IN_FLIGHT_CAPTURES) return;

        final int idx = recFrameIndex++;
        final int curJob = recJobNum;
        final int outW = recWidth;
        final int outH = recHeight;

        recNextFrameNs = nowNs + recFrameIntervalNs;
        recInFlightGpu.incrementAndGet();
        recPendingUploads.incrementAndGet();

        boolean dispatched = takeScreenshotCompat(mc, image -> {
            recInFlightGpu.decrementAndGet();
            ENCODE_EXEC.execute(() -> {
                try (NativeImage img = image) {
                    byte[] jpeg = encodeNativeImageToJpeg(img, outW, outH, RECORD_JPEG_QUALITY);
                    if (jpeg != null && jpeg.length > 0) {
                        sendBinaryPacket(BIN_MC_VIDEO_FRAME, curJob, idx, jpeg);
                    }
                } catch (Exception e) {
                    LOGGER.warn("[DCHook] Video frame {} encode error: {}", idx, e.getMessage());
                } finally {
                    if (recPendingUploads.decrementAndGet() == 0 && recCaptureDone) {
                        sendVideoEndOnce(curJob);
                    }
                }
            });
        });
        if (!dispatched) {
            recInFlightGpu.decrementAndGet();
            if (recPendingUploads.decrementAndGet() == 0 && recCaptureDone) {
                sendVideoEndOnce(curJob);
            }
        }

        if (recFrameIndex >= recMaxFrames) {
            finishCapturePhase();
        }
    }

    private static void finishCapturePhase() {
        recordingVideo = false;
        recCaptureDone = true;
        if (recPendingUploads.get() == 0) {
            sendVideoEndOnce(recJobNum);
        }
    }

    private static void sendVideoEndOnce(int jobNum) {
        if (!recEndSent.compareAndSet(false, true)) return;
        double elapsedSec = Math.max(0.5, (System.nanoTime() - recStartNs) / 1_000_000_000.0);
        // Clamp actual FPS near target so playback speed matches real time accurately
        double actualFps = Math.max(5.0, Math.min(recTargetFps, recFrameIndex / elapsedSec));

        JsonObject endPkt = new JsonObject();
        endPkt.addProperty("type", "video_end");
        endPkt.addProperty("jobNum", jobNum);
        endPkt.addProperty("actualFps", actualFps);
        sendPacket(endPkt);
    }

    // Native C JPEG encode via LWJGL STBImageWrite with bilinear downscaling
    private static byte[] encodeNativeImageToJpeg(NativeImage img, int outW, int outH, int quality) {
        int srcW = img.getWidth();
        int srcH = img.getHeight();
        ByteBuffer rgbBuf = MemoryUtil.memAlloc(outW * outH * 3);
        try {
            if (srcW == outW && srcH == outH) {
                for (int y = 0; y < outH; y++) {
                    for (int x = 0; x < outW; x++) {
                        int argb = img.getPixel(x, y);
                        rgbBuf.put((byte) ((argb >>> 16) & 0xFF));
                        rgbBuf.put((byte) ((argb >>> 8) & 0xFF));
                        rgbBuf.put((byte) (argb & 0xFF));
                    }
                }
            } else {
                // Fast 2x2 bilinear filter for crisp 720p downscale
                float xRatio = (float) (srcW - 1) / Math.max(1, outW - 1);
                float yRatio = (float) (srcH - 1) / Math.max(1, outH - 1);
                for (int y = 0; y < outH; y++) {
                    float fy = y * yRatio;
                    int y0 = (int) fy;
                    int y1 = Math.min(srcH - 1, y0 + 1);
                    float dy = fy - y0;
                    float idy = 1.0f - dy;

                    for (int x = 0; x < outW; x++) {
                        float fx = x * xRatio;
                        int x0 = (int) fx;
                        int x1 = Math.min(srcW - 1, x0 + 1);
                        float dx = fx - x0;
                        float idx = 1.0f - dx;

                        int p00 = img.getPixel(x0, y0);
                        int p10 = img.getPixel(x1, y0);
                        int p01 = img.getPixel(x0, y1);
                        int p11 = img.getPixel(x1, y1);

                        float w00 = idx * idy;
                        float w10 = dx * idy;
                        float w01 = idx * dy;
                        float w11 = dx * dy;

                        int r = (int) (((p00 >>> 16) & 0xFF) * w00 + ((p10 >>> 16) & 0xFF) * w10
                            + ((p01 >>> 16) & 0xFF) * w01 + ((p11 >>> 16) & 0xFF) * w11);
                        int g = (int) (((p00 >>> 8) & 0xFF) * w00 + ((p10 >>> 8) & 0xFF) * w10
                            + ((p01 >>> 8) & 0xFF) * w01 + ((p11 >>> 8) & 0xFF) * w11);
                        int b = (int) ((p00 & 0xFF) * w00 + (p10 & 0xFF) * w10
                            + (p01 & 0xFF) * w01 + (p11 & 0xFF) * w11);

                        rgbBuf.put((byte) r);
                        rgbBuf.put((byte) g);
                        rgbBuf.put((byte) b);
                    }
                }
            }
            rgbBuf.flip();

            ByteArrayOutputStream baos = new ByteArrayOutputStream(65536);
            try (STBIWriteCallback cb = STBIWriteCallback.create((context, data, size) -> {
                ByteBuffer chunk = MemoryUtil.memByteBuffer(data, size);
                byte[] arr = new byte[size];
                chunk.get(arr);
                baos.write(arr, 0, size);
            })) {
                int ok = STBImageWrite.stbi_write_jpg_to_func(cb, 0L, outW, outH, 3, rgbBuf, quality);
                return ok != 0 ? baos.toByteArray() : null;
            }
        } finally {
            MemoryUtil.memFree(rgbBuf);
        }
    }

    // Native C JPEG decode via LWJGL STBImage -> ARGB int[] ready for DynamicTexture
    private static int[] decodeJpegToArgb(byte[] jpegBytes, int expectedW, int expectedH) {
        ByteBuffer inputBuf = MemoryUtil.memAlloc(jpegBytes.length);
        ByteBuffer rgba = null;
        try {
            inputBuf.put(jpegBytes).flip();
            try (MemoryStack stack = MemoryStack.stackPush()) {
                IntBuffer wBuf = stack.mallocInt(1);
                IntBuffer hBuf = stack.mallocInt(1);
                IntBuffer compBuf = stack.mallocInt(1);
                rgba = STBImage.stbi_load_from_memory(inputBuf, wBuf, hBuf, compBuf, 4);
                if (rgba == null) return null;

                int w = wBuf.get(0);
                int h = hBuf.get(0);
                if (w != expectedW || h != expectedH) return null;

                int count = w * h;
                int[] argb = new int[count];
                IntBuffer intView = rgba.order(ByteOrder.LITTLE_ENDIAN).asIntBuffer();
                // STB outputs RGBA bytes; little-endian int is 0xAABBGGRR -> swap R and B to 0xAARRGGBB
                for (int i = 0; i < count; i++) {
                    int abgr = intView.get(i);
                    argb[i] = (abgr & 0xFF00FF00) | ((abgr & 0xFF) << 16) | ((abgr >>> 16) & 0xFF);
                }
                return argb;
            }
        } finally {
            if (rgba != null) STBImage.stbi_image_free(rgba);
            MemoryUtil.memFree(inputBuf);
        }
    }

    private static void openAttachmentViewer(String attachId) {
        int total = attachCounts.getOrDefault(attachId, 1);
        Minecraft mc = Minecraft.getInstance();
        mc.execute(() -> {
            MediaViewerScreen screen = new MediaViewerScreen(attachId, total);
            activeViewer = screen;
            mc.gui.setScreen(screen);
            screen.requestAttachment(0);
        });
    }

    private static void requestAttachmentFromBot(String attachId, int index, int fps) {
        JsonObject pkt = new JsonObject();
        pkt.addProperty("type", "fetch_attach");
        pkt.addProperty("id", attachId);
        pkt.addProperty("index", index);
        pkt.addProperty("fps", fps);
        pkt.addProperty("maxHeight", 720);
        sendPacket(pkt);
    }

    private static void cancelVideoOnBot(int streamId) {
        if (streamId <= 0 || ws == null) return;
        JsonObject pkt = new JsonObject();
        pkt.addProperty("type", "cancel_video");
        pkt.addProperty("streamId", streamId);
        sendPacket(pkt);
    }

    private static void localMsg(String text) {
        Minecraft mc = Minecraft.getInstance();
        mc.execute(() -> {
            if (mc.player != null) {
                mc.player.sendSystemMessage(Component.literal(config.prefix + " " + text));
            }
        });
    }

    private static class SocketListener implements WebSocket.Listener {
        private final StringBuilder textBuf = new StringBuilder();
        private final ByteArrayOutputStream binBuf = new ByteArrayOutputStream(65536);

        @Override
        public CompletionStage<?> onText(WebSocket webSocket, CharSequence data, boolean last) {
            textBuf.append(data);
            if (last) {
                String raw = textBuf.toString();
                textBuf.setLength(0);
                handleTextIncoming(raw);
            }
            webSocket.request(1);
            return null;
        }

        @Override
        public CompletionStage<?> onBinary(WebSocket webSocket, ByteBuffer data, boolean last) {
            byte[] chunk = new byte[data.remaining()];
            data.get(chunk);
            binBuf.write(chunk, 0, chunk.length);
            if (last) {
                byte[] full = binBuf.toByteArray();
                binBuf.reset();
                handleBinaryIncoming(full);
            }
            webSocket.request(1);
            return null;
        }

        @Override
        public CompletionStage<?> onClose(WebSocket webSocket, int statusCode, String reason) {
            ws = null;
            return null;
        }

        @Override
        public void onError(WebSocket webSocket, Throwable error) {
            ws = null;
        }
    }

    private static void handleBinaryIncoming(byte[] data) {
        if (data.length <= 9) return;
        if (data[0] == BIN_DC_VIDEO_FRAME) {
            int streamId = ((data[1] & 0xFF) << 24) | ((data[2] & 0xFF) << 16)
                | ((data[3] & 0xFF) << 8) | (data[4] & 0xFF);
            int frameIdx = ((data[5] & 0xFF) << 24) | ((data[6] & 0xFF) << 16)
                | ((data[7] & 0xFF) << 8) | (data[8] & 0xFF);

            CachedVideo vid = streamsById.get(streamId);
            if (vid == null || frameIdx < 0) return;

            byte[] jpeg = new byte[data.length - 9];
            System.arraycopy(data, 9, jpeg, 0, jpeg.length);
            vid.setJpegFrame(frameIdx, jpeg);
        }
    }

    private static String getStr(JsonObject obj, String key, String fallback) {
        return obj.has(key) && !obj.get(key).isJsonNull() ? obj.get(key).getAsString() : fallback;
    }

    private static int getInt(JsonObject obj, String key, int fallback) {
        return obj.has(key) && !obj.get(key).isJsonNull() ? obj.get(key).getAsInt() : fallback;
    }

    private static void handleTextIncoming(String raw) {
        JsonObject msg;
        try {
            msg = JsonParser.parseString(raw).getAsJsonObject();
        } catch (Exception e) {
            return;
        }

        String type = getStr(msg, "type", "");

        if ("authed".equals(type)) {
            localMsg("Connected.");
            return;
        }

        if ("system".equals(type) && msg.has("text")) {
            localMsg(getStr(msg, "text", ""));
            return;
        }

        if ("discord_chat".equals(type)) {
            if ("off".equalsIgnoreCase(config.discordView)) return;
            String author = getStr(msg, "author", "Discord");
            String text = getStr(msg, "text", "");
            String attachId = getStr(msg, "attachId", "");
            int attachCount = getInt(msg, "attachCount", 0);
            String attachLabel = getStr(msg, "attachLabel", "");

            if (attachCount > 0 && !attachId.isBlank()) {
                attachCounts.put(attachId, attachCount);
            }

            Minecraft mc = Minecraft.getInstance();
            mc.execute(() -> {
                if (mc.player == null) return;
                MutableComponent line = Component.literal(config.prefix + " <" + author + ">");
                if (!text.isBlank()) {
                    line.append(Component.literal(" " + text));
                }
                if (attachCount > 0 && !attachId.isBlank()) {
                    String label = attachLabel.isBlank()
                        ? ("[" + attachCount + " " + (attachCount == 1 ? "Attachment" : "Attachments") + "]")
                        : attachLabel;
                    Style linkStyle = Style.EMPTY
                        .withColor(ChatFormatting.AQUA)
                        .withUnderlined(true)
                        .withClickEvent(new ClickEvent.RunCommand("/dchook-open " + attachId))
                        .withHoverEvent(new HoverEvent.ShowText(Component.literal("Click to view in Minecraft (720p)")));
                    line.append(Component.literal(" "))
                        .append(Component.literal(label).withStyle(linkStyle));
                }
                mc.player.sendSystemMessage(line);
            });
            return;
        }

        if ("attach_data".equals(type)) {
            String id = getStr(msg, "id", "");
            int idx = getInt(msg, "index", 0);
            int total = getInt(msg, "total", 1);
            String name = getStr(msg, "name", "image.png");
            String author = getStr(msg, "author", "Discord");
            String b64 = getStr(msg, "data", "");

            attachCounts.put(id, total);
            CompletableFuture.runAsync(() -> {
                byte[] bytes = Base64.getDecoder().decode(b64);
                String key = id + ":" + idx;
                if (imageCache.size() > 30) imageCache.clear();
                imageCache.put(key, bytes);
                imageNames.put(key, name);
                imageAuthors.put(key, author);

                Minecraft mc = Minecraft.getInstance();
                mc.execute(() -> {
                    MediaViewerScreen viewer = activeViewer;
                    if (viewer != null && id.equals(viewer.attachId) && idx == viewer.currentIndex) {
                        viewer.loadPngBytes(bytes, author, name, total);
                    }
                });
            });
            return;
        }

        if ("attach_video_start".equals(type)) {
            int streamId = getInt(msg, "streamId", 0);
            String id = getStr(msg, "id", "");
            int idx = getInt(msg, "index", 0);
            int total = getInt(msg, "total", 1);
            String name = getStr(msg, "name", "video.mp4");
            String author = getStr(msg, "author", "Discord");
            int width = getInt(msg, "width", 1280);
            int height = getInt(msg, "height", 720);
            int fps = getInt(msg, "fps", 30);
            int expectedFrames = getInt(msg, "expectedFrames", 30);

            attachCounts.put(id, total);
            if (videosByKey.size() > 3) {
                videosByKey.clear();
                streamsById.clear();
            }

            CachedVideo vid = new CachedVideo(streamId, id, idx, author, name, total, width, height, fps, expectedFrames);
            streamsById.put(streamId, vid);
            videosByKey.put(id + ":" + idx + ":" + config.videoFps, vid);

            Minecraft mc = Minecraft.getInstance();
            mc.execute(() -> {
                MediaViewerScreen viewer = activeViewer;
                if (viewer != null && id.equals(viewer.attachId) && idx == viewer.currentIndex) {
                    viewer.startVideoPlayback(vid);
                }
            });
            return;
        }

        if ("attach_video_end".equals(type)) {
            int streamId = getInt(msg, "streamId", 0);
            int totalFrames = getInt(msg, "totalFrames", 0);
            CachedVideo vid = streamsById.get(streamId);
            if (vid != null) {
                if (totalFrames > 0) vid.expectedFrames = totalFrames;
                vid.complete = true;
            }
            return;
        }

        if ("attach_error".equals(type)) {
            String id = getStr(msg, "id", "");
            String err = getStr(msg, "error", "Failed to load attachment.");
            Minecraft mc = Minecraft.getInstance();
            mc.execute(() -> {
                MediaViewerScreen viewer = activeViewer;
                if (viewer != null && id.equals(viewer.attachId)) {
                    viewer.setStatus(err);
                } else {
                    localMsg(err);
                }
            });
            return;
        }

        if ("capture_req".equals(type)) {
            if (!config.allowRemoteCapture) return;
            captureAndSend(getStr(msg, "caption", ""));
            return;
        }

        if ("video_req".equals(type)) {
            if (!config.allowRemoteCapture) return;
            startVideoRecording(getStr(msg, "caption", ""));
        }
    }

    // ============================================================
    // In-Game 720p Image & 30/60 FPS Streaming Video Viewer
    // ============================================================
    private static class MediaViewerScreen extends Screen {
        final String attachId;
        int totalCount;
        int currentIndex = 0;

        private Identifier currentTexId = null;
        private DynamicTexture videoDynTex = null;
        private int mediaWidth = 0;
        private int mediaHeight = 0;
        private String headerText = "Loading...";
        private String statusText = "Loading...";

        private CachedVideo playingVideo = null;
        private boolean paused = false;
        private boolean startedPlayback = false;
        private int playFrame = 0;
        private int lastUploadedFrame = -1;
        private long playbackAnchorNs = 0L;
        private int anchorFrame = 0;

        private Button prevBtn;
        private Button nextBtn;

        MediaViewerScreen(String attachId, int totalCount) {
            super(Component.literal("DCHook Media Viewer"));
            this.attachId = attachId;
            this.totalCount = Math.max(1, totalCount);
        }

        @Override
        protected void init() {
            this.clearWidgets();
            int btnY = this.height - 28;
            int centerX = this.width / 2;
            boolean isVideo = playingVideo != null;

            if (totalCount > 1) {
                prevBtn = Button.builder(Component.literal("< Prev"), btn -> {
                    if (currentIndex > 0) requestAttachment(currentIndex - 1);
                }).bounds(centerX - (isVideo ? 196 : 115), btnY, 58, 20).build();

                nextBtn = Button.builder(Component.literal("Next >"), btn -> {
                    if (currentIndex < totalCount - 1) requestAttachment(currentIndex + 1);
                }).bounds(centerX + (isVideo ? 138 : 57), btnY, 58, 20).build();

                this.addRenderableWidget(prevBtn);
                this.addRenderableWidget(nextBtn);
            } else {
                prevBtn = null;
                nextBtn = null;
            }

            if (isVideo) {
                this.addRenderableWidget(Button.builder(Component.literal(paused ? "Play" : "Pause"), btn -> {
                    paused = !paused;
                    anchorFrame = playFrame;
                    playbackAnchorNs = System.nanoTime();
                    btn.setMessage(Component.literal(paused ? "Play" : "Pause"));
                }).bounds(centerX - 130, btnY, 64, 20).build());

                int curFps = config.videoFps >= 45 ? 60 : 30;
                this.addRenderableWidget(Button.builder(Component.literal("720p " + curFps + "fps"), btn -> {
                    config.videoFps = (config.videoFps >= 45) ? 30 : 60;
                    saveConfig();
                    requestAttachment(currentIndex);
                }).bounds(centerX - 60, btnY, 92, 20).build());

                this.addRenderableWidget(Button.builder(Component.literal("Close"), btn -> this.onClose())
                    .bounds(centerX + 38, btnY, 92, 20)
                    .build());
            } else {
                this.addRenderableWidget(Button.builder(Component.literal("Close"), btn -> this.onClose())
                    .bounds(centerX - 44, btnY, 88, 20)
                    .build());
            }

            updateNavButtons();
        }

        private void updateNavButtons() {
            if (prevBtn != null) prevBtn.active = currentIndex > 0;
            if (nextBtn != null) nextBtn.active = currentIndex < totalCount - 1;
        }

        void requestAttachment(int index) {
            this.currentIndex = Math.max(0, Math.min(totalCount - 1, index));
            String vidKey = attachId + ":" + this.currentIndex + ":" + config.videoFps;
            CachedVideo cachedVid = videosByKey.get(vidKey);
            if (cachedVid != null && cachedVid.complete && cachedVid.size() > 0) {
                startVideoPlayback(cachedVid);
                return;
            }

            String imgKey = attachId + ":" + this.currentIndex;
            byte[] cachedImg = imageCache.get(imgKey);
            if (cachedImg != null) {
                loadPngBytes(
                    cachedImg,
                    imageAuthors.getOrDefault(imgKey, "Discord"),
                    imageNames.getOrDefault(imgKey, "image.png"),
                    totalCount
                );
                return;
            }

            clearMedia();
            this.statusText = "Loading 720p attachment " + (this.currentIndex + 1) + " / " + totalCount + "...";
            this.headerText = "Attachment (" + (this.currentIndex + 1) + " / " + totalCount + ")";
            if (this.width > 0) this.init();
            requestAttachmentFromBot(attachId, this.currentIndex, config.videoFps);
        }

        void loadPngBytes(byte[] pngBytes, String author, String name, int total) {
            if (total > 0) this.totalCount = total;
            clearMedia();
            try {
                NativeImage img = NativeImage.read(pngBytes);
                Identifier id = Identifier.fromNamespaceAndPath("dchook", "media_" + textureSeq.incrementAndGet());
                DynamicTexture dyn = new DynamicTexture(() -> id.toString(), img);
                Minecraft.getInstance().getTextureManager().register(id, dyn);

                this.currentTexId = id;
                this.mediaWidth = img.getWidth();
                this.mediaHeight = img.getHeight();
                this.headerText = author + " - " + name + " (" + (currentIndex + 1) + " / " + totalCount + ")";
                this.statusText = "";
                if (this.width > 0) this.init();
            } catch (Exception e) {
                LOGGER.warn("[DCHook] Failed to decode image: {}", e.getMessage());
                this.statusText = "Could not display image (" + e.getMessage() + ")";
            }
        }

        void startVideoPlayback(CachedVideo vid) {
            if (vid.totalCount > 0) this.totalCount = vid.totalCount;
            clearMedia();

            Identifier id = Identifier.fromNamespaceAndPath("dchook", "video_" + textureSeq.incrementAndGet());
            DynamicTexture dyn = new DynamicTexture(() -> id.toString(), vid.width, vid.height, false);
            Minecraft.getInstance().getTextureManager().register(id, dyn);

            this.playingVideo = vid;
            this.videoDynTex = dyn;
            this.currentTexId = id;
            this.mediaWidth = vid.width;
            this.mediaHeight = vid.height;
            this.paused = false;
            this.startedPlayback = false;
            this.playFrame = 0;
            this.anchorFrame = 0;
            this.lastUploadedFrame = -1;
            this.playbackAnchorNs = System.nanoTime();
            this.headerText = vid.author + " - " + vid.name + " [" + vid.width + "x" + vid.height + " @ " + vid.fps + "fps]";
            this.statusText = "Buffering 720p stream...";
            if (this.width > 0) this.init();
        }

        void setStatus(String text) {
            clearMedia();
            this.statusText = text;
            if (this.width > 0) this.init();
        }

        private void clearMedia() {
            if (this.playingVideo != null) {
                if (!this.playingVideo.complete) {
                    cancelVideoOnBot(this.playingVideo.streamId);
                }
                this.playingVideo.clearDecoded();
                this.playingVideo = null;
            }
            this.videoDynTex = null;
            this.lastUploadedFrame = -1;
            this.startedPlayback = false;
            if (currentTexId != null) {
                Minecraft.getInstance().getTextureManager().release(currentTexId);
                currentTexId = null;
                mediaWidth = 0;
                mediaHeight = 0;
            }
        }

        private void scheduleDecodeAhead(CachedVideo vid, int centerFrame) {
            int total = vid.size();
            if (total <= 0) return;

            // Keep a rolling 6-frame lookahead decoded in native C so playback stays 30-60 FPS smooth
            for (int offset = 0; offset < 6; offset++) {
                int target = centerFrame + offset;
                if (target >= total) {
                    if (vid.complete) {
                        target = target % total;
                    } else {
                        break;
                    }
                }
                if (vid.decodedArgb.containsKey(target)) continue;
                if (vid.decodingInProgress.putIfAbsent(target, Boolean.TRUE) != null) continue;

                final int fIdx = target;
                final byte[] jpeg = vid.getJpegFrame(fIdx);
                if (jpeg == null) {
                    vid.decodingInProgress.remove(fIdx);
                    continue;
                }
                DECODE_EXEC.execute(() -> {
                    try {
                        int[] argb = decodeJpegToArgb(jpeg, vid.width, vid.height);
                        if (argb != null && activeViewer != null && activeViewer.playingVideo == vid) {
                            vid.decodedArgb.put(fIdx, argb);
                        }
                    } finally {
                        vid.decodingInProgress.remove(fIdx);
                    }
                });
            }

            // Evict decoded frames far behind the playhead to keep RAM usage tiny
            if (vid.decodedArgb.size() > 10) {
                for (Integer k : vid.decodedArgb.keySet()) {
                    int dist = k - centerFrame;
                    if (dist < -1 || dist > 8) {
                        if (!(vid.complete && k < 6 && centerFrame > total - 6)) {
                            vid.decodedArgb.remove(k);
                        }
                    }
                }
            }
        }

        private void tickVideoFrame() {
            CachedVideo vid = playingVideo;
            if (vid == null || videoDynTex == null) return;

            int available = vid.size();
            if (available == 0) return;

            // Wait for small initial buffer (~10 frames) so playback starts smooth without stutter
            int prebufferTarget = Math.min(10, Math.max(1, vid.expectedFrames));
            if (!startedPlayback) {
                scheduleDecodeAhead(vid, 0);
                if (vid.complete || vid.loadedCount() >= prebufferTarget) {
                    if (vid.decodedArgb.containsKey(0)) {
                        startedPlayback = true;
                        playFrame = 0;
                        anchorFrame = 0;
                        playbackAnchorNs = System.nanoTime();
                    }
                }
                if (!startedPlayback) return;
            }

            if (!paused) {
                long elapsedNs = System.nanoTime() - playbackAnchorNs;
                int desired = anchorFrame + (int) ((elapsedNs * vid.fps) / 1_000_000_000L);

                if (desired >= available) {
                    if (vid.complete && available > 0) {
                        desired = desired % available;
                        anchorFrame = desired;
                        playbackAnchorNs = System.nanoTime();
                    } else {
                        desired = available - 1;
                        anchorFrame = desired;
                        playbackAnchorNs = System.nanoTime();
                    }
                }
                playFrame = desired;
            }

            scheduleDecodeAhead(vid, playFrame);

            if (playFrame != lastUploadedFrame) {
                int[] argb = vid.decodedArgb.get(playFrame);
                if (argb != null) {
                    NativeImage px = videoDynTex.getPixels();
                    if (px != null) {
                        int w = vid.width;
                        int h = vid.height;
                        int p = 0;
                        for (int y = 0; y < h; y++) {
                            for (int x = 0; x < w; x++) {
                                px.setPixel(x, y, argb[p++]);
                            }
                        }
                        videoDynTex.upload();
                        lastUploadedFrame = playFrame;
                        this.statusText = "";
                    }
                }
            }
        }

        @Override
        public void extractRenderState(GuiGraphicsExtractor graphics, int mouseX, int mouseY, float delta) {
            super.extractRenderState(graphics, mouseX, mouseY, delta);

            if (playingVideo != null) {
                tickVideoFrame();
            }

            graphics.centeredText(this.font, headerText, this.width / 2, 10, 0xFFFFFFFF);

            boolean readyToDraw = currentTexId != null && mediaWidth > 0 && mediaHeight > 0
                && (playingVideo == null || lastUploadedFrame >= 0);

            if (readyToDraw) {
                int bottomReserve = playingVideo != null ? 82 : 68;
                int maxW = Math.max(40, this.width - 40);
                int maxH = Math.max(40, this.height - bottomReserve);
                float scale = Math.min(maxW / (float) mediaWidth, maxH / (float) mediaHeight);
                int drawW = Math.max(16, Math.round(mediaWidth * scale));
                int drawH = Math.max(16, Math.round(mediaHeight * scale));
                int x = (this.width - drawW) / 2;
                int y = 26 + (maxH - drawH) / 2;

                graphics.fill(x - 2, y - 2, x + drawW + 2, y + drawH + 2, 0xFF30363D);
                graphics.blit(RenderPipelines.GUI_TEXTURED, currentTexId, x, y, 0.0F, 0.0F, drawW, drawH, drawW, drawH);

                if (playingVideo != null) {
                    int totalFrames = Math.max(1, playingVideo.expectedFrames);
                    int loaded = playingVideo.loadedCount();
                    int barY = this.height - 44;
                    int barW = Math.min(320, this.width - 40);
                    int barX = (this.width - barW) / 2;

                    graphics.fill(barX, barY, barX + barW, barY + 4, 0xFF1F2937);
                    int bufW = (int) (barW * Math.min(1.0f, loaded / (float) totalFrames));
                    graphics.fill(barX, barY, barX + bufW, barY + 4, 0xFF475569);
                    int playW = (int) (barW * Math.min(1.0f, (playFrame + 1) / (float) totalFrames));
                    graphics.fill(barX, barY, barX + playW, barY + 4, 0xFF38BDF8);

                    String info = playingVideo.complete
                        ? String.format("%s  %.1fs / %.1fs", paused ? "PAUSED" : "PLAYING",
                            (playFrame + 1) / (float) playingVideo.fps,
                            totalFrames / (float) playingVideo.fps)
                        : ("Streaming " + loaded + "/" + totalFrames + " frames...");
                    graphics.centeredText(this.font, info, this.width / 2, barY - 11, 0xFFCBD5E1);
                }
            } else if (!statusText.isEmpty()) {
                graphics.centeredText(this.font, statusText, this.width / 2, this.height / 2 - 4, 0xFFCBD5E1);
            }
        }

        @Override
        public void onClose() {
            clearMedia();
            if (activeViewer == this) activeViewer = null;
            super.onClose();
        }
    }
}
