# -*- coding: utf-8 -*-
# ============================================================================
#  Универсальный загрузчик видео, аудио и файлов + локальный ИИ-пересказ
# ----------------------------------------------------------------------------
#  Интерфейс: PySide6 (Qt 6)
#  Движок:    yt-dlp
#  Обработка: ffmpeg (рядом с программой, внутри onefile-сборки или авто-скачивание)
#  ИИ:        faster-whisper (распознавание речи) + Qwen2.5-3B (пересказ),
#             обе модели скачиваются ОДИН раз в папку ai_models рядом с
#             программой и работают ПОЛНОСТЬЮ ОФЛАЙН. Данные никуда не уходят.
#
#  Возможности:
#    - скачивание видео и аудио с YouTube, VK, Rutube, TikTok, Vimeo и других
#    - скачивание фото и прямых ссылок: jpg, png, gif, webp, mp3 и другие
#      файлы сохраняются «как есть», без перекодирования и переименования
#    - очередь загрузок: несколько ссылок сразу, качаются подряд
#    - слежение за буфером: программа замечает скопированную ссылку сама
#    - тёмная тема: переключается в меню «Вид», запоминается между запусками
#    - реальный выбор качества: видео — из фактических разрешений ролика,
#      аудио — из фактических битрейтов и кодеков звуковых дорожек
#    - извлечение аудио: исходное (лучший поток по битрейту), MP3 320/192 kbps
#    - ЛОКАЛЬНЫЙ ИИ-ПЕРЕСКАЗ: после загрузки видео программа спрашивает,
#      пересказать ли его. Пересказ идёт по субтитрам, а если их нет —
#      через локальное распознавание речи. Результат появляется в окне,
#      кнопка «Скопировать пересказ» кладёт текст в буфер обмена.
#      Пункт меню «ИИ» позволяет запустить пересказ по ссылке из поля.
#    - куки из браузера ИЛИ из файла cookies.txt (обход «подтвердите, что
#      вы не бот»)
#    - проверка дубликатов по типу контента
#    - отмена загрузки, история загрузок, системный трей, drag & drop
#    - горячие клавиши: Ctrl+Enter — начать, Esc — отменить
#    - настройки сохраняются между запусками (QSettings)
#
#  Зависимости:
#    pip install PySide6 yt-dlp llama-cpp-python faster-whisper
#  Если llama-cpp-python не ставится (нет компилятора на Windows):
#    pip install llama-cpp-python --extra-index-url
#      https://abetlen.github.io/llama-cpp-python/whl/cpu
#
#  Сборка exe (ffmpeg.exe и ffprobe.exe положить рядом с downloader.py):
#    pyinstaller --onefile --windowed --name "UniversalDownloader" ^
#      --collect-all secretstorage --collect-all pycryptodomex ^
#      --collect-all faster_whisper --collect-all ctranslate2 ^
#      --collect-all tokenizers --collect-all llama_cpp ^
#      --add-binary "ffmpeg.exe;." --add-binary "ffprobe.exe;." downloader.py
# ============================================================================

import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import urllib.request
import zipfile
from datetime import datetime
from urllib.parse import urlsplit

import yt_dlp
from yt_dlp.utils import sanitize_filename

from PySide6.QtCore import Qt, QThread, Signal, QSettings, QUrl, QTimer
from PySide6.QtGui import (QAction, QIcon, QPixmap, QPainter, QPen, QColor,
                           QDesktopServices, QCloseEvent, QPalette,
                           QShortcut, QKeySequence)
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QLabel, QLineEdit, QPushButton,
    QVBoxLayout, QHBoxLayout, QGroupBox, QComboBox, QProgressBar, QTextEdit,
    QDialog, QRadioButton, QMessageBox, QSystemTrayIcon, QListWidget,
    QListWidgetItem, QDialogButtonBox, QMenu, QFileDialog,
)

IS_FROZEN = getattr(sys, "frozen", False)

# ----------------------------------------------------------------------------
# Конфигурация
# ----------------------------------------------------------------------------

# Русская и английская раскладки — для исправления «перепутанной» ссылки
LAYOUT_RU = "йцукенгшщзхъфывапролджэячсмитьбю."
LAYOUT_EN = "qwertyuiopasdfghjkl;'zxcvbnm,./"

# Хосты, для которых показывается окно выбора качества
VIDEO_HOSTS = (
    "youtube.com", "youtu.be",
    "vk.com", "vkvideo.ru", "vk.ru", "vkvideo",
    "rutube.ru", "tiktok.com", "vimeo.com",
    "dzen.ru", "ok.ru", "twitch.tv", "dailymotion.com",
)

# Прямые ссылки на такие файлы скачиваются «как есть», без перекодирования.
VIDEO_EXTENSIONS = (
    ".mp4", ".mkv", ".avi", ".mov", ".webm", ".m4v",
    ".flv", ".ts", ".wmv", ".mpg", ".mpeg", ".3gp",
)

AUDIO_EXTENSIONS = (".mp3", ".m4a", ".aac", ".opus", ".ogg", ".wav", ".flac")

IMAGE_EXTENSIONS = (
    ".jpg", ".jpeg", ".png", ".gif", ".webp", ".bmp", ".tiff", ".tif",
    ".svg", ".heic", ".avif", ".jfif", ".ico",
)

DIRECT_FILE_EXTENSIONS = VIDEO_EXTENSIONS + AUDIO_EXTENSIONS + IMAGE_EXTENSIONS

# Браузеры, из которых yt-dlp умеет читать куки.
SUPPORTED_BROWSERS = ("нет", "firefox", "chrome", "chromium", "edge",
                      "opera", "brave", "vivaldi", "whale", "файл cookies.txt")

# Значения, при которых куки не передаются вообще
NO_COOKIE_VALUES = ("нет", "файл cookies.txt", "")

# Битрейты MP3 на выбор
MP3_BITRATES = (320, 192)

MAX_VIDEO_PRESETS = 8
MAX_AUDIO_PRESETS = 5

# Регулярка для вытаскивания ETA из консольного вывода yt-dlp
ETA_RE = re.compile(r"ETA\s+(\d+:\d+(?::\d+)?)")

# Свежая сборка ffmpeg для Windows (скачивается один раз, ~90 МБ)
FFMPEG_URL_WIN = ("https://github.com/BtbN/FFmpeg-Builds/releases/"
                  "latest/download/ffmpeg-master-latest-win64-gpl.zip")

# ----------------------------------------------------------------------------
# Конфигурация ИИ-пересказа (всё локально, без отправки данных на сервера)
# ----------------------------------------------------------------------------

# Локальная языковая модель для пересказа (GGUF, llama.cpp).
# ~1,9 ГБ, качается ОДИН раз в папку ai_models рядом с программой —
# по той же схеме, что ffmpeg. После этого всё работает офлайн.
LLM_MODEL_URL = ("https://huggingface.co/Qwen/Qwen2.5-3B-Instruct-GGUF/"
                 "resolve/main/qwen2.5-3b-instruct-q4_k_m.gguf")
LLM_FILENAME = "qwen2.5-3b-instruct-q4_k_m.gguf"

# Модель распознавания речи (faster-whisper). tiny — быстро и грубо,
# small — хороший баланс. Скачивается один раз (~460 МБ для small).
WHISPER_MODEL_SIZE = "small"

# Языки субтитров в порядке предпочтения
SUBTITLE_LANGS = ("ru", "en")

# Размер куска расшифровки для пошагового пересказа
CHUNK_CHARS = 4000

APP_NAME = "Универсальный загрузчик"
ORG_NAME = "UniversalDownloader"

# Цвета строк лога для светлой темы
LOG_COLORS_LIGHT = {
    "": "#333333",
    "DL": "#1a6b1a",     # информационные сообщения загрузчика
    "WARN": "#b8860b",   # предупреждения
    "ERROR": "#c00000",  # ошибки
}

# Цвета строк лога для тёмной темы
LOG_COLORS_DARK = {
    "": "#cccccc",
    "DL": "#7bd67b",
    "WARN": "#e0b040",
    "ERROR": "#ff6b6b",
}

# Стили лога и прогресса для обеих тем
LOG_STYLE_LIGHT = "QTextEdit { background: #f0f0f0; color: #333333; }"
LOG_STYLE_DARK = ("QTextEdit { background: #2b2b2e; color: #cccccc;"
                  " border: 1px solid #555; }")
PROGRESS_STYLE_LIGHT = (
    "QProgressBar { border: 1px solid #c9c9c9; border-radius: 4px;"
    "  background: #e6e6e6; text-align: center; height: 24px; }"
    "QProgressBar::chunk { background-color: #3fa63f; border-radius: 3px; }")
PROGRESS_STYLE_DARK = (
    "QProgressBar { border: 1px solid #555; border-radius: 4px;"
    "  background: #3a3a3e; text-align: center; height: 24px; color: #e6e6e6; }"
    "QProgressBar::chunk { background-color: #3fa63f; border-radius: 3px; }")


class DownloadCancelledLocal(Exception):
    """Внутренний сигнал отмены загрузки или пересказа."""
    pass


# ----------------------------------------------------------------------------
# Вспомогательные функции
# ----------------------------------------------------------------------------

def get_app_dir():
    """Папка, где лежит программа (exe) или исходник."""
    if IS_FROZEN:
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


def switch_layout(text):
    """Переводит текст из неправильной раскладки в правильную."""
    result = []
    for ch in text.lower():
        if ch in LAYOUT_RU:
            result.append(LAYOUT_EN[LAYOUT_RU.index(ch)])
        elif ch in LAYOUT_EN:
            result.append(LAYOUT_RU[LAYOUT_EN.index(ch)])
        else:
            result.append(ch)
    return "".join(result)


def is_video_url(url):
    """Похоже ли это на ссылку на видео-хостинг (нужен диалог качества)."""
    try:
        host = urlsplit(url).netloc.lower()
        if host.startswith("www."):
            host = host[4:]
        return any(host == h or host.endswith("." + h) for h in VIDEO_HOSTS)
    except Exception:
        pass
    return False


def is_direct_file_url(url):
    """Прямая ссылка на файл известного типа (видео, аудио, фото)."""
    try:
        return urlsplit(url).path.lower().endswith(DIRECT_FILE_EXTENSIONS)
    except Exception:
        pass
    return False


def is_media_url(url):
    """Любой узнаваемый медиа-контент: видео-хостинг или прямой файл."""
    return is_video_url(url) or is_direct_file_url(url)


def make_app_icon():
    """Иконка приложения: зелёный круг со стрелкой вниз."""
    pm = QPixmap(64, 64)
    pm.fill(Qt.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.Antialiasing)
    p.setBrush(QColor("#3fa63f"))
    p.setPen(Qt.NoPen)
    p.drawEllipse(2, 2, 60, 60)
    pen = QPen(QColor("white"), 6, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin)
    p.setPen(pen)
    p.drawLine(32, 14, 32, 42)   # ствол стрелки
    p.drawLine(19, 30, 32, 44)   # левая половина наконечника
    p.drawLine(32, 44, 45, 30)   # правая половина наконечника
    p.end()
    return QIcon(pm)


# ----------------------------------------------------------------------------
# Движок ИИ-пересказа
# ----------------------------------------------------------------------------

def get_ai_models_dir():
    """Папка рядом с программой, куда складываются модели ИИ."""
    d = os.path.join(get_app_dir(), "ai_models")
    os.makedirs(d, exist_ok=True)
    return d


def find_ffmpeg_dir():
    """Ищет ffmpeg без скачивания: рядом с программой или в PATH."""
    app_dir = get_app_dir()
    for candidate in (app_dir,
                      os.path.join(app_dir, "ffmpeg"),
                      os.path.join(app_dir, "ffmpeg", "bin")):
        if os.path.isfile(os.path.join(candidate, "ffmpeg.exe")) or \
                os.path.isfile(os.path.join(candidate, "ffmpeg")):
            return candidate
    found = shutil.which("ffmpeg")
    if found:
        return os.path.dirname(found)
    return None


def _vtt_to_text(data):
    """Превращает субтитры VTT/SRT в сплошной текст без таймингов."""
    text = data.decode("utf-8", errors="replace")
    lines = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line == "WEBVTT" or \
                line.startswith(("NOTE", "Kind:", "Language:")):
            continue
        if "-->" in line or re.fullmatch(r"\d+", line):
            continue
        # Снимаем разметку автосубтитров YouTube: <c>, <00:00:01.000>
        line = re.sub(r"<[^>]+>", "", line)
        line = html.unescape(line).strip()
        if not line:
            continue
        # Автосубтитры дублируют строки — убираем повторы подряд
        if lines and lines[-1] == line:
            continue
        lines.append(line)
    return " ".join(lines)


def fetch_subtitles_text(url, cookies_file="", browser="нет"):
    """Пытается получить субтитры ролика. Возвращает (title, text|None).

    Сначала обычные субтитры, потом автосгенерированные.
    """
    opts = {"quiet": True, "no_warnings": True, "skip_download": True,
            "noplaylist": True, "socket_timeout": 15}
    if cookies_file and os.path.isfile(cookies_file):
        opts["cookiefile"] = cookies_file
    elif browser not in NO_COOKIE_VALUES:
        opts["cookiesfrombrowser"] = (browser,)
    with yt_dlp.YoutubeDL(opts) as ydl:
        info = ydl.extract_info(url, download=False)

    title = info.get("title", "")
    for source in (info.get("subtitles") or {},
                   info.get("automatic_captions") or {}):
        for lang in SUBTITLE_LANGS:
            tracks = source.get(lang) or []
            track = next((t for t in tracks
                          if t.get("ext") in ("vtt", "srt")
                          and t.get("url")), None)
            if not track:
                continue
            try:
                req = urllib.request.Request(
                    track["url"], headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=30) as resp:
                    data = resp.read()
                text = _vtt_to_text(data)
                if len(text) > 200:
                    return title, text
            except Exception:
                continue
    return title, None


def download_audio_for_transcription(url, cookies_file, browser, workdir):
    """Скачивает только аудиодорожку ролика во временную папку."""
    opts = {
        "outtmpl": os.path.join(workdir, "audio.%(ext)s"),
        "format": "bestaudio/best",
        "quiet": True, "no_warnings": True,
        "noplaylist": True, "socket_timeout": 30,
    }
    if cookies_file and os.path.isfile(cookies_file):
        opts["cookiefile"] = cookies_file
    elif browser not in NO_COOKIE_VALUES:
        opts["cookiesfrombrowser"] = (browser,)
    with yt_dlp.YoutubeDL(opts) as ydl:
        ydl.download([url])
    for name in os.listdir(workdir):
        if name.startswith("audio."):
            return os.path.join(workdir, name)
    raise RuntimeError("Не удалось скачать аудиодорожку")


def convert_to_wav(src, ffmpeg_dir, out_wav):
    """Конвертирует аудио в WAV 16 кГц моно для Whisper."""
    exe = os.path.join(ffmpeg_dir, "ffmpeg.exe" if os.name == "nt" else "ffmpeg")
    cmd = [exe, "-y", "-i", src, "-ar", "16000", "-ac", "1",
           "-c:a", "pcm_s16le", out_wav]
    flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
    subprocess.run(cmd, check=True, capture_output=True, creationflags=flags)


def transcribe_wav(wav_path, model_dir, progress_cb):
    """Локальное распознавание речи через faster-whisper.

    Возвращает сплошной текст расшифровки. progress_cb получает проценты.
    """
    from faster_whisper import WhisperModel
    model = WhisperModel(WHISPER_MODEL_SIZE, device="cpu",
                         compute_type="int8", download_root=model_dir)
    segments, info = model.transcribe(wav_path)
    total = max(info.duration, 1.0)
    parts = []
    for seg in segments:
        parts.append(seg.text.strip())
        progress_cb(min(seg.end / total * 100.0, 99.0))
    return " ".join(p for p in parts if p)


def ensure_llm_model(model_dir, log):
    """Скачивает языковую модель один раз (как ffmpeg)."""
    path = os.path.join(model_dir, LLM_FILENAME)
    if os.path.isfile(path) and os.path.getsize(path) > 100 * 1024 * 1024:
        return path
    log(f"Первый запуск: скачиваю языковую модель {LLM_FILENAME} (~2 ГБ).")
    log("Это произойдёт только один раз, дальше всё работает офлайн.")
    tmp = path + ".part"
    req = urllib.request.Request(LLM_MODEL_URL,
                                 headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=60) as resp, open(tmp, "wb") as f:
        total = int(resp.headers.get("Content-Length") or 0)
        done, last = 0, 0.0
        while True:
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            f.write(chunk)
            done += len(chunk)
            now = time.time()
            if now - last >= 1.0:
                if total:
                    log(f"Модель: {done // 1048576} из {total // 1048576} МБ")
                last = now
    os.replace(tmp, path)
    log("Языковая модель установлена.")
    return path


def summarize_text(text, model_path, log, cancelled_check=None):
    """Пересказ расшифровки локальной моделью через llama.cpp.

    Длинный текст делится на куски, каждый пересказывается отдельно,
    затем куски сводятся в единый итоговый пересказ.
    """
    from llama_cpp import Llama
    llm = Llama(model_path=model_path,
                n_ctx=8192,
                n_threads=max(1, (os.cpu_count() or 2) - 1),
                verbose=False)
    system = ("Ты — редактор. Ты кратко и точно пересказываешь "
              "расшифровки видео на русском языке.")

    def ask(user_msg, max_tokens):
        out = llm.create_chat_completion(
            messages=[{"role": "system", "content": system},
                      {"role": "user", "content": user_msg}],
            max_tokens=max_tokens, temperature=0.3)
        return out["choices"][0]["message"]["content"].strip()

    chunks = [text[i:i + CHUNK_CHARS] for i in range(0, len(text), CHUNK_CHARS)]
    log(f"Анализирую видео: {len(chunks)} частей расшифровки...")
    partial = []
    for n, chunk in enumerate(chunks, 1):
        if cancelled_check and cancelled_check():
            raise DownloadCancelledLocal()
        log(f"Часть {n} из {len(chunks)}...")
        partial.append(ask(
            "Сделай подробный пересказ фрагмента расшифровки видео. "
            "Сохрани ключевые факты, имена и цифры.\n\n" + chunk, 600))

    if len(partial) == 1:
        return partial[0]
    if cancelled_check and cancelled_check():
        raise DownloadCancelledLocal()
    log("Собираю итоговый пересказ...")
    return ask("Вот пересказы частей одного видео по порядку. Объедини их "
               "в единый связный пересказ (до 500 слов), убери повторы:\n\n"
               + "\n\n".join(partial), 900)


# ----------------------------------------------------------------------------
# Построение списка качества
# ----------------------------------------------------------------------------

def _video_preset(label, height):
    """Пресет видео: лучший поток не выше заданной высоты."""
    fmt = (f"bestvideo[ext=mp4][height<={height}]+bestaudio[ext=m4a]/"
           f"bestvideo[height<={height}]+bestaudio/best[height<={height}]/best")
    return {"kind": "video", "label": label,
            "args": ("-f", fmt), "opts": {"format": fmt}}


def _audio_preset(label, abr):
    """Пресет аудио: лучший поток не выше заданного битрейта."""
    if abr is None:
        fmt = "bestaudio/best"
    else:
        fmt = f"bestaudio[abr<={abr}]/bestaudio/best"
    return {"kind": "audio", "label": label,
            "args": ("-f", fmt), "opts": {"format": fmt}}


def _mp3_preset(kbps):
    """Пресет MP3: перекодирование в фиксированный битрейт (нужен ffmpeg)."""
    return {
        "kind": "audio",
        "label": (f"Аудио — MP3 {kbps} kbps "
                  f"(перекодирование для совместимости)"),
        "args": ("-x", "--audio-format", "mp3",
                 "--audio-quality", f"{kbps}K"),
        "opts": {"postprocessors": [
            {"key": "FFmpegExtractAudio",
             "preferredcodec": "mp3",
             "preferredquality": str(kbps)}]},
    }


def _codec_display_name(fmt):
    """Человекочитаемое имя кодека звуковой дорожки."""
    codec = (fmt.get("acodec") or "").split(".")[0].lower()
    names = {"opus": "Opus", "mp4a": "AAC (m4a)", "mp3": "MP3",
             "vorbis": "Vorbis", "flac": "FLAC", "ec-3": "Dolby Digital",
             "ac-3": "Dolby Digital"}
    if codec in names:
        return names[codec]
    ext = (fmt.get("ext") or "").lower()
    if ext == "webm":
        return "Opus"
    if ext == "m4a":
        return "AAC (m4a)"
    return codec or ext or "?"


def build_presets(info=None):
    """Строит список пресетов качества из данных самого ролика."""
    presets = []
    info = info or {}

    # --- Видео: собираем высоты и максимальный fps для каждой высоты ---
    heights, fps_map = [], {}
    for f in info.get("formats") or []:
        h = f.get("height")
        if not h:
            continue
        fps = f.get("fps") or 0
        if h not in fps_map or fps > fps_map[h]:
            fps_map[h] = fps
        if h not in heights:
            heights.append(h)
    heights.sort(reverse=True)

    if heights:
        for h in heights[:MAX_VIDEO_PRESETS]:
            suffix = "60" if fps_map.get(h, 0) >= 50 else ""
            if h == heights[0]:
                label = f"{h}p{suffix} — исходное качество"
            else:
                label = f"{h}p{suffix}"
            presets.append(_video_preset(label, h))
    else:
        # Запасной список: сайт не ответил или высоты не определились
        presets.append(_video_preset("Лучшее качество (видео+аудио)", 4320))
        presets.append(_video_preset("1080p (Full HD)", 1080))
        presets.append(_video_preset("720p (HD)", 720))
        presets.append(_video_preset("480p", 480))

    # --- Аудио: реальные битрейты звуковых дорожек ---
    audio_by_abr = {}
    for f in info.get("formats") or []:
        abr = f.get("abr")
        if abr and f.get("acodec") not in (None, "none"):
            abr_i = int(round(abr))
            if abr_i not in audio_by_abr:
                audio_by_abr[abr_i] = f

    if audio_by_abr:
        best_abr = max(audio_by_abr)
        for abr in sorted(audio_by_abr, reverse=True)[:MAX_AUDIO_PRESETS]:
            f = audio_by_abr[abr]
            name = _codec_display_name(f)
            if abr == best_abr:
                label = f"Аудио {abr} kbps ({name}) — исходное качество"
            else:
                label = f"Аудио {abr} kbps ({name})"
            presets.append(_audio_preset(label, abr))
    else:
        # Сайт не отдал данные о битрейтах — запасной вариант
        presets.append(_audio_preset(
            "Только аудио — максимальное качество без перекодирования", None))

    # --- MP3: перекодирование для совместимости с устройствами ---
    for kbps in MP3_BITRATES:
        presets.append(_mp3_preset(kbps))

    return presets


# ----------------------------------------------------------------------------
# Диалоги
# ----------------------------------------------------------------------------

class QualityDialog(QDialog):
    """Диалог выбора качества.

    Сверху — видеоварианты (первым исходное качество),
    ниже — блок аудио, отделённый подписью «─── Аудио ───».
    """

    def __init__(self, parent, presets, default_index=0):
        super().__init__(parent)
        self.setWindowTitle("Выбор качества")
        self.setModal(True)
        self.result_index = -1

        layout = QVBoxLayout(self)
        head = QLabel("Как скачать?")
        head.setStyleSheet("font-weight: bold; font-size: 12pt;")
        layout.addWidget(head)

        # Индекс первого аудиопресета — перед ним рисуем разделитель
        audio_index = next(
            (i for i, p in enumerate(presets)
             if p.get("kind", "").startswith("audio")), None)

        self._radios = []
        for i, preset in enumerate(presets):
            if i == audio_index:
                sep = QLabel("─── Аудио ───")
                sep.setStyleSheet("color: #888888; font-weight: bold;")
                sep.setAlignment(Qt.AlignCenter)
                layout.addWidget(sep)
            rb = QRadioButton(preset["label"])
            rb.setChecked(i == default_index)
            rb.clicked.connect(lambda _=False, idx=i: self._pick(idx))
            layout.addWidget(rb)
            self._radios.append(rb)

        buttons = QDialogButtonBox(
            QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        buttons.button(QDialogButtonBox.Ok).setText("Скачать")
        buttons.button(QDialogButtonBox.Cancel).setText("Отмена")
        buttons.accepted.connect(self._accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)
        self.resize(460, 110 + 28 * len(presets))

    def _pick(self, idx):
        self.result_index = idx

    def _current(self):
        for i, rb in enumerate(self._radios):
            if rb.isChecked():
                return i
        return 0

    def _accept(self):
        self.result_index = self.result_index if self.result_index >= 0 \
            else self._current()
        self.accept()

    def exec_return(self):
        self.exec()
        return self.result_index


class ChoiceDialog(QDialog):
    """Универсальный диалог выбора из вариантов (используется для дубликатов)."""

    def __init__(self, parent, title, message, options):
        super().__init__(parent)
        self.setWindowTitle(title)
        self.setModal(True)
        self.result_value = None

        layout = QVBoxLayout(self)
        msg = QLabel(message)
        msg.setWordWrap(True)
        layout.addWidget(msg)

        for value, text in options:
            rb = QRadioButton(text)
            rb.clicked.connect(lambda _=False, v=value: self._pick(v))
            layout.addWidget(rb)

        buttons = QDialogButtonBox(
            QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        buttons.button(QDialogButtonBox.Ok).setText("Продолжить")
        buttons.button(QDialogButtonBox.Cancel).setText("Отмена")
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)
        self.resize(460, 170 + 26 * len(options))

    def _pick(self, value):
        self.result_value = value

    def exec_return(self):
        self.exec()
        return self.result_value


class HistoryDialog(QDialog):
    """Список последних загрузок. Двойной клик открывает папку с файлом."""

    def __init__(self, parent, entries):
        super().__init__(parent)
        self.setWindowTitle("История загрузок")
        self.resize(560, 380)

        layout = QVBoxLayout(self)
        layout.addWidget(QLabel(
            "Последние загрузки. Двойной клик — открыть папку с файлом."))

        self.listw = QListWidget(self)
        for entry in entries:
            text = (f"{entry.get('date', '')} — {entry.get('title', '?')}  "
                    f"[{entry.get('quality', '')}]")
            item = QListWidgetItem(text)
            item.setData(Qt.UserRole, entry)
            self.listw.addItem(item)
        self.listw.itemDoubleClicked.connect(self._open_folder)
        layout.addWidget(self.listw)

        buttons = QDialogButtonBox(QDialogButtonBox.Close)
        buttons.rejected.connect(self.reject)
        buttons.clicked.connect(self.accept)
        layout.addWidget(buttons)

    def _open_folder(self, item):
        entry = item.data(Qt.UserRole)
        folder = entry.get("path", "")
        if folder and os.path.isdir(folder):
            QDesktopServices.openUrl(QUrl.fromLocalFile(folder))


# ----------------------------------------------------------------------------
# Пересказ: рабочий поток и окно
# ----------------------------------------------------------------------------

class SummaryThread(QThread):
    """Весь пересказ живёт здесь. Окно обновляется только сигналами."""
    progressLine = Signal(str)
    progressVal = Signal(float)
    summaryDone = Signal(bool, str)

    def __init__(self, url, browser, cookies_file, parent=None):
        super().__init__(parent)
        self.url = url
        self.browser = browser or "нет"
        self.cookies_file = cookies_file or ""
        self._cancelled = False

    def cancel(self):
        self._cancelled = True

    def _check(self):
        if self._cancelled:
            raise DownloadCancelledLocal()

    def run(self):
        try:
            summary = self._run_inner()
            self.summaryDone.emit(True, summary)
        except DownloadCancelledLocal:
            self.summaryDone.emit(False, "Пересказ отменён")
        except Exception as e:
            self.summaryDone.emit(False, str(e))

    def _run_inner(self):
        ffmpeg_dir = find_ffmpeg_dir()

        # --- Шаг 1: субтитры ---
        self.progressLine.emit("Получаю субтитры ролика...")
        title, text = None, None
        try:
            title, text = fetch_subtitles_text(
                self.url, self.cookies_file, self.browser)
            if title:
                self.progressLine.emit(f"Видео: {title}")
        except Exception as e:
            self.progressLine.emit(f"Субтитры недоступны ({e})")
        self._check()

        # --- Шаг 2: если субтитров нет — Whisper ---
        if text:
            self.progressLine.emit(
                "Субтитры найдены — пересказываю по ним (точный путь).")
        else:
            self.progressLine.emit(
                "Субтитров нет — распознаю речь локально через Whisper.")
            if ffmpeg_dir is None:
                raise RuntimeError(
                    "ffmpeg не найден рядом с программой и в PATH. "
                    "Положите ffmpeg.exe рядом с программой.")
            workdir = tempfile.mkdtemp(prefix="summary_")
            try:
                self.progressLine.emit("Скачиваю только аудиодорожку...")
                audio = download_audio_for_transcription(
                    self.url, self.cookies_file, self.browser, workdir)
                self._check()
                self.progressLine.emit("Конвертирую звук для распознавания...")
                wav = os.path.join(workdir, "audio.wav")
                convert_to_wav(audio, ffmpeg_dir, wav)
                self._check()
                self.progressVal.emit(0.0)
                text = transcribe_wav(
                    wav, get_ai_models_dir(),
                    lambda pct: self.progressVal.emit(pct))
                self.progressLine.emit(
                    f"Распознано {len(text)} символов речи.")
            finally:
                shutil.rmtree(workdir, ignore_errors=True)
        self._check()

        # --- Шаг 3: модель и пересказ ---
        model_path = ensure_llm_model(get_ai_models_dir(),
                                      self.progressLine.emit)
        summary = summarize_text(text, model_path,
                                 self.progressLine.emit, self._check)
        self.progressVal.emit(100.0)
        return summary


class SummaryDialog(QDialog):
    """Окно пересказа: логи процесса сверху, кнопка «Скопировать» снизу."""

    def __init__(self, parent):
        super().__init__(parent)
        self.setWindowTitle("Пересказ видео (локальный ИИ)")
        self.resize(680, 540)
        self.summary_text = ""
        self.dark = bool(parent.dark_theme) if parent is not None else False

        layout = QVBoxLayout(self)
        self.log_view = QTextEdit()
        self.log_view.setReadOnly(True)
        self.log_view.setFont("Consolas")
        layout.addWidget(self.log_view, 1)

        self.progress = QProgressBar()
        self.progress.setRange(0, 100)
        self.progress.setValue(0)
        layout.addWidget(self.progress)

        hb = QHBoxLayout()
        self.btn_copy = QPushButton("Скопировать пересказ")
        self.btn_copy.setEnabled(False)
        self.btn_copy.clicked.connect(self._copy)
        hb.addWidget(self.btn_copy)
        hb.addStretch()
        btn_close = QPushButton("Закрыть")
        btn_close.clicked.connect(self.close)
        hb.addWidget(btn_close)
        layout.addLayout(hb)

    def _copy(self):
        """Кладёт готовый пересказ в буфер обмена — вставляйте куда нужно."""
        if not self.summary_text:
            return
        QApplication.clipboard().setText(self.summary_text)
        self.btn_copy.setText("Скопировано")
        QTimer.singleShot(
            2000, lambda: self.btn_copy.setText("Скопировать пересказ"))

    def append_log(self, text):
        colors = LOG_COLORS_DARK if self.dark else LOG_COLORS_LIGHT
        color = colors.get("DL", colors[""])
        self.log_view.append(
            f'<span style="color:{color}">{html.escape(text)}</span>')
        sb = self.log_view.verticalScrollBar()
        sb.setValue(sb.maximum())

    def set_progress(self, pct):
        self.progress.setValue(int(pct))

    def set_summary(self, text):
        self.summary_text = text
        self.log_view.append("")
        self.log_view.append("<b>───── ПЕРЕСКАЗ ВИДЕО ─────</b>")
        self.log_view.append(html.escape(text))
        self.log_view.append("<b>──────────────────────────</b>")
        self.btn_copy.setEnabled(True)

    def show_error(self, text):
        self.log_view.append(
            f'<span style="color:#c00000">ОШИБКА: {html.escape(text)}</span>')

    def closeEvent(self, event):
        # Закрыли окно — останавливаем пересказ
        parent = self.parent()
        if parent is not None and parent.summary_thread is not None:
            parent.summary_thread.cancel()
        event.accept()


# ----------------------------------------------------------------------------
# Рабочий поток загрузки
# ----------------------------------------------------------------------------

class DownloadThread(QThread):
    """Вся загрузка живёт здесь. С окном общается только сигналами.

    Диалоги (качество, дубликат) запрашиваются сигналом, а ответ
    возвращается через set_dialog_result — рабочий поток ждёт его
    на threading.Event. Так Qt-объекты никогда не трогаются из потока.

    Прямые ссылки на файлы (preset is None) качаются «как есть»:
    без выбора качества, без mp4-склейки, без перекодирования.
    """

    logLine = Signal(str, str)
    statusChanged = Signal(str, str)
    progressChanged = Signal(float, str)
    qualityRequested = Signal(list, int)
    choiceRequested = Signal(str, str, list)
    finished2 = Signal(str, bool)

    def __init__(self, url, was_video, browser, download_path,
                 last_quality_label, cookies_file="", parent=None):
        super().__init__(parent)
        self.url = url
        self.was_video = was_video
        self.browser = browser or "нет"
        self.cookies_file = cookies_file or ""
        self.download_path = download_path
        self.last_quality_label = last_quality_label
        self.app_dir = get_app_dir()
        self.ffmpeg_dir = None
        self._cancelled = False
        self._proc = None
        self._dialog_result = None
        self._dialog_event = threading.Event()

    # ---------- механизм диалогов ----------

    def _ask(self, signal, *args):
        """Отправляет запрос диалога в GUI-поток и ждёт ответа."""
        self._dialog_result = None
        self._dialog_event.clear()
        signal.emit(*args)
        self._dialog_event.wait()
        return self._dialog_result

    def set_dialog_result(self, value):
        self._dialog_result = value
        self._dialog_event.set()

    def cancel(self):
        self._cancelled = True
        if self._proc is not None:
            try:
                self._proc.terminate()
            except Exception:
                pass

    # ---------- куки ----------

    def _apply_cookies(self, opts):
        """Единая точка подключения куки."""
        if self.cookies_file and os.path.isfile(self.cookies_file):
            opts["cookiefile"] = self.cookies_file
        elif self.browser not in NO_COOKIE_VALUES:
            opts["cookiesfrombrowser"] = (self.browser,)
        return opts

    def _cmd_cookies(self):
        """То же самое, но для аргументов командной строки."""
        if self.cookies_file and os.path.isfile(self.cookies_file):
            return ["--cookies", self.cookies_file]
        if self.browser not in NO_COOKIE_VALUES:
            return ["--cookies-from-browser", self.browser]
        return []

    # ---------- ffmpeg ----------

    def _ensure_ffmpeg(self):
        """Находит ffmpeg внутри onefile-сборки, рядом с программой, в PATH
        или скачивает его (только для запуска из исходников)."""
        if self.ffmpeg_dir:
            return self.ffmpeg_dir

        # 1. Файлы, вшитые PyInstaller (--onefile)
        if IS_FROZEN:
            meipass = getattr(sys, "_MEIPASS", None)
            if meipass:
                for cand in (meipass, os.path.join(meipass, "ffmpeg")):
                    if os.path.isfile(os.path.join(cand, "ffmpeg.exe")) or \
                       os.path.isfile(os.path.join(cand, "ffmpeg")):
                        self.ffmpeg_dir = cand
                        return cand

        # 2. Рядом с программой
        for candidate in (self.app_dir,
                          os.path.join(self.app_dir, "ffmpeg"),
                          os.path.join(self.app_dir, "ffmpeg", "bin")):
            if os.path.isfile(os.path.join(candidate, "ffmpeg.exe")) or \
               os.path.isfile(os.path.join(candidate, "ffmpeg")):
                self.ffmpeg_dir = candidate
                return candidate

        # 3. В системном PATH
        found = shutil.which("ffmpeg")
        if found:
            self.ffmpeg_dir = os.path.dirname(found)
            return self.ffmpeg_dir

        # 4. Ничего нет: для исходников качаем, для exe честно объясняем
        if os.name != "nt":
            raise RuntimeError(
                "ffmpeg не найден. Установите: "
                "sudo apt install ffmpeg (Linux) или brew install ffmpeg (macOS).")

        if IS_FROZEN:
            raise RuntimeError(
                "ffmpeg не найден рядом с программой и не был вшит при сборке.\n"
                "Положите ffmpeg.exe рядом с exe или пересоберите с "
                "--add-binary \"ffmpeg.exe;.\"")

        self.logLine.emit(
            "ffmpeg не найден — скачиваю (один раз, ~90 МБ)...", "WARN")
        zip_path = os.path.join(tempfile.gettempdir(),
                                "ffmpeg-latest-win64-gpl.zip")
        try:
            req = urllib.request.Request(
                FFMPEG_URL_WIN, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=60) as resp, \
                    open(zip_path, "wb") as f:
                done, last_logged = 0, 0
                while True:
                    chunk = resp.read(1024 * 1024)
                    if not chunk:
                        break
                    f.write(chunk)
                    done += len(chunk)
                    if done - last_logged >= 20 * 1024 * 1024:
                        self.logLine.emit(
                            f"ffmpeg: скачано {done // (1024 * 1024)} МБ", "DL")
                        last_logged = done

            with zipfile.ZipFile(zip_path) as zf:
                for info in zf.infolist():
                    base = os.path.basename(info.filename)
                    if base.lower() in ("ffmpeg.exe", "ffprobe.exe"):
                        with zf.open(info) as src, \
                                open(os.path.join(self.app_dir, base),
                                     "wb") as dst:
                            dst.write(src.read())
        except Exception as e:
            raise RuntimeError(
                f"Не удалось скачать ffmpeg ({e}). Скачайте его вручную с "
                "github.com/BtbN/FFmpeg-Builds и положите ffmpeg.exe рядом "
                "с программой.")

        try:
            os.remove(zip_path)
        except OSError:
            pass

        self.logLine.emit(
            "ffmpeg установлен. Дальше будет использоваться автоматически.",
            "DL")
        self.ffmpeg_dir = self.app_dir
        return self.ffmpeg_dir

    # ---------- информация о видео ----------

    def _probe_info(self):
        """Узнаёт название и список форматов, ничего не скачивая."""
        opts = {"quiet": True, "no_warnings": True, "skip_download": True,
                "noplaylist": True, "socket_timeout": 15}
        self._apply_cookies(opts)
        try:
            with yt_dlp.YoutubeDL(opts) as ydl:
                return ydl.extract_info(self.url, download=False)
        except Exception as e:
            # Не молчим: объясняем, почему не получилось
            txt = str(e)
            if self.browser not in NO_COOKIE_VALUES or self.cookies_file:
                self.logLine.emit("Куки не помогли получить данные: " + txt,
                                  "WARN")
                low = txt.lower()
                if "could not copy" in low or "cookie database" in low:
                    self.logLine.emit(
                        "База куки браузера заблокирована или зашифрована. "
                        "Лучший путь — файл cookies.txt (расширение "
                        "«Get cookies.txt LOCALLY») или Firefox.", "WARN")
            return None

    def _probe_expected_path(self, info=None):
        """Узнаёт, каким будет имя файла, не скачивая его."""
        outtmpl = os.path.join(self.download_path, "%(title)s.%(ext)s")
        try:
            if info is None:
                info = self._probe_info()
            if info:
                with yt_dlp.YoutubeDL(
                        {"outtmpl": outtmpl, "quiet": True}) as ydl:
                    return ydl.prepare_filename(info)
        except Exception:
            pass
        # Запасной вариант: прямая ссылка на файл — берём имя из URL.
        try:
            path = urlsplit(self.url).path
            name = os.path.basename(path)
            if name:
                return os.path.join(self.download_path,
                                    sanitize_filename(name))
        except Exception:
            pass
        return None

    # ---------- дубликаты ----------

    def _find_existing(self, expected_path):
        """Ищет в папке сохранения дубликаты ТОГО ЖЕ типа контента."""
        try:
            base = os.path.splitext(
                os.path.basename(expected_path))[0].lower()
            new_ext = os.path.splitext(expected_path)[1].lower()
            new_is_audio = new_ext in AUDIO_EXTENSIONS
            matches = []
            for name in os.listdir(self.download_path):
                stem, ext = os.path.splitext(name)
                ext = ext.lower()
                if not ext:
                    continue
                # Разные типы контента не считаем дублями
                if (ext in AUDIO_EXTENSIONS) != new_is_audio:
                    continue
                if stem.lower() == base:
                    matches.append(os.path.join(self.download_path, name))
            return matches
        except OSError:
            return []

    def _rename_old_files(self, paths):
        """Переименовывает старые файлы, освобождая исходное имя."""
        for p in paths:
            base, ext = os.path.splitext(p)
            new = base + " (старая копия)" + ext
            i = 1
            while os.path.exists(new):
                new = f"{base} (старая копия {i}){ext}"
                i += 1
            try:
                os.rename(p, new)
                self.logLine.emit(
                    f"Старый файл переименован: {os.path.basename(new)}",
                    "WARN")
            except OSError:
                pass

    def _resolve_duplicate(self, preset, info):
        """Спрашивает, что делать, если файл уже есть.

        Возвращает (extra_opts, action), где action — 'default' или 'cancel'.
        """
        expected = self._probe_expected_path(info)
        if not expected:
            return None, "default"
        existing = self._find_existing(expected)
        if not existing:
            return None, "default"

        title = os.path.splitext(os.path.basename(expected))[0]
        names = "\n".join(" • " + os.path.basename(p) for p in existing[:4])
        if len(existing) > 4:
            names += f"\n • ...и ещё {len(existing) - 4}"

        message = (f"Такой файл уже есть в папке сохранения:\n"
                   f"«{title}»\n\nНайдено:\n{names}\n\nЧто сделать?")
        options = [
            ("overwrite", "Перезаписать: удалить старый и скачать заново"),
            ("keepboth", "Сохранить оба файла (старый будет переименован)"),
        ]

        choice = self._ask(self.choiceRequested,
                           "Файл уже существует", message, options)
        if choice is None:
            return None, "cancel"
        if choice == "overwrite":
            return {"overwrites": True}, "default"

        self._rename_old_files(existing)
        # keepvideo не даёт yt-dlp удалить исходный MP4 после конвертации в MP3
        return ({"keepvideo": True} if preset is not None
                and preset["kind"].startswith("audio") else {}), "default"

    # ---------- рабочий цикл ----------

    def run(self):
        error, cancelled, preset = None, False, None
        try:
            ffmpeg_dir = self._ensure_ffmpeg()

            # Без JS-рантайма свежий yt-dlp чаще упирается в бот-стену
            if shutil.which("deno") is None and shutil.which("node") is None:
                self.logLine.emit(
                    "Не найден Deno — YouTube может требовать авторизацию "
                    "чаще. Установите его с deno.land", "WARN")

            info = None
            if self.was_video:
                self.statusChanged.emit("Получаю информацию о видео...",
                                        "#555555")
                info = self._probe_info()
                if info is None:
                    self.logLine.emit(
                        "Данные о видео не получены. Если появится "
                        "«подтвердите, что вы не бот» — используйте куки "
                        "(файл cookies.txt надёжнее всего) и установите "
                        "Deno с deno.land", "WARN")

                presets = build_presets(info)
                if info and info.get("title"):
                    self.statusChanged.emit(
                        f"Выбор качества: {info['title'][:60]}", "#555555")

                # Восстанавливаем последний выбор, если он есть в списке
                default_index = 0
                if self.last_quality_label:
                    for i, p in enumerate(presets):
                        if p["label"] == self.last_quality_label:
                            default_index = i
                            break

                idx = self._ask(self.qualityRequested, presets, default_index)
                if idx is None or idx < 0:
                    cancelled = True
                else:
                    preset = presets[idx]
            else:
                # Прямая ссылка на файл: фото, аудио или видео по прямой
                # ссылке. Качается «как есть», без диалогов и перекодирования.
                self.statusChanged.emit(
                    "Загрузка файла без перекодирования...", "#555555")

            if not cancelled:
                self.statusChanged.emit("Загрузка...", "#1a6b1a")
                extra, action = self._resolve_duplicate(preset, info)
                if action == "cancel":
                    cancelled = True
                elif IS_FROZEN:
                    self._download_with_lib(preset, ffmpeg_dir, extra or {})
                else:
                    self._download_with_subprocess(preset, ffmpeg_dir,
                                                   extra or {})
        except DownloadCancelledLocal:
            cancelled = True
        except Exception as e:
            error = str(e)
        self.finished2.emit(error or "", cancelled)

    # ---------- скачивание: библиотечный режим (frozen exe) ----------

    def _download_with_lib(self, preset, ffmpeg_dir, extra):
        opts = {
            "outtmpl": os.path.join(self.download_path, "%(title)s.%(ext)s"),
            "progress_hooks": [self._progress_hook],
            "logger": self,
            "noprogress": True,
            "noplaylist": True,
            "socket_timeout": 30,
        }
        # MP4-нормализация ТОЛЬКО для выбранного видео-пресета. При preset None
        # (прямая ссылка на фото/аудио/видео-файл) ничего не перекодируем.
        if preset is not None and preset["kind"] == "video":
            opts["merge_output_format"] = "mp4"
            opts["remux_video"] = "mp4"
            opts["format_sort"] = ["ext:mp4"]
        if ffmpeg_dir:
            opts["ffmpeg_location"] = ffmpeg_dir
        self._apply_cookies(opts)
        if preset is not None:
            opts.update(preset["opts"])
        opts.update(extra)
        with yt_dlp.YoutubeDL(opts) as ydl:
            ydl.download([self.url])

    # yt-dlp вызывает эти методы как logger
    def debug(self, msg):
        if not msg.startswith("[debug]"):
            self.logLine.emit(msg, "DL")

    def warning(self, msg):
        self.logLine.emit(msg, "WARN")

    def error(self, msg):
        self.logLine.emit(msg, "ERROR")

    def _progress_hook(self, d):
        if self._cancelled:
            raise DownloadCancelledLocal()
        if d["status"] == "downloading":
            total = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
            done = d.get("downloaded_bytes") or 0
            pct = min(done / total * 100.0, 100.0) if total else 0.0
            parts = []
            if d.get("speed"):
                parts.append(f"{d['speed'] / 1048576:.1f} МБ/с")
            if d.get("eta"):
                parts.append(f"осталось ~{d['eta']} с")
            self.progressChanged.emit(pct, ", ".join(parts))
        elif d["status"] == "finished":
            self.progressChanged.emit(100.0, "обработка...")

    # ---------- скачивание: subprocess-режим (запуск из исходников) ----------

    def _download_with_subprocess(self, preset, ffmpeg_dir, extra):
        cmd = [
            sys.executable, "-m", "yt_dlp",
            "--newline",
            "-P", self.download_path,
            "-o", os.path.join(self.download_path, "%(title)s.%(ext)s"),
            "--no-color",
            "--no-playlist",
            "--socket-timeout", "30",
        ]
        # MP4-нормализация только для видео-пресета
        if preset is not None and preset["kind"] == "video":
            cmd.extend(["--merge-output-format", "mp4",
                        "--remux-video", "mp4",
                        "-S", "ext:mp4"])
        if ffmpeg_dir:
            cmd.extend(["--ffmpeg-location", ffmpeg_dir])
        cmd.extend(self._cmd_cookies())
        if extra.get("overwrites"):
            cmd.append("--force-overwrites")
        if extra.get("keepvideo"):
            cmd.append("--keep-video")
        if preset is not None:
            cmd.extend(preset["args"])
        cmd.append(self.url)

        creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        self._proc = subprocess.Popen(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", errors="replace",
            creationflags=creationflags)

        for line in self._proc.stdout:
            if self._cancelled:
                break
            line = line.rstrip()
            m = re.search(r"(\d+(?:\.\d+)?)%", line)
            if m:
                eta_m = ETA_RE.search(line)
                self.progressChanged.emit(
                    float(m.group(1)),
                    f"осталось ~{eta_m.group(1)}" if eta_m else "")
                continue
            if line:
                self.logLine.emit(line, "DL")

        # Аккуратно завершаем процесс при отмене
        try:
            self._proc.terminate()
            self._proc.wait(timeout=5)
        except Exception:
            try:
                self._proc.kill()
            except Exception:
                pass
        rc = self._proc.returncode
        self._proc = None

        if self._cancelled:
            raise DownloadCancelledLocal()
        if rc not in (0, None):
            raise RuntimeError(f"yt-dlp завершился с кодом {rc}")


# ----------------------------------------------------------------------------
# Главное окно
# ----------------------------------------------------------------------------

class MainWindow(QMainWindow):
    """Главное окно программы.

    Содержит только интерфейс: всю работу делают DownloadThread и
    SummaryThread, общение — через сигналы. Диалоги открываются здесь,
    ответы возвращаются в поток через set_dialog_result.

    Очередь: ссылки в поле обрабатываются ПОДРЯД — после завершения
    одной сразу стартует следующая. Прямые ссылки на файлы (фото, аудио)
    идут в очередь без диалога качества и качаются в оригинальном формате.
    """

    def __init__(self):
        super().__init__()
        self.setWindowTitle(APP_NAME)
        self.resize(680, 640)
        self.setAcceptDrops(True)

        # QSettings — системное хранилище настроек (реестр на Windows)
        QSettings.setDefaultFormat(QSettings.IniFormat)
        self.settings = QSettings(ORG_NAME, "App")
        self.download_path = self.settings.value("download_path", "") or \
            self._default_download_dir()
        self.browser = self.settings.value("browser", "нет")
        self.cookies_file = self.settings.value("cookies_file", "") or ""
        self.last_quality_label = self.settings.value("last_quality", "")
        self.dark_theme = self.settings.value("dark_theme", "false") in \
            ("true", True)
        self.watch_clipboard = self.settings.value("watch_clipboard", "true") \
            in ("true", True)

        # --- Пересказ ---
        self.ask_summary = self.settings.value("ask_summary", "true") \
            in ("true", True)
        self.summary_thread = None
        self.summary_dialog = None

        self.last_title = ""
        self.ffmpeg_dir = None

        # --- Очередь загрузок ---
        self.pending_jobs = []       # URL, которые ещё не начали качаться
        self.total_jobs = 0          # всего в текущей партии
        self.completed_jobs = 0
        self.failed_jobs = 0
        self.active_worker = None    # текущий QThread
        self.current_url = ""        # URL активной загрузки (для истории)
        self._cancelling = False     # пользователь нажал «Отменить»

        # --- Слежение за буфером ---
        self._last_clip = QApplication.clipboard().text()

        self._setup_ui()
        self._setup_menu()
        self._setup_tray()
        self._setup_shortcuts()
        self._apply_theme()

        # Подключаем слежение за буфером ПОСЛЕ инициализации UI
        QApplication.clipboard().dataChanged.connect(self._watch_clipboard)

        self._prefill_from_clipboard()
        self._log("Программа запущена. Папка сохранения: " +
                  self.download_path, "DL")

    # ---------- настройки ----------

    def _default_download_dir(self):
        for p in (os.path.join(os.path.expanduser("~"), "Downloads"),
                  os.path.expanduser("~")):
            try:
                os.makedirs(p, exist_ok=True)
                if os.access(p, os.W_OK):
                    return p
            except Exception:
                continue
        return os.getcwd()

    def _save_settings(self):
        self.settings.setValue("download_path", self.download_path)
        self.settings.setValue("browser", self.browser_combo.currentText())
        self.settings.setValue("cookies_file", self.cookies_file)
        self.settings.setValue("last_quality", self.last_quality_label)
        self.settings.setValue("dark_theme", self.dark_theme)
        self.settings.setValue("watch_clipboard", self.watch_clipboard)
        self.settings.setValue("ask_summary", self.ask_summary)

    def _history_entries(self):
        raw = self.settings.value("history", "")
        try:
            return json.loads(raw) if raw else []
        except Exception:
            return []

    def _add_history_entry(self, url=None):
        entries = self._history_entries()
        entries.insert(0, {
            "title": self.last_title or (url or self.current_url)[:80],
            "url": url or self.current_url,
            "path": self.download_path,
            "quality": self.last_quality_label or "—",
            "date": datetime.now().strftime("%d.%m %H:%M"),
        })
        self.settings.setValue("history",
                               json.dumps(entries[:30], ensure_ascii=False))

    # ---------- интерфейс ----------

    def _setup_ui(self):
        central = QWidget()
        self.setCentralWidget(central)
        root = QVBoxLayout(central)

        # --- Ссылки (многострочное поле = очередь) ---
        gb_url = QGroupBox("Ссылки для скачивания (каждая с новой строки)")
        vb_url = QVBoxLayout(gb_url)
        self.url_edit = QTextEdit()
        self.url_edit.setFont("Consolas")
        self.url_edit.setPlaceholderText(
            "Вставьте ссылку или перетащите её мышкой в это окно.\n"
            "Можно вставить сразу несколько ссылок — по одной на строке.\n"
            "Видео с YouTube/VK и т.п. — с выбором качества; прямые ссылки\n"
            "на фото, аудио и файлы качаются «как есть», в оригинальном виде.")
        self.url_edit.setFixedHeight(88)
        vb_url.addWidget(self.url_edit)
        root.addWidget(gb_url)

        # --- Авторизация ---
        gb_auth = QGroupBox(
            "Авторизация (если сайт требует «подтвердите, что вы не бот»)")
        hb_auth = QHBoxLayout(gb_auth)
        hb_auth.addWidget(QLabel("Куки:"))
        self.browser_combo = QComboBox()
        self.browser_combo.addItems(SUPPORTED_BROWSERS)
        if self.browser in SUPPORTED_BROWSERS:
            self.browser_combo.setCurrentText(self.browser)
        self.browser_combo.currentTextChanged.connect(self._on_browser_change)
        hb_auth.addWidget(self.browser_combo)
        self.btn_cookie_file = QPushButton("Выбрать файл...")
        self.btn_cookie_file.clicked.connect(self._pick_cookie_file)
        hb_auth.addWidget(self.btn_cookie_file)
        hint = QLabel(
            "Firefox читается напрямую; для Chrome надёжнее cookies.txt")
        hint.setStyleSheet("color: gray;")
        hb_auth.addWidget(hint)
        hb_auth.addStretch()
        root.addWidget(gb_auth)

        # --- Папка сохранения ---
        gb_path = QGroupBox("Папка сохранения")
        hb_path = QHBoxLayout(gb_path)
        self.path_display = QLineEdit(self.download_path)
        self.path_display.setReadOnly(True)
        self.path_display.setFont("Consolas")
        hb_path.addWidget(self.path_display, 1)
        btn_browse = QPushButton("Выбрать...")
        btn_browse.clicked.connect(self._change_path)
        hb_path.addWidget(btn_browse)
        btn_open = QPushButton("Открыть")
        btn_open.clicked.connect(self._open_download_dir)
        hb_path.addWidget(btn_open)
        root.addWidget(gb_path)

        # --- Прогресс ---
        self.progress = QProgressBar()
        self.progress.setRange(0, 1000)
        self.progress.setValue(0)
        self.progress.setFormat("Готов к работе")
        root.addWidget(self.progress)

        # --- Статус и кнопки ---
        hb_ctl = QHBoxLayout()
        self.status_label = QLabel("Готов к работе")
        self.status_label.setStyleSheet("color: gray;")
        hb_ctl.addWidget(self.status_label)
        hb_ctl.addStretch()
        self.btn_history = QPushButton("История")
        self.btn_history.clicked.connect(self._show_history)
        hb_ctl.addWidget(self.btn_history)
        self.btn_cancel = QPushButton("Отменить")
        self.btn_cancel.setEnabled(False)
        self.btn_cancel.clicked.connect(self._cancel_download)
        hb_ctl.addWidget(self.btn_cancel)
        self.btn_start = QPushButton("Начать загрузку")
        self.btn_start.clicked.connect(self._start_download)
        hb_ctl.addWidget(self.btn_start)
        root.addLayout(hb_ctl)

        # --- Логи ---
        gb_logs = QGroupBox("Логи работы")
        vb_logs = QVBoxLayout(gb_logs)
        self.log_text = QTextEdit()
        self.log_text.setReadOnly(True)
        self.log_text.setFont("Consolas")
        vb_logs.addWidget(self.log_text)
        root.addWidget(gb_logs, 1)

        self._update_cookie_widgets()

    def _setup_menu(self):
        file_menu = self.menuBar().addMenu("Файл")
        act_hist = QAction("История загрузок", self)
        act_hist.triggered.connect(self._show_history)
        act_quit = QAction("Выход", self)
        act_quit.triggered.connect(QApplication.quit)
        file_menu.addAction(act_hist)
        file_menu.addSeparator()
        file_menu.addAction(act_quit)

        # --- Вид: тёмная тема ---
        view_menu = self.menuBar().addMenu("Вид")
        self.act_dark = QAction("Тёмная тема", self, checkable=True)
        self.act_dark.setChecked(self.dark_theme)
        self.act_dark.toggled.connect(self._toggle_dark)
        view_menu.addAction(self.act_dark)

        # --- ИИ: пересказ ---
        ai_menu = self.menuBar().addMenu("ИИ")
        self.act_ask_summary = QAction(
            "Предлагать пересказ после загрузки", self, checkable=True)
        self.act_ask_summary.setChecked(self.ask_summary)
        self.act_ask_summary.toggled.connect(self._toggle_ask_summary)
        ai_menu.addAction(self.act_ask_summary)
        act_sum_now = QAction("Пересказать видео по ссылке из поля", self)
        act_sum_now.triggered.connect(self._summarize_from_field)
        ai_menu.addAction(act_sum_now)

        # --- Настройки: слежение за буфером ---
        settings_menu = self.menuBar().addMenu("Настройки")
        self.act_clip = QAction("Слежение за буфером обмена", self,
                                checkable=True)
        self.act_clip.setChecked(self.watch_clipboard)
        self.act_clip.toggled.connect(self._toggle_clipboard_watch)
        settings_menu.addAction(self.act_clip)

    def _setup_tray(self):
        """Иконка в трее с меню."""
        self.tray = QSystemTrayIcon(make_app_icon(), self)
        self.tray.setToolTip(APP_NAME)

        tray_menu = QMenu()
        act_show = QAction("Показать окно", self)
        act_show.triggered.connect(self.showNormal)
        act_hist = QAction("История загрузок", self)
        act_hist.triggered.connect(self._show_history)
        act_quit = QAction("Выход", self)
        act_quit.triggered.connect(QApplication.quit)

        tray_menu.addAction(act_show)
        tray_menu.addAction(act_hist)
        tray_menu.addSeparator()
        tray_menu.addAction(act_quit)

        self.tray.setContextMenu(tray_menu)
        self.tray.activated.connect(
            lambda reason: self.showNormal()
            if reason == QSystemTrayIcon.Trigger else None)
        self.tray.show()

    def _setup_shortcuts(self):
        """Горячие клавиши: Ctrl+Enter — начать, Esc — отменить."""
        QShortcut(QKeySequence("Ctrl+Return"), self, self._start_download)
        QShortcut(QKeySequence("Esc"), self, self._cancel_download)

    # ---------- тема ----------

    def _toggle_dark(self, checked):
        self.dark_theme = checked
        self._save_settings()
        self._apply_theme()

    def _apply_theme(self):
        """Переключает палитру приложения и стили, зависящие от темы."""
        app = QApplication.instance()
        if self.dark_theme:
            pal = QPalette()
            pal.setColor(QPalette.Window, QColor(45, 45, 48))
            pal.setColor(QPalette.WindowText, QColor(230, 230, 230))
            pal.setColor(QPalette.Base, QColor(30, 30, 32))
            pal.setColor(QPalette.AlternateBase, QColor(53, 53, 56))
            pal.setColor(QPalette.Text, QColor(230, 230, 230))
            pal.setColor(QPalette.Button, QColor(53, 53, 56))
            pal.setColor(QPalette.ButtonText, QColor(230, 230, 230))
            pal.setColor(QPalette.ToolTipBase, QColor(53, 53, 56))
            pal.setColor(QPalette.ToolTipText, QColor(230, 230, 230))
            pal.setColor(QPalette.PlaceholderText, QColor(120, 120, 120))
            pal.setColor(QPalette.Highlight, QColor("#3fa63f"))
            pal.setColor(QPalette.HighlightedText, QColor(255, 255, 255))
            pal.setColor(QPalette.Disabled, QPalette.Text, QColor(120, 120, 120))
            pal.setColor(QPalette.Disabled, QPalette.ButtonText,
                         QColor(120, 120, 120))
            app.setPalette(pal)
            self.log_text.setStyleSheet(LOG_STYLE_DARK)
            self.progress.setStyleSheet(PROGRESS_STYLE_DARK)
            self.path_display.setStyleSheet(
                "QLineEdit { background: #2b2b2e; color: #cccccc;"
                " border: 1px solid #555; }")
        else:
            app.setPalette(app.style().standardPalette())
            self.log_text.setStyleSheet(LOG_STYLE_LIGHT)
            self.progress.setStyleSheet(PROGRESS_STYLE_LIGHT)
            self.path_display.setStyleSheet("")

    # ---------- слежение за буфером ----------

    def _toggle_clipboard_watch(self, checked):
        self.watch_clipboard = checked
        self._save_settings()
        if checked:
            self._log("Слежение за буфером обмена включено.", "DL")
        else:
            self._log("Слежение за буфером обмена выключено.", "WARN")

    def _watch_clipboard(self):
        """Если в буфере появилась ссылка на видео/фото/аудио — подставляем.

        Работает даже когда окно свёрнуто: уведомление приходит в трей.
        """
        if not self.watch_clipboard:
            return
        text = QApplication.clipboard().text().strip()
        if not text or text == self._last_clip or len(text) >= 2000:
            return
        self._last_clip = text
        if not text.startswith("http"):
            return
        if not is_media_url(text):
            return
        self.url_edit.setPlainText(text)
        if self.isVisible() and not self.isMinimized():
            self.status_label.setText("Ссылка из буфера обмена подставлена")
            self.status_label.setStyleSheet("color: gray;")
        else:
            self.tray.showMessage(
                APP_NAME,
                "Ссылка на медиа в буфере — подставлена в программу",
                QSystemTrayIcon.Information, 3000)

    def _prefill_from_clipboard(self):
        """Если в буфере лежит ссылка — сразу подставляем её в поле."""
        text = QApplication.clipboard().text().strip()
        if text.startswith("http") and len(text) < 2000:
            self.url_edit.setPlainText(text)
            self.status_label.setText("Ссылка из буфера обмена подставлена")
            self.url_edit.selectAll()

    # ---------- drag & drop ----------

    def dragEnterEvent(self, event):
        if event.mimeData().hasText() or event.mimeData().hasUrls():
            event.acceptProposedAction()

    def dropEvent(self, event):
        text = ""
        if event.mimeData().hasUrls():
            text = event.mimeData().urls()[0].toString()
        elif event.mimeData().hasText():
            text = event.mimeData().text().strip()
        if text.startswith("http"):
            self.url_edit.setPlainText(text)

    # ---------- куки: файл ----------

    def _pick_cookie_file(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Выберите cookies.txt", self.cookies_file,
            "Cookies (*.txt);;Все файлы (*)")
        if path:
            self.cookies_file = path
            self._save_settings()
            self._log(f"Файл куки выбран: {path}", "DL")
        self._update_cookie_widgets()

    def _update_cookie_widgets(self):
        """Кнопка выбора файла видна только в режиме «файл cookies.txt»."""
        is_file_mode = self.browser_combo.currentText() == "файл cookies.txt"
        self.btn_cookie_file.setVisible(is_file_mode)
        if is_file_mode and self.cookies_file:
            name = self.cookies_file.replace("\\", "/").split("/")[-1]
            self.btn_cookie_file.setText("Файл: " + name)
        else:
            self.btn_cookie_file.setText("Выбрать файл...")

    # ---------- служебные слоты ----------

    def _on_browser_change(self, *_):
        self.browser = self.browser_combo.currentText()
        self._save_settings()
        self._update_cookie_widgets()
        if self.browser == "файл cookies.txt" and not self.cookies_file:
            self._log("Выберите файл cookies.txt кнопкой «Выбрать файл...». "
                      "Его можно получить расширением "
                      "«Get cookies.txt LOCALLY» в Chrome.", "WARN")
        elif self.browser in ("chrome", "edge", "opera", "brave",
                              "vivaldi", "chromium", "whale"):
            self._log("Внимание: Chrome и браузеры на его движке с версии 127 "
                      "шифруют куки и часто не отдают их. Если не заработает — "
                      "используйте Firefox или файл cookies.txt.", "WARN")

    def _change_path(self):
        path = QFileDialog.getExistingDirectory(
            self, "Выберите папку сохранения", self.download_path)
        if path:
            self.download_path = path
            self.path_display.setText(path)
            self._save_settings()

    def _open_download_dir(self):
        if os.path.isdir(self.download_path):
            QDesktopServices.openUrl(QUrl.fromLocalFile(self.download_path))

    def _log(self, text, tag=""):
        colors = LOG_COLORS_DARK if self.dark_theme else LOG_COLORS_LIGHT
        color = colors.get(tag, colors[""])
        safe = html.escape(text)
        self.log_text.append(f'<span style="color:{color}">{safe}</span>')
        sb = self.log_text.verticalScrollBar()
        sb.setValue(sb.maximum())

    # ---------- очередь загрузок ----------

    def _start_download(self):
        if self.active_worker is not None:
            return
        lines = [l.strip() for l in self.url_edit.toPlainText().splitlines()
                 if l.strip()]
        if not lines:
            QMessageBox.warning(self, "Нет ссылок",
                                "Вставьте хотя бы одну ссылку.")
            return

        self.pending_jobs = lines
        self.total_jobs = len(lines)
        self.completed_jobs = 0
        self.failed_jobs = 0
        self._cancelling = False

        self.progress.setValue(0)
        self.progress.setFormat("Ожидание...")
        self.btn_start.setEnabled(False)
        self.btn_cancel.setEnabled(True)
        self._log(f"В очереди {self.total_jobs} ссылок.", "DL")
        self._start_next_job()

    def _start_next_job(self):
        """Запускает следующую ссылку из очереди или завершает партию."""
        if not self.pending_jobs:
            self._on_all_done()
            return

        url = self.pending_jobs[0]
        self.current_url = url
        pos = self.total_jobs - len(self.pending_jobs) + 1
        self.status_label.setText(f"Запуск... ({pos} из {self.total_jobs})")
        self.status_label.setStyleSheet("color: gray;")

        self.progress.setValue(0)
        self.progress.setFormat(f"Задание {pos} из {self.total_jobs}")

        self.active_worker = DownloadThread(
            url, is_video_url(url), self.browser_combo.currentText(),
            self.download_path, self.last_quality_label,
            cookies_file=self.cookies_file)
        self.active_worker.logLine.connect(self._log)
        self.active_worker.statusChanged.connect(self._on_status)
        self.active_worker.progressChanged.connect(self._on_progress)
        self.active_worker.qualityRequested.connect(self._on_quality_request)
        self.active_worker.choiceRequested.connect(self._on_choice_request)
        self.active_worker.finished2.connect(self._on_job_finished)
        self.active_worker.start()

    def _cancel_download(self):
        """Отменяет текущую загрузку и очищает остаток очереди."""
        if self.active_worker is not None:
            self._cancelling = True
            self.active_worker.cancel()
            self._log("Отмена загрузки...", "WARN")

    def _on_status(self, text, color):
        self.status_label.setText(text)
        self.status_label.setStyleSheet(f"color: {color};")

    def _on_progress(self, value, eta):
        self.progress.setValue(int(value * 10))
        self.progress.setFormat(f"{value:.1f}%   {eta}")

    def _on_quality_request(self, presets, default_index):
        if self.active_worker is None:
            return
        dlg = QualityDialog(self, presets, default_index)
        idx = dlg.exec_return()
        if 0 <= idx < len(presets):
            self.last_quality_label = presets[idx]["label"]
            self._save_settings()
        self.active_worker.set_dialog_result(idx)

    def _on_choice_request(self, title, message, options):
        if self.active_worker is None:
            return
        dlg = ChoiceDialog(self, title, message, options)
        value = dlg.exec_return()
        self.active_worker.set_dialog_result(value)

    def _on_job_finished(self, error, cancelled):
        """Завершилась одна загрузка: лог, статистика и старт следующей."""
        worker = self.active_worker
        self.active_worker = None
        url = self.current_url
        if self.pending_jobs:
            self.pending_jobs.pop(0)  # только что закончившаяся ссылка
        del worker

        if cancelled:
            # Пользователь отменил — снимаем всю очередь
            self._cancelling = False
            self.pending_jobs = []
            self.total_jobs = 0
            self.completed_jobs = 0
            self.failed_jobs = 0
            self.progress.setValue(0)
            self.progress.setFormat("Готов к работе")
            self.status_label.setText("Загрузка отменена")
            self.status_label.setStyleSheet("color: gray;")
            self.btn_start.setEnabled(True)
            self.btn_cancel.setEnabled(False)
            self._log("Загрузка отменена.", "WARN")
            return

        if error:
            self.failed_jobs += 1
            self.status_label.setText("Ошибка")
            self.status_label.setStyleSheet("color: #c00000;")
            self._log(f"ОШИБКА ({url[:70]}): {error}", "ERROR")
            self._show_error_dialog(error)
            self.tray.showMessage(APP_NAME, "Ошибка загрузки",
                                  QSystemTrayIcon.Critical, 3000)
        else:
            self.completed_jobs += 1
            self.progress.setValue(1000)
            self.progress.setFormat("Готово!")
            self.status_label.setText("Готово!")
            self.status_label.setStyleSheet("color: #1a6b1a;")
            self._log(f"Готово: {url[:70]}", "DL")
            self._add_history_entry(url)
            self.tray.showMessage(APP_NAME, "Загрузка успешно завершена",
                                  QSystemTrayIcon.Information, 4000)
            # Спрашиваем про пересказ только если в очереди ничего не осталось
            if not self.pending_jobs:
                self._offer_summary(url)

        # Небольшая пауза перед следующей загрузкой, чтобы не душить сайт
        remaining = len(self.pending_jobs)
        if remaining:
            self._log(f"В очереди ещё {remaining} ссылок.", "DL")
        self._start_next_job()

    def _on_all_done(self):
        """Вся партия завершена — итоговое окно с кнопкой «Открыть папку»."""
        self.btn_start.setEnabled(True)
        self.btn_cancel.setEnabled(False)
        self.progress.setValue(0)
        self.progress.setFormat("Готов к работе")
        self.status_label.setText("Готов к работе")
        self.status_label.setStyleSheet("color: gray;")

        if self.total_jobs == 0:
            return
        summary = f"Готово: {self.completed_jobs} из {self.total_jobs}"
        if self.failed_jobs:
            summary += f", с ошибками: {self.failed_jobs}"
        self._log(summary, "DL" if not self.failed_jobs else "WARN")

        if self.completed_jobs > 0:
            box = QMessageBox(self)
            box.setWindowTitle("Очередь завершена")
            box.setText(
                f"{summary}\n\nФайлы сохранены в:\n{self.download_path}")
            open_btn = box.addButton("Открыть папку", QMessageBox.AcceptRole)
            box.addButton("ОК", QMessageBox.RejectRole)
            box.exec()
            if box.clickedButton() == open_btn:
                QDesktopServices.openUrl(
                    QUrl.fromLocalFile(self.download_path))
        self.total_jobs = 0
        self.completed_jobs = 0
        self.failed_jobs = 0

    def _show_error_dialog(self, error):
        err_l = error.lower()
        if "could not copy" in err_l or "cookie database" in err_l or \
                "decrypt with dpapi" in err_l or "app-bound" in err_l:
            QMessageBox.warning(
                self, "Не удалось прочитать куки браузера",
                "Chrome и все браузеры на его движке (Edge, Brave, Opera,\n"
                "Vivaldi) с версии 127 шифруют куки, а пока запущены —\n"
                "блокируют базу. Прочитать их напрямую нельзя.\n\n"
                "Что делать:\n"
                "1. Выберите «файл cookies.txt»: поставьте расширение\n"
                "   «Get cookies.txt LOCALLY», откройте сайт залогиненным,\n"
                "   нажмите Export и укажите файл в поле «Куки»\n"
                "2. Или залогиньтесь в Firefox и выберите его —\n"
                "   Firefox читается напрямую без ограничений")
        elif "sign in to confirm" in err_l or "not a bot" in err_l:
            QMessageBox.warning(
                self, "Сайт требует авторизацию",
                "Сайт считает запрос подозрительным.\n\n"
                "Как исправить:\n"
                "1. Выберите «файл cookies.txt» и укажите файл куки\n"
                "   (расширение «Get cookies.txt LOCALLY»)\n"
                "2. Убедитесь, что видео открывается в браузере,\n"
                "   откуда взяты куки, и вы там залогинены\n"
                "3. Отключите VPN, если включён\n"
                "4. Установите Deno с deno.land (нужен свежему yt-dlp)\n"
                "5. Обновите yt-dlp: pip install -U yt-dlp")
        elif "cookies" in err_l:
            QMessageBox.warning(
                self, "Не удалось прочитать куки",
                f"{error}\n\nВозможные причины:\n"
                "— выбранный браузер не установлен\n"
                "— браузер запущен и заблокировал базу куки (Firefox)\n"
                "— профиль браузера защищён паролем (keyring)")
        else:
            QMessageBox.critical(self, "Ошибка загрузки", error)

    # ---------- пересказ ----------

    def _toggle_ask_summary(self, checked):
        self.ask_summary = checked
        self._save_settings()

    def _summarize_from_field(self):
        url = next((l.strip()
                    for l in self.url_edit.toPlainText().splitlines()
                    if l.strip()), "")
        if not url:
            QMessageBox.warning(self, "Нет ссылки",
                                "Вставьте ссылку на видео в поле сверху.")
            return
        self._start_summary(url)

    def _offer_summary(self, url):
        """После успешной загрузки видео спрашивает про пересказ."""
        if not is_video_url(url) or not self.ask_summary:
            return
        if self.summary_thread is not None and self.summary_thread.isRunning():
            return
        ans = QMessageBox.question(
            self, "Пересказ видео",
            "Не хотите ли, чтобы я пересказала только что скачанное видео?\n"
            "(анализ выполнится полностью локально)",
            QMessageBox.Yes | QMessageBox.No)
        if ans == QMessageBox.Yes:
            self._start_summary(url)

    def _start_summary(self, url):
        self.summary_dialog = SummaryDialog(self)
        self.summary_thread = SummaryThread(
            url, self.browser_combo.currentText(), self.cookies_file)
        self.summary_thread.progressLine.connect(self._on_summary_line)
        self.summary_thread.progressVal.connect(self._on_summary_progress)
        self.summary_thread.summaryDone.connect(self._on_summary_done)
        self.summary_dialog.show()
        self.summary_thread.start()

    def _on_summary_line(self, text):
        if self.summary_dialog is not None:
            self.summary_dialog.append_log(text)

    def _on_summary_progress(self, pct):
        if self.summary_dialog is not None:
            self.summary_dialog.set_progress(pct)

    def _on_summary_done(self, ok, text):
        if self.summary_dialog is None:
            return
        if ok:
            self.summary_dialog.set_summary(text)
            self.tray.showMessage(APP_NAME, "Пересказ готов",
                                  QSystemTrayIcon.Information, 4000)
        else:
            self.summary_dialog.show_error(text)

    # ---------- история ----------

    def _show_history(self):
        HistoryDialog(self, self._history_entries()).exec()

    # ---------- закрытие окна ----------

    def closeEvent(self, event: QCloseEvent):
        """Крестик сворачивает в трей; если идёт загрузка — спрашиваем."""
        if self.active_worker is not None and self.active_worker.isRunning():
            answer = QMessageBox.question(
                self, "Загрузка идёт",
                "Загрузка ещё не завершена. Свернуть в трей и продолжить?\n"
                "(«No» — отменить загрузку и выйти)")
            if answer == QMessageBox.Yes:
                event.ignore()
                self.hide()
                self.tray.showMessage(
                    APP_NAME,
                    "Программа свёрнута в трей — загрузка продолжается",
                    QSystemTrayIcon.Information, 3000)
                return
            self._cancelling = True
            self.pending_jobs = []
            self.active_worker.cancel()
            self.active_worker.wait(3000)
        # Останавливаем пересказ, если он идёт
        if self.summary_thread is not None and self.summary_thread.isRunning():
            self.summary_thread.cancel()
            self.summary_thread.wait(3000)
        event.accept()


# ----------------------------------------------------------------------------
# Точка входа
# ----------------------------------------------------------------------------

def main():
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    app.setOrganizationName(ORG_NAME)
    app.setWindowIcon(make_app_icon())
    # Закрытие последнего окна не завершает приложение: работает трей
    app.setQuitOnLastWindowClosed(False)

    win = MainWindow()
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
