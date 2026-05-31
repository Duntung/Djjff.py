from __future__ import annotations
import json
import sys
import time
import threading
import random
import logging
import math
import re
import os
from collections import defaultdict, deque
from datetime import datetime
from urllib.parse import urlparse, parse_qs
from typing import Any, Dict, Tuple, Optional, List, Union
from dataclasses import dataclass, asdict
import gzip
import hashlib
from datetime import timedelta

import pytz
import requests
import websocket
from rich.console import Console, Group
from rich.table import Table
from rich.panel import Panel
from rich.live import Live
from rich.align import Align
from rich.rule import Rule
from rich.text import Text
from rich import box
from rich.layout import Layout

# -------------------- CONFIG & GLOBALS --------------------
console = Console()
tz = pytz.timezone("Asia/Ho_Chi_Minh")

logger = logging.getLogger("escape_vip_ai_rebuild_v67")
logger.setLevel(logging.INFO)
logger.addHandler(logging.FileHandler("escape_vip_ai_rebuild_v67.log", encoding="utf-8"))

BET_API_URL = "https://api.escapemaster.net/escape_game/bet"
WS_URL = "wss://api.escapemaster.net/escape_master/ws"
WALLET_API_URL = "https://wallet.3games.io/api/wallet/user_asset"

HTTP = requests.Session()
try:
    from requests.adapters import HTTPAdapter
    from urllib3.util.retry import Retry
    adapter = HTTPAdapter(
        pool_connections=20, pool_maxsize=50,
        max_retries=Retry(total=3, backoff_factor=0.2,
                          status_forcelist=(500, 502, 503, 504))
    )
    HTTP.mount("https://", adapter)
    HTTP.mount("http://", adapter)
except Exception:
    pass

ROOM_NAMES = {
    1: "📦 Nhà kho", 2: "🪑 Phòng họp", 3: "👔 Phòng giám đốc", 4: "💬 Phòng trò chuyện",
    5: "🎥 Phòng giám sát", 6: "🏢 Văn phòng", 7: "💰 Phòng tài vụ", 8: "👥 Phòng nhân sự"
}
ROOM_ORDER = [1, 2, 3, 4, 5, 6, 7, 8]

USER_ID: Optional[int] = None
SECRET_KEY: Optional[str] = None
issue_id: Optional[int] = None
issue_start_ts: Optional[float] = None
count_down: Optional[int] = None
killed_room: Optional[int] = None
round_index: int = 0

room_state: Dict[int, Dict[str, Any]] = {r: {"players": 0, "bet": 0} for r in ROOM_ORDER}
room_stats: Dict[int, Dict[str, Any]] = {
    r: {"kills": 0, "survives": 0, "last_kill_round": None, "last_players": 0, "last_bet": 0, "historical_bpp": deque(maxlen=100)}
    for r in ROOM_ORDER
}

predicted_room: Optional[int] = None
last_killed_room: Optional[int] = None
prediction_locked: bool = False

game_kill_history: deque = deque(maxlen=100)
game_kill_pattern_tracker: Dict[str, Any] = {
    "kill_counts": defaultdict(int),
    "kill_seq": deque(maxlen=15),
    "last_kill_ts": time.time(),
    "consecutive_kills": defaultdict(int),
    "kill_intervals": deque(maxlen=30),
    "room_cycles": [],
    "hot_rooms": deque(maxlen=20),
    "cold_rooms": deque(maxlen=20),
    "pattern_confidence": 0.0,
    "market_sentiment": "NEUTRAL",
    "circuit_breaker_active": False,
    "circuit_breaker_reason": "",
    "anomaly_count": 0,
    "last_anomaly_ts": 0.0,
    "volatility_index": 0.5,
    "trend_direction": "NEUTRAL",
    "correlation_matrix": {},
    "ml_patterns": {},
    "ml_confidence": 0.0,
}

current_build: Optional[float] = None
current_usdt: Optional[float] = None
current_world: Optional[float] = None
last_balance_ts: Optional[float] = None
last_balance_val: Optional[float] = None
starting_balance: Optional[float] = None
cumulative_profit: float = 0.0

win_streak: int = 0
lose_streak: int = 0
max_win_streak: int = 0
max_lose_streak: int = 0

auto_bet_enabled: bool = True
base_bet: float = 1.0
multiplier: float = 2.0
current_bet: Optional[float] = None
run_mode: str = "AUTO"

bet_rounds_before_skip: int = 0
_rounds_placed_since_skip: int = 0
skip_next_round_flag: bool = False

bet_history: deque = deque(maxlen=1000)
bet_sent_for_issue: set = set()

performance_tracker: Dict[str, Any] = {
    "hourly_pnl": deque(maxlen=24),
    "win_rate_1h": 0.0,
    "avg_bet_size": 0.0,
    "max_drawdown": 0.0,
    "recovery_rate": 0.0,
    "adaptive_mode": "BALANCED",
    "confidence_history": deque(maxlen=50),
    "emergency_stop_triggered": False,
    "consecutive_api_failures": 0,
    "last_successful_bet_ts": time.time(),
    "health_check_score": 100.0,
    "sharpe_ratio": 0.0,
    "sortino_ratio": 0.0,
    "profit_factor": 0.0,
    "kelly_criterion": 0.15,
    "roi_trend": deque(maxlen=50),
    "performance_score": 0.0,
}

SESSION_FILE: str = "escape_devil_session_v6.7.json"
BACKUP_FILE: str = "escape_devil_session_v6.7.backup.json"
AUTO_SAVE_ENABLED: bool = True
last_save_ts: float = 0.0
SAVE_INTERVAL: float = 30.0

pause_after_losses: int = 0
_skip_rounds_remaining: int = 0
profit_target: Optional[float] = None
stop_when_profit_reached: bool = False
stop_loss_target: Optional[float] = None
stop_when_loss_reached: bool = False
stop_flag: bool = False

ui_state: str = "IDLE"
analysis_start_ts: Optional[float] = None
analysis_blur: bool = False
last_msg_ts: float = time.time()
last_balance_fetch_ts: float = 0.0
BALANCE_POLL_INTERVAL: float = 3.5
_ws: Dict[str, Any] = {"ws": None, "reconnect_count": 0, "last_reconnect_ts": 0.0}

ws_health: Dict[str, Any] = {
    "connected": False,
    "last_message_ts": 0.0,
    "message_count": 0,
    "error_count": 0,
    "reconnect_attempts": 0,
    "status": "DISCONNECTED",
}

notification_queue: deque = deque(maxlen=50)

SELECTION_CONFIG = {
    "max_bet_allowed": float("inf"),
    "max_players_allowed": 9999,
    "avoid_last_kill": True,
    "max_recent_kills": 1,
    "min_survive_rate": 0.70,
    "bet_management_strategy": "SMART_MARTINGALE",
    "bpp_trap_low": 700.0,
    "bpp_trap_high": 3000.0,
    "max_consecutive_losses": 4,
    "smart_bet_scaling": True,
    "min_confidence_score": 0.72,
    "adaptive_strategy": True,
    "momentum_tracking": True,
    "anti_pattern_detection": True,
    "dynamic_threshold": True,
    "market_sentiment_weight": 0.15,
    "enable_circuit_breaker": True,
    "max_bet_per_round": 100.0,
    "min_balance_threshold": 5.0,
    "enable_health_check": True,
}

SELECTION_MODES = {
    "DEVILMODE": "SUPERIOR DEVIL - TRÍ TUỆ NHÂN TẠO (v6.7 PRO MAX)"
}
settings = {"algo": "DEVILMODE"}

_spinner = ["💎", "🔷", "💠", "🔹", "⚡", "💫"]
_num_re = re.compile(r"-?\d+[\d,]*\.?\d*")

MAIN_COLOR = "cyan"
ACCENT_COLOR = "blue"
TEXT_COLOR = "bold white"
SUCCESS_COLOR = "bold #00ff00"
FAILURE_COLOR = "bold #ff0000"
PENDING_COLOR = "bold #87ceeb"
GOLD_COLOR = "bold #ffd700"

# -------------------- UTILITIES --------------------

def log_debug(msg: str) -> None:
    try:
        logger.debug(msg)
    except Exception:
        pass

def _parse_number(x: Any) -> Optional[float]:
    if x is None:
        return None
    if isinstance(x, (int, float)):
        return float(x)
    s = str(x)
    m = _num_re.search(s)
    if not m:
        return None
    token = m.group(0).replace(",", "")
    try:
        return float(token)
    except Exception:
        return None

def human_ts() -> str:
    return datetime.now(tz).strftime("%Y-%m-%d %H:%M:%S")

def safe_input(prompt: str, default: Any = None, cast: Optional[type] = None) -> Any:
    try:
        s = input(prompt).strip()
    except EOFError:
        return default
    if s == "":
        return default
    if cast:
        try:
            return cast(s)
        except Exception:
            return default
    return s

def add_notification(message: str, level: str = "INFO"):
    notification_queue.append({
        "ts": datetime.now(tz).strftime("%H:%M:%S"),
        "level": level,
        "message": message
    })
    logger.info(f"[{level}] {message}")

# -------------------- V6.7 ML & ANALYTICS FUNCTIONS --------------------

def calculate_sharpe_ratio(returns: List[float], risk_free_rate: float = 0.0) -> float:
    if not returns or len(returns) < 2:
        return 0.0
    avg_return = sum(returns) / len(returns)
    variance = sum((r - avg_return) ** 2 for r in returns) / len(returns)
    std_dev = math.sqrt(variance)
    if std_dev == 0:
        return 0.0
    return (avg_return - risk_free_rate) / std_dev

def calculate_sortino_ratio(returns: List[float], target_return: float = 0.0) -> float:
    if not returns or len(returns) < 2:
        return 0.0
    avg_return = sum(returns) / len(returns)
    downside_returns = [r for r in returns if r < target_return]
    if not downside_returns:
        return float('inf') if avg_return > 0 else 0.0
    downside_variance = sum((r - target_return) ** 2 for r in downside_returns) / len(downside_returns)
    downside_dev = math.sqrt(downside_variance)
    if downside_dev == 0:
        return 0.0
    return (avg_return - target_return) / downside_dev

def calculate_kelly_criterion(win_rate: float, win_loss_ratio: float) -> float:
    if win_rate <= 0 or win_rate >= 1 or win_loss_ratio <= 0:
        return 0.0
    loss_rate = 1 - win_rate
    kelly_pct = (win_rate * win_loss_ratio - loss_rate) / win_loss_ratio
    return max(0.0, min(kelly_pct, 0.25))

def analyze_sequence_patterns() -> Dict[str, float]:
    if len(game_kill_history) < 5:
        return {}
    patterns = {}
    history_list = list(game_kill_history)[-50:]
    for i in range(len(history_list) - 1):
        pattern = f"{history_list[i]}-{history_list[i+1]}"
        patterns[pattern] = patterns.get(pattern, 0) + 1
    for i in range(len(history_list) - 2):
        pattern = f"{history_list[i]}-{history_list[i+1]}-{history_list[i+2]}"
        patterns[pattern] = patterns.get(pattern, 0) + 1
    total = sum(patterns.values())
    if total > 0:
        patterns = {k: v / total for k, v in patterns.items()}
    game_kill_pattern_tracker["ml_patterns"] = patterns
    return patterns

def predict_next_room_ml() -> Tuple[Optional[int], float]:
    if len(game_kill_history) < 10:
        return (None, 0.0)
    patterns = analyze_sequence_patterns()
    recent_kills = list(game_kill_history)[-10:]
    room_scores = defaultdict(float)
    for room in ROOM_ORDER:
        score = 0.0
        if len(recent_kills) >= 2:
            last_2 = f"{recent_kills[-2]}-{recent_kills[-1]}"
            pattern_2 = f"{last_2}-{room}"
            if pattern_2 in patterns:
                score += patterns[pattern_2] * 3.0
        if len(recent_kills) >= 3:
            last_3 = f"{recent_kills[-3]}-{recent_kills[-2]}-{recent_kills[-1]}"
            pattern_3 = f"{last_3}-{room}"
            if pattern_3 in patterns:
                score += patterns[pattern_3] * 2.0
        recent_freq = recent_kills.count(room) / len(recent_kills)
        score += (1.0 - recent_freq) * 1.5
        stats = room_stats.get(room, {})
        total_rounds = stats.get("kills", 0) + stats.get("survives", 0)
        if total_rounds > 0:
            survive_rate = stats.get("survives", 0) / total_rounds
            score += survive_rate * 1.0
        room_scores[room] = score
    if room_scores:
        best = max(room_scores.items(), key=lambda x: x[1])
        total_score = sum(room_scores.values())
        confidence = best[1] / (total_score + 0.0001) if total_score > 0 else 0.0
        game_kill_pattern_tracker["ml_confidence"] = confidence
        return (best[0], min(confidence, 1.0))
    return (None, 0.0)

def calculate_room_correlation(room1: int, room2: int, lookback: int = 50) -> float:
    if len(game_kill_history) < lookback:
        return 0.0
    history = list(game_kill_history)[-lookback:]
    seq1 = [1 if k == room1 else 0 for k in history]
    seq2 = [1 if k == room2 else 0 for k in history]
    n = len(seq1)
    if n < 2:
        return 0.0
    mean1 = sum(seq1) / n
    mean2 = sum(seq2) / n
    cov = sum((seq1[i] - mean1) * (seq2[i] - mean2) for i in range(n)) / n
    std1 = math.sqrt(sum((x - mean1) ** 2 for x in seq1) / n)
    std2 = math.sqrt(sum((x - mean2) ** 2 for x in seq2) / n)
    if std1 == 0 or std2 == 0:
        return 0.0
    return cov / (std1 * std2)

def update_correlation_matrix() -> None:
    if len(game_kill_history) < 20:
        return
    matrix = {}
    for room1 in ROOM_ORDER:
        matrix[room1] = {}
        for room2 in ROOM_ORDER:
            if room1 != room2:
                corr = calculate_room_correlation(room1, room2)
                matrix[room1][room2] = corr
    game_kill_pattern_tracker["correlation_matrix"] = matrix

def calculate_market_volatility() -> float:
    if len(game_kill_history) < 15:
        return 0.3
    recent = list(game_kill_history)[-25:]
    freq = {r: recent.count(r) for r in ROOM_ORDER}
    total = len(recent)
    entropy = 0.0
    for r in ROOM_ORDER:
        p = freq[r] / total
        if p > 0:
            entropy -= p * math.log2(p)
    max_entropy = math.log2(8)
    entropy_vol = entropy / max_entropy
    max_streak = 1
    current_streak = 1
    for i in range(1, len(recent)):
        if recent[i] == recent[i-1]:
            current_streak += 1
            max_streak = max(max_streak, current_streak)
        else:
            current_streak = 1
    streak_vol = 1.0 - (max_streak / 8.0)
    volatility = entropy_vol * 0.7 + streak_vol * 0.3
    game_kill_pattern_tracker["volatility_index"] = volatility
    return volatility

def update_performance_metrics_v67() -> None:
    global performance_tracker, bet_history
    if len(bet_history) < 5:
        return
    recent_bets = list(bet_history)[-100:]
    returns = []
    for bet in recent_bets:
        bet_amount = bet.get("amount", base_bet)
        pnl = bet.get("delta", 0)
        if bet_amount > 0:
            returns.append(pnl / bet_amount)
    if len(returns) >= 2:
        performance_tracker["sharpe_ratio"] = calculate_sharpe_ratio(returns)
        performance_tracker["sortino_ratio"] = calculate_sortino_ratio(returns)
        roi = sum(returns) / len(returns) * 100 if returns else 0
        performance_tracker["roi_trend"].append(roi)
    wins = [b.get("delta", 0) for b in recent_bets if b.get("result") == "Thắng" and b.get("delta", 0) > 0]
    losses = [abs(b.get("delta", 0)) for b in recent_bets if b.get("result") == "Thua" and b.get("delta", 0) < 0]
    gross_profit = sum(wins) if wins else 0
    gross_loss = sum(losses) if losses else 0
    if gross_loss > 0:
        performance_tracker["profit_factor"] = gross_profit / gross_loss
    else:
        performance_tracker["profit_factor"] = float('inf') if gross_profit > 0 else 0.0
    if len(recent_bets) >= 10:
        total_wins = len(wins)
        total_bets = len(recent_bets)
        win_rate = total_wins / total_bets if total_bets > 0 else 0
        avg_win = sum(wins) / len(wins) if wins else 0
        avg_loss = sum(losses) / len(losses) if losses else 0
        win_loss_ratio = avg_win / avg_loss if avg_loss > 0 else 1.0
        kelly = calculate_kelly_criterion(win_rate, win_loss_ratio)
        performance_tracker["kelly_criterion"] = kelly
    if len(performance_tracker.get("roi_trend", [])) >= 10:
        roi_trend = list(performance_tracker["roi_trend"])[-10:]
        x = list(range(len(roi_trend)))
        n = len(x)
        sum_x = sum(x)
        sum_y = sum(roi_trend)
        sum_xy = sum(x[i] * roi_trend[i] for i in range(n))
        sum_x2 = sum(xi * xi for xi in x)
        if n * sum_x2 - sum_x * sum_x != 0:
            slope = (n * sum_xy - sum_x * sum_y) / (n * sum_x2 - sum_x * sum_x)
            if slope > 0.5:
                game_kill_pattern_tracker["trend_direction"] = "UP"
            elif slope < -0.5:
                game_kill_pattern_tracker["trend_direction"] = "DOWN"
            else:
                game_kill_pattern_tracker["trend_direction"] = "NEUTRAL"
    score = 50.0
    win_rate_1h = performance_tracker.get("win_rate_1h", 0.0)
    score += min(win_rate_1h * 25, 25)
    sharpe = performance_tracker.get("sharpe_ratio", 0.0)
    score += min(max(sharpe, 0) * 10, 20)
    pf = performance_tracker.get("profit_factor", 1.0)
    if pf > 1.0:
        score += min((pf - 1.0) * 7.5, 15)
    recovery = performance_tracker.get("recovery_rate", 0.0)
    score += min(recovery * 10, 10)
    drawdown = abs(performance_tracker.get("max_drawdown", 0.0))
    if current_build and current_build > 0:
        drawdown_pct = drawdown / current_build
        score -= min(drawdown_pct * 100, 20)
    performance_tracker["performance_score"] = max(0, min(score, 100))

def detect_market_anomalies_v67() -> bool:
    if len(game_kill_history) < 20:
        return False
    recent = list(game_kill_history)[-20:]
    unique = len(set(recent))
    if unique <= 2:
        game_kill_pattern_tracker["anomaly_count"] += 1
        game_kill_pattern_tracker["last_anomaly_ts"] = time.time()
        add_notification("⚠️ Anomaly: Pattern quá tập trung", "WARNING")
        if game_kill_pattern_tracker["anomaly_count"] >= 3:
            return True
    elif len(recent) >= 8 and unique >= 7:
        game_kill_pattern_tracker["anomaly_count"] += 1
        game_kill_pattern_tracker["last_anomaly_ts"] = time.time()
        add_notification("⚠️ Anomaly: Pattern quá random", "WARNING")
        if game_kill_pattern_tracker["anomaly_count"] >= 3:
            return True
    if time.time() - game_kill_pattern_tracker["last_anomaly_ts"] > 300:
        game_kill_pattern_tracker["anomaly_count"] = 0
    return False

def calculate_pattern_confidence() -> float:
    if len(game_kill_history) < 10:
        return 0.5
    recent_kills = list(game_kill_history)[-20:]
    kill_freq = defaultdict(int)
    for k in recent_kills:
        kill_freq[k] += 1
    total = len(recent_kills)
    entropy = 0.0
    for count in kill_freq.values():
        p = count / total
        if p > 0:
            entropy -= p * math.log2(p)
    max_entropy = math.log2(8)
    confidence = 1.0 - (entropy / max_entropy)
    seq = list(game_kill_pattern_tracker["kill_seq"])
    if len(seq) >= 3:
        if seq[-1] == seq[-3]:
            confidence *= 1.1
        if len(seq) >= 4 and seq[-2] == seq[-4]:
            confidence *= 1.05
    return min(1.0, max(0.0, confidence))

def detect_hot_cold_rooms() -> Tuple[List[int], List[int]]:
    if len(game_kill_history) < 15:
        return ([], [])
    recent = list(game_kill_history)[-30:]
    kill_count = defaultdict(int)
    for k in recent:
        kill_count[k] += 1
    sorted_rooms = sorted(kill_count.items(), key=lambda x: x[1], reverse=True)
    hot = [r for r, c in sorted_rooms[:3] if c >= 3]
    cold = [r for r, c in sorted_rooms[-3:] if c <= 1]
    return (hot, cold)

def calculate_adaptive_mode() -> str:
    global win_streak, lose_streak, cumulative_profit
    if win_streak >= 3:
        return "AGGRESSIVE"
    if lose_streak >= 3:
        return "CONSERVATIVE"
    if cumulative_profit and starting_balance:
        loss_pct = cumulative_profit / starting_balance if starting_balance != 0 else 0
        if loss_pct < -0.15:
            return "CONSERVATIVE"
        elif cumulative_profit > base_bet * 10:
            return "AGGRESSIVE"
    return "BALANCED"

def smart_martingale_bet_v67() -> float:
    global current_bet, base_bet, multiplier, lose_streak, win_streak, performance_tracker, current_build
    if current_bet is None:
        current_bet = base_bet
    mode = performance_tracker.get("adaptive_mode", "BALANCED")
    kelly_pct = performance_tracker.get("kelly_criterion", 0.15)
    kelly_bet = base_bet * (1 + kelly_pct * 3)
    if win_streak > 0:
        if mode == "AGGRESSIVE" and win_streak >= 2:
            current_bet = min(current_bet * 1.5, kelly_bet)
        else:
            current_bet = base_bet
    elif lose_streak > 0:
        volatility = game_kill_pattern_tracker.get("volatility_index", 0.5)
        adjusted_multiplier = multiplier * (1.0 - volatility * 0.3)
        current_bet = current_bet * adjusted_multiplier
        current_bet = min(current_bet, kelly_bet)
    current_bet = max(current_bet, base_bet * 0.5)
    if current_build and current_bet > current_build * 0.25:
        current_bet = current_build * 0.25
    return round(current_bet, 2)

def analyze_market_sentiment() -> str:
    all_players = sum(r.get("players", 0) for r in room_state.values())
    all_bet = sum(r.get("bet", 0) for r in room_state.values())
    if all_players == 0:
        return "NEUTRAL"
    max_players_room = max(room_state.values(), key=lambda x: x.get("players", 0))
    max_players = max_players_room.get("players", 0)
    max_bet = max(r.get("bet", 0) for r in room_state.values())
    player_concentration = max_players / all_players if all_players > 0 else 0
    bet_concentration = max_bet / all_bet if all_bet > 0 else 0
    if player_concentration > 0.35 or bet_concentration > 0.40:
        return "GREEDY"
    if player_concentration < 0.15:
        return "FEARFUL"
    return "NEUTRAL"

# -------------------- BALANCE PARSING & FETCH --------------------

def _parse_balance_from_json(j: Dict[str, Any]) -> Tuple[Optional[float], Optional[float], Optional[float]]:
    if not isinstance(j, dict):
        return None, None, None
    build = None
    world = None
    usdt = None
    data = j.get("data") if isinstance(j.get("data"), dict) else j
    if isinstance(data, dict):
        cwallet = data.get("cwallet") if isinstance(data.get("cwallet"), dict) else None
        if cwallet:
            for key in ("ctoken_contribute", "ctoken", "build", "balance", "amount"):
                if key in cwallet and build is None:
                    build = _parse_number(cwallet.get(key))
        for k in ("build", "ctoken", "ctoken_contribute"):
            if build is None and k in data:
                build = _parse_number(data.get(k))
        for k in ("usdt", "kusdt", "usdt_balance"):
            if usdt is None and k in data:
                usdt = _parse_number(data.get(k))
        for k in ("world", "xworld"):
            if world is None and k in data:
                world = _parse_number(data.get(k))
    found = []
    def walk(o: Any, path=""):
        if isinstance(o, dict):
            for kk, vv in o.items():
                nk = (path + "." + str(kk)).strip(".")
                if isinstance(vv, (dict, list)):
                    walk(vv, nk)
                else:
                    n = _parse_number(vv)
                    if n is not None:
                        found.append((nk.lower(), n))
        elif isinstance(o, list):
            for idx, it in enumerate(o):
                walk(it, f"{path}[{idx}]")
    walk(j)
    for k, n in found:
        if build is None and any(x in k for x in ("ctoken", "build", "contribute", "balance")):
            build = n
        if usdt is None and "usdt" in k:
            usdt = n
        if world is None and any(x in k for x in ("world", "xworld")):
            world = n
    return build, world, usdt

def balance_headers_for(uid: Optional[int] = None, secret: Optional[str] = None) -> Dict[str, str]:
    h = {
        "accept": "*/*",
        "accept-language": "vi,en;q=0.9",
        "cache-control": "no-cache",
        "country-code": "vn",
        "origin": "https://xworld.info",
        "pragma": "no-cache",
        "referer": "https://xworld.info/",
        "user-agent": "Mozilla/5.0 (Linux; Android 6.0; Nexus 5) AppleWebKit/537.36 "
                      "(KHTML, like Gecko) Chrome/137.0.0.0 Mobile Safari/537.36",
        "user-login": "login_v2",
        "xb-language": "vi-VN",
    }
    if uid is not None:
        h["user-id"] = str(uid)
    if secret:
        h["user-secret-key"] = str(secret)
    return h

def fetch_balances_3games(retries: int = 2, timeout: int = 6, params: Optional[Dict[str, str]] = None, uid: Optional[int] = None, secret: Optional[str] = None) -> Tuple[Optional[float], Optional[float], Optional[float]]:
    global current_build, current_usdt, current_world, last_balance_ts, starting_balance, last_balance_val, cumulative_profit
    uid = uid or USER_ID
    secret = secret or SECRET_KEY
    payload = {"user_id": int(uid) if uid is not None else None, "source": "home"}
    attempt = 0
    while attempt <= retries:
        attempt += 1
        try:
            r = HTTP.post(WALLET_API_URL, json=payload, headers=balance_headers_for(uid, secret), timeout=timeout)
            r.raise_for_status()
            j = r.json()
            build, world, usdt = _parse_balance_from_json(j)
            if build is not None:
                if last_balance_val is None:
                    starting_balance = build
                    last_balance_val = build
                else:
                    delta = float(build) - float(last_balance_val)
                    if abs(delta) > 0.000001:
                        cumulative_profit += delta
                        last_balance_val = build
                current_build = build
            if usdt is not None:
                current_usdt = usdt
            if world is not None:
                current_world = world
            last_balance_ts = time.time()
            return current_build, current_world, current_usdt
        except Exception as e:
            log_debug(f"wallet fetch attempt {attempt} error: {e}")
            time.sleep(min(0.6 * attempt, 2))
    return current_build, current_world, current_usdt

# -------------------- CIRCUIT BREAKER & HEALTH --------------------

def check_system_health() -> float:
    global performance_tracker, ws_health, current_build, bet_history
    score = 100.0
    if not ws_health.get("connected", False):
        score -= 30.0
        add_notification("⚠️ WebSocket không kết nối", "WARNING")
    time_since_last_msg = time.time() - ws_health.get("last_message_ts", 0)
    if time_since_last_msg > 60:
        score -= 20.0
        add_notification("⚠️ Lâu không nhận dữ liệu từ server", "WARNING")
    api_failures = performance_tracker.get("consecutive_api_failures", 0)
    if api_failures > 3:
        score -= 25.0
        add_notification(f"⚠️ {api_failures} lỗi API liên tiếp", "WARNING")
    min_balance = SELECTION_CONFIG.get("min_balance_threshold", 5.0)
    if current_build and current_build < min_balance:
        score -= 15.0
        add_notification(f"⚠️ Số dư thấp: {current_build:.2f} BUILD", "WARNING")
    if len(bet_history) > 10:
        recent_wins = sum(1 for b in list(bet_history)[-10:] if b.get("result") == "Thắng")
        win_rate = recent_wins / 10
        if win_rate < 0.3:
            score -= 10.0
    performance_tracker["health_check_score"] = max(0.0, score)
    return score

def check_circuit_breaker() -> bool:
    global game_kill_pattern_tracker, performance_tracker, stop_flag, lose_streak, current_build
    if not SELECTION_CONFIG.get("enable_circuit_breaker", True):
        return False
    health_score = check_system_health()
    if health_score < 40.0:
        game_kill_pattern_t
