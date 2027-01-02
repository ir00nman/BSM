# ba_meta require api 9
"""BSM — щит-парирование с поглощением урона и усилители бомб для
BombSquad 1.8.x. Один мод: щит, усилители, 35 встроенных звуков (.ogg),
режим «Мячик» и автообновление с GitHub.

ЩИТ: нажми кнопку щита в правильный момент — вокруг бойца на 0.4 секунды
вспыхивает щит его цвета и поглощает ВЕСЬ входящий урон (после каждого
поглощения продлевается до 1.2 с). Поглощённый урон копится в заряд, и
боец светится основным цветом своего скина. Следующая атака выпускает заряд:
  * удар кулаком — весь заряд входит в этот же удар (один удар, а не два);
  * бомба — бомба светится и при взрыве бьёт всех вокруг накопленным
    уроном; заряженная ледяная бомба вдобавок пускает морозную волну,
    которая замораживает всех в радиусе её взрыва.

Кнопка щита («5-я кнопка»):
  * двойное нажатие «Схватить» (второе нажатие всё равно хватает или
    бросает предмет, как обычно);
  * кнопка «удержание позиции» на геймпадах, где она есть.

УСИЛИТЕЛИ БОМБ (нужен заряд щита; только со СВОИМИ бомбами; «заряжен» —
заряд есть у бойца или уже ушёл в саму бомбу):
  * ударная бомба: брошенная заряженная — магнитный доворот и рикошеты
    (на 300% — до 3 отскоков). Удар кулаком по своей — уносится во врага,
    доворачивает за ним, обходит препятствия, не сбивается о посторонних и
    не парируется щитом (щит разбивается, взрыв проходит сквозь него).
    На 300% строит маршрут через всех живых врагов (проходит сквозь щит
    без урона и взрывает каждую цель по маршруту). Пинг-понг: бесконечные
    отбивания (12 → 36 м/с, +1.2 м/с/с, +7% за удар); после двух отбиваний
    попадание — непарируемый взрыв конусом 50°;
  * обычная бомба: брошенная заряженная разбрасывает осколки (220 урона,
    6 осколков на 300%); удар по своей летящей — 6 мини-снарядов по
    стрелочке джойстика под ногами (на 300% самонаводятся);
  * мина: заряженная выкладывает кольцо из 6 мин, пнутая — 18 мин; на 300%
    превращается в супермину с захватом цели, следом мин и 3-фазным взрывом;
  * липкая бомба: брошенная хватает всех щупальцами (на 300% био-воронка
    5.5 м и 6 мини-липучек), удар по ней — 3 щупальца-хлыста по стрелочке
    джойстика (на 300% рой 26 м/с, 5 мини-липучек и вторичные ответвления);
  * ледяная бомба: удар по ней — ледяные кулаки, на 300% ещё и ледяной
    самонаводящийся заряд (обходится со щитом, взрывает на каждой цели
    маршрута); просто брошенная — морозная волна и 3 мини-бомбы;
  * проклятие («суицид»), спарированное щитом, — QTE и ядерный взрыв.

Режим «Мячик» (в списке игр, карта «BSM Арена»): мяч летит по кругу,
отбивай кулаком; пропустил — минус жизнь.

Усиленный бросок: с зарядом щита усиливает твой реальный бросок врага,
ящика или бомбы (чем сильнее раскрутил и больше заряд, тем дальше летит;
не отбивается об невидимые борты карты). Парируется щитом (отражает
обратно), ударом кулака (отбивает) или поимкой кнопкой «Схватить».

Работает и на «Счастливых мыслях»: направления и расстояния считаются в 3D.
Мод нужен только хосту: в сетевой игре всё считается на сервере.
"""

from __future__ import annotations

import base64
import logging
import math
import os
import random
import re
import ssl
import sys
import threading
import urllib.request
import weakref
import zlib
from typing import TYPE_CHECKING

import babase
import bascenev1 as bs
from bascenev1 import _classicassets
try:
    from bascenev1 import _classicmapassets
except ImportError:
    from bascenev1lib import _classicmapassets
from bascenev1lib.actor.bomb import (
    ArmMessage,
    Blast,
    Bomb,
    BombFactory,
    ExplodeMessage,
)
from bascenev1lib.actor.playerspaz import PlayerSpaz
from bascenev1lib.actor.scoreboard import Scoreboard
from bascenev1lib.actor.spaz import PunchHitMessage, Spaz
from bascenev1lib.gameutils import SharedObjects
from bascenev1lib.maps import FootballStadium

if TYPE_CHECKING:
    from typing import Any, Sequence

# Версия для автообновления BSM (сверяется с GitHub, ветка main).
BSM_VERSION = '4.9'
AUDIO_VERSION = '3.2'
MESH_VERSION = '1.0'

# ------------------------------- Настройки --------------------------------

SHIELD_TIME = 0.4  # Сколько секунд держится щит.
COOLDOWN = 1.0  # Перезарядка щита после его окончания (сек).
DOUBLE_TAP_WINDOW = 0.4  # Макс. пауза между двумя нажатиями «Схватить».
USE_DOUBLE_TAP_GRAB = True  # Щит по двойному нажатию «Схватить».
USE_HOLD_POSITION = True  # Щит по кнопке удержания позиции (геймпады).
CHARGE_TIME = 10.0  # Сколько секунд держится заряд, потом рассеивается.
RELEASE_MULT = 1.0  # Множитель отдаваемого урона (1.0 = весь поглощённый).
# Взрывы в обычной игре ранят ещё и ударом о землю после отброса; щит гасит
# отброс, поэтому урон взрывов засчитывается в заряд с этим множителем.
EXPLOSION_ABSORB_MULT = 2.0
PUNCH_KNOCKBACK = 1.4  # Отброс заряженного кулака относительно обычного удара.
PUNCH_SPARK_SPEED = 3.5  # Во сколько раз быстрее (и дальше) летят искры удара.
SHOCKWAVE_RADIUS = 3.0  # Радиус ударной волны заряженного кулака (метров).
SHOCKWAVE_PUSH = 400.0  # Сила, с которой волна отбрасывает всё вокруг.
IMPACT_FRAME = True  # Кадр удара (как в аниме): экран на миг темнеет при
#                      ударе с зарядом от 100%.
MAX_STORED = 3000  # Предел заряда (1000 = полное здоровье бойца).
BOMB_RADIUS_MULT = 1.6  # Радиус бонусного взрыва относительно обычного.
PLAYERS_ONLY = True  # Только игроки (боты щит не используют).
SHOW_HINT = True  # Подсказка про щит в начале каждой игры.
FX_STRENGTH = 0.65  # Сила искажений и тряски камеры (выразительно, без перегруза).
FLASH_STRENGTH = 0.42  # Яркость вспышек (насыщенно, без выжигания в белый).
FROST_RADIUS_MULT = 1.0  # Радиус морозной волны: во столько раз больше
#                          радиуса взрыва заряженной ледяной бомбы.
FROST_TIME = 5.0  # Сколько секунд держится заморозка от волны.
FROST_WAVE_SPEED = 12.0  # Скорость фронта волны (метров в секунду).
ABSORB_GRACE = 0.25  # Щит продлевается на столько после каждого поглощения
#                     (чтобы цепочка взрывов нескольких бомб впиталась целиком).
SHIELD_MAX_TIME = 1.2  # Предел длительности щита вместе с продлениями.

# --------------------- Настройки усилителей бомб --------------------------

IMPACT_SPEED = 12.0  # Скорость ударной бомбы после удара (м/с).
IMPACT_FLIGHT_TIME = 4.0  # Сколько она ищет путь к врагу, потом взрывается.
IMPACT_STEER = 0.3  # Плавность разворотов в полёте (1.0 — мгновенно).
IMPACT_ACCEL = 1.2  # Самонаводящаяся бомба разгоняется в полёте (м/с за сек)...
DEFLECT_SPEEDUP = 1.07  # ...и на 7% при каждом отбивании...
DEFLECT_MAX_SPEED = 36.0  # ...но не быстрее этого (м/с).
PANDA_SPEED = 20.0  # С этой скорости отбивание — «внутренний покой» (раз).
PANDA_TIME = 0.7  # Сколько бомба кружит вокруг отбивающего (сек).
DEFLECT_WINDOW = 0.25  # Удар засчитывается, если нажат не раньше стольких
#                        сек до встречи с мячом (сколько угодно раз).
FIST_RADIUS = 0.5  # Плоские карты: мяч отбивается касанием кулака — в таком
#                    радиусе от кулака бьющего (метров).
FLY_DEFLECT_ZONE = 1.0  # «Счастливые мысли»: зона вокруг бойца (метров).
PINGPONG_TURN = 5.0  # Как резко отбитая бомба доворачивает (рад/с) — плавно.
SPIRAL_RADIUS = 0.25  # Лёгкая равномерная спираль в полёте (метров)...
SPIRAL_RATE = 10.0  # ...и её скорость вращения (рад/с).
CONE_AFTER_DEFLECTS = 2  # После стольких отбиваний попадание — конусный взрыв.
CONE_ANGLE = 50.0  # Ширина конуса взрыва (градусов).
CONE_LENGTH = 7.0  # Длина конуса (метров).
CONE_DAMAGE = 900.0  # Урон в конусе вплотную (+ заряд бомбы), к концу слабее.
THROWN_IMPACT_SNAP_RANGE = 5.5  # Магнитный доворот брошенной ударной (м).
THROWN_IMPACT_SEEK_RANGE = 10.0  # Дальность донаводки после рикошета (м).
THROWN_IMPACT_BOUNCES = 1  # Число отскоков брошенной заряженной ударной.
THROWN_IMPACT_BOUNCES_300 = 3  # Число отскоков ударной при 300% заряда.
THROWN_NORMAL_SHRAPNEL = 4  # Осколки брошенной заряженной обычной бомбы.
THROWN_NORMAL_SHRAPNEL_300 = 6  # Осколки обычной бомбы при 300% заряда.
THROWN_NORMAL_SHRAPNEL_DMG = 220.0  # Урон осколка обычной бомбы.
THROWN_NORMAL_PULL_RADIUS = 5.2  # Радиус втягивающего рывка обычной бомбы (м).
THROWN_NORMAL_PULL_RADIUS_300 = 6.8  # То же при 300% заряда (м).
THROWN_NORMAL_PULL_FORCE = 900.0  # Сила короткого рывка к центру.
THROWN_NORMAL_PULL_FORCE_300 = 1350.0  # Сила рывка при 300% заряда.
SHOT_COUNT = 6  # Сколько мини-снарядов даёт отбитая заряженная бомба.
SHOT_MAX = 12  # Сколько снарядов можно носить.
SHOT_SPEED = 12.0  # Скорость снаряда (м/с).
SHOT_LIFETIME = 3.0  # Через сколько секунд снаряд взрывается сам.
SHOT_DAMAGE = 500.0  # Урон снаряда (1000 = полное здоровье).
SHOT_BLAST_RADIUS = 1.2  # Радиус небольшого взрыва снаряда (метров).
SHOT_HIT_RADIUS = 0.6  # Снаряд попадает в бойца, пролетев так близко от его
#                        центра — с первого же мига полёта, хоть вплотную.
MAX_CHARGE_TRIGGER = 3000.0  # Особые усиления при полном заряде щита (300%).
HOMING_SHOT_TURN = 3.2  # Плавность самонаведения полных обычных снарядов.
IMPACT_TOUR_STEER = 0.10  # Мягкие, хорошо читаемые повороты ударной на 300%.
ROUTE_BLAST_RADIUS = 1.25  # Взрыв на каждой цели маршрутного снаряда.
ROUTE_KILL_DAMAGE = 10000.0  # Контактная на 300% ваншотит основную цель.
ROUTE_TURN_TIME = 0.32  # Заметный боковой вираж после каждого попадания.
ICE_ORB_SPEED = 11.0  # Скорость самонаводящегося ледяного заряда.
ICE_ORB_MAX = 3  # Сколько ледяных зарядов можно накопить.
MINE_RING = 6  # Заряженная мина выкладывает столько мин ровным кольцом...
MINE_RING_DIST = 2.0  # ...на таком расстоянии (соседки тоже в 2 м друг от
#                       друга — вне радиуса взрыва мины 1.4 м).
MINE_CHILDREN = 2  # Пнутая: каждая мина кольца выбрасывает ещё столько...
MINE_CHILD_DIST = 1.9  # ...на таком расстоянии наружу (цепочки возможны).
MINE_SEQ_DELAY = 0.12  # Мины вылетают по одной с такой паузой (сек).
SUPERMINE_RADIUS = 3.6  # Радиус сенсора 300%-супермины (метров).
SUPERMINE_KICK_RADIUS = 4.2  # Радиус сенсора пнутой 300%-супермины (метров).
SUPERMINE_LOCK_TIME = 0.28  # Задержка захвата цели перед сейсмовзрывом (сек).
SUPERMINE_CORE_DAMAGE = 1200.0  # Основной урон супермины.
SUPERMINE_AFTERSHOCK_RADIUS = 5.0  # Радиус второй сейсмической волны (м).
SUPERMINE_AFTERSHOCK_DAMAGE = 500.0  # Урон второй сейсмической волны.
SUPERMINE_CLUSTERS = 4  # Число кластерных зарядов при взрыве супермины.
NUKE_QTE_TIME = 3.5  # Время на QTE ядерного суицида (сек).
NUKE_QTE_KEYS = 6  # Сколько кнопок нужно нажать.
NUKE_COUNTDOWN = 3.0  # Отсчёт до ядерного взрыва после QTE (сек).
NUKE_SLOWMO = 0.35  # Замедление и наезд камеры: столько секунд до взрыва.
IMPACT_RANGE = 25.0  # Дальность поиска врага для неё (метров).
IMPACT_ANGLE = 45.0  # Насколько враг может быть в стороне от удара (градусов).
ICE_FISTS_TIME = 8.0  # Ледяные кулаки: базовая длительность (сек)...
ICE_FISTS_PER_CHARGE = 0.01  # ...плюс секунд за каждую единицу заряда...
ICE_FISTS_MAX_TIME = 20.0  # ...но не дольше этого.
ICE_FISTS_FREEZE = 3.0  # На сколько секунд замораживает удар ледяным кулаком.
ICE_MINI_BOMBS = 3  # Сколько мини-бомб разбрасывает заряженная ледяная.
ICE_MINI_DELAY = 0.7  # Через сколько после основной взрывается первая...
ICE_MINI_STAGGER = 0.2  # ...и с каким шагом остальные (сек).
TENTACLE_RANGE = 3.5  # Дальность щупальцев заряженной липкой бомбы (метров).
TENTACLE_PULL = 160.0  # Сила, с которой щупальце подтягивает врага.
TENTACLE_300_RANGE = 5.5  # Дальность щупалец 300%-липучки (метров).
TENTACLE_300_PULL = 280.0  # Сила притяжения 300%-липучки.
WHIP_RANGE = 60.0  # Дальность щупальца: на всю карту (метров).
WHIP_ANGLE = 15.0  # Конус поиска цели от взгляда (градусов в каждую сторону).
WHIP_PER_BOMB = 3  # Сколько щупалец даёт одна липучка.
WHIP_HEIGHT = 3.2  # Как высоко щупальце вырастает из земли (метров).
WHIP_CRAWL_SPEED = 20.0  # С какой скоростью щупальце ползёт к цели (м/с).
WHIP_300_CRAWL_SPEED = 26.0  # Скорость роя 300%-щупалец (м/с).
WHIP_CRAWL_TIME = 12.0  # Сколько оно ползёт, прежде чем сдаться (сек).
WHIP_FUSE = 0.8  # Через сколько взрываются налепленные мини-бомбы (сек).
WHIP_MAX = 9  # Сколько щупалец можно носить.
WHIP_300_MINIS = 5  # Мини-липучек на цели от 300%-щупальца.
WHIP_300_LASH_RANGE = 4.0  # Радиус вторичных ответвлений 300%-щупальца (м).
BALL_LIVES = 3  # Режим «Мячик»: жизней у каждого по умолчанию.
BALL_SERVE_DELAY = 1.5  # Пауза перед подачей нового мяча (сек).
BALL_TURN = 1.5  # Как плавно мяч доворачивает к следующему (рад/с)...
BALL_TURN_RADIUS = 7.0  # ...на скорости — дугой не круче такого радиуса (м).
BALL_HIT_SPREAD = 45.0  # Боты отбивают с разбросом в сторону (градусов).
BALL_SWING_LEAD = 0.27  # Боты замахиваются за столько до встречи с мячом (с):
#                        у удара есть замах, кулак успевает при 0.18–0.36 с.
#                        Засчитывается только настоящее попадание кулака.
BALL_RIDE_BOOST = 1.2  # С тем, кто держит, мяч тянет сильнее (он тяжёлый).

_DAMAGE_SCALE = 0.22  # Как в Spaz: node.damage -> очки урона.

# Captured when the plugin switches on (not at import), so plugins that
# patch the same Spaz methods chain instead of overwriting each other.
_orig_init: Any = None
_orig_handlemessage: Any = None
_orig_pickup_press: Any = None
_orig_hold_position_press: Any = None
_orig_drop_bomb: Any = None

# A charged punch in flight: the victim folds the bonus into the punch's
# own HitMessage so the release lands as a single hit.
_punch_bonus: list[dict | None] = [None]

# Charged-bomb bonus waiting for that bomb's own blast hit on each victim.
_blast_bonus: dict[bs.Node, list[dict]] = {}

_TICK = 0.03
_ICE = (0.28, 0.72, 1.0)
_SUPERMINE_COL = (0.98, 0.34, 0.10)
_SLIME_300 = (0.34, 0.90, 0.16)

_orig_bomb_handle_impact: Any = None
_orig_bomb_handlemessage: Any = None
_orig_set_land_mine_count: Any = None
_orig_curse_explode: Any = None
_orig_jump_press: Any = None
_orig_punch_press: Any = None
_orig_bomb_press: Any = None
_orig_on_move: Any = None
_orig_on_move_up_down: Any = None
_orig_on_move_left_right: Any = None

_SLIME = (0.26, 0.82, 0.18)  # Tentacle color (rich organic slime green).

# Built-in fallback names if custom .ogg files cannot be written to disk.
_CLASSIC_FALLBACK = {
    'bsm_shield_up': 'shield_up',
    'bsm_shield_parry': 'shield_hit',
    'bsm_shield_break': 'shatter',
    'bsm_shield_charge': 'powerup01',
    'bsm_punch_light': 'big_impact',
    'bsm_punch_heavy': 'big_impact2',
    'bsm_punch_ultra': 'explosion04',
    'bsm_bomb_infuse': 'powerup01',
    'bsm_charged_blast': 'explosion05',
    'bsm_frost_wave': 'freeze',
    'bsm_impact_launch': 'super_punch',
    'bsm_impact_bounce': 'impact_hard',
    'bsm_pingpong_hit': 'punch_strong01',
    'bsm_pingpong_fast': 'super_punch',
    'bsm_panda_orbit': 'gong',
    'bsm_cone_blast': 'explosion01',
    'bsm_normal_charged_blast': 'explosion05',
    'bsm_implosion_pull': 'explosion03',
    'bsm_shells_load': 'metal_hit',
    'bsm_shell_fire': 'laser',
    'bsm_shell_hit': 'explosion01',
    'bsm_mine_kick': 'punch_strong01',
    'bsm_mine_deploy': 'bomb_drop01',
    'bsm_supermine_arm': 'activate_beep',
    'bsm_supermine_lock': 'race_beep2',
    'bsm_supermine_boom': 'explosion03',
    'bsm_ice_absorb': 'shatter',
    'bsm_ice_punch': 'freeze',
    'bsm_ice_orb_fire': 'freeze',
    'bsm_slime_grab': 'sticky_impact',
    'bsm_slime_whip': 'splatter',
    'bsm_slime_nova': 'splatter',
    'bsm_nuke_alarm': 'alarm',
    'bsm_nuke_boom': 'explosion03',
    'bsm_ball_serve': 'ref_whistle',
    'bsm_ball_ko': 'big_impact',
}

# Embedded mastered audio/*.ogg files (zlib + base64).
_EMBEDDED_AUDIO: dict[str, str] = {
    'bsm_ball_ko': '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',
    'bsm_ball_serve': 'eNqFenVYVN/z/yWkRTqXklwFpWEpadiFFVhYurt7CZUOkW5wCUFZASlpUAGlW+kGgw5RQUBR+V3w8/7E8/vje5/DvXNfM2fmzJyZc87dBx0nJ30AH/jX1XSI9T9/rhlHcOOx4wV4+dq6+J0DeKqVfyXCpfEuni14Ouc9gf/uec6RZPj4m1L17L+uCIK/asRBrrGLt/MNHV8nTncXW8MLlBPOKSosKiwsJSzOKYBysMfYuXg6cap5Brj4enl6OHj6Qy/MX/qr46qyiiEeoAgAPH5M19RxfgzRVCzKusyfIMqjbrvMytrUkRBRbbMhXr9UrpIi5TgzgYh3qWjgvMN9pSC66HglEq5oXnnj9Ch+eZCKg4GYyzlGpfzPTQ3mDHKVSNiiPwlLU0StSZ9AQMyYCsQ2OaOvKLdgoyphoByPhKZuFBFsExLdKSgQH9kt3MIQTSghkBi5Ktw/GUWuHIeNgkucsEQ7KQUx/LXBo6SZGkWk1M8Ura4EjoAI1kIXPaRUxhJ9DUbCEc0pbk8PpAJA0WOB+McCZFQsdWRAPwBQKerR9flABtIgA7UQcpLLJpfAYAAkoJxmfIlm8qpmOo9JOu9FW3/wTHCo7qKJXnTXBABdPQo1Hzrii372AEBSJB2PM47HOcdvxCWTRMdW4gPhAEAImhFX0ZfTyFR9a4CeafJY+K9mlu3AfNEdjCHVuItjOVGcMAEz0cU8gMMIp44X7g7/J8jhTAjKx6RVsJX8T0UmlFhELYwtX7MxOD0vvhW2ke83OrCeLzIKUo/zTSiwoNxGfneRCdlfir82+B322jnlM7plnU/dC1J8VcGp2KRGkLpU5ZKM1aoFKc3WYFSeVuOFvn9u2z1bkHzac6qsrTU7710PSOn0bi3nU43+j9xFkEF/Falik2wWoSTjG86c6tS2LKJbSsebwqQsUfnK22ObziWZMiS8WT4oBP/fgOMDiiRcMXQozX9utnFcsUy+g9DSokjEtfKyx4miQ4L1wxc3md3KekpZCpFuKpXrVd0ofQ+JaWO3z7ANbFSDoalbVSMKAcVlosgu4scJjkWZiNk+Ve+vUmhpvi/ZtbK/4eQ8nxoA0PkGGaNm+0/7CnlLzatHAzahCVGJCX01NMZhJhtj0hxiNhtjcRyyBLYTjI1xtoPJ/7S/roOFzgnm+V9HoL1MfsOwTZ5Mqn/cBCcU8KbTuMg3eB2P1jjPyLigzoG4Dq28Hp3ahDh6jN5CT8pDT9JhQsJCX9ICbehhlO1h1oRZyHFYOA5Z+a9mQXzhIg0AyKRzQ9OvQtM/SSfzwBWd+68BikTnyRL/USD5k3Q6Dzyd1yXdKTi77CF262HhtWcXIgDVucj5Ff80KL48KL4sKHkzLt35YXZZOfb64NPdF9U7/1cjv0hwHgDw59Hw5dFA8aihQOIiuuEU59GFdInwqPkKDo2L//VxjFYeDKiRf8R/TwAAUAw8pxsagyBpeKdQQmh9oSmU2pQ++v+6kBPiSFowsKTnBfvO1G+4KidZabMyp1+gpGjmNmy9ZGZYIDJ/g0rELrcPJaJC0ZutFJ15CQwaIaAHVpJIv0g3xHcUvs2jNgq7xobrhWmUP5nUQ9Q+NZVF4JoM3D7lg6+DAjhTrQo2nIHbs1qwE0AM/pEXv0ulx1OkA4AIChQZNCbTdhS6kYoahK1DbONhpfl2ozCBgsxBGH9BBg0UB75CN/IzR+Hr+RnjcAHQ7ddgYr5WFhC3VwOo+IH33hBkhjiSjhdJq6ZDZzFDqzaVJT4iLqFngEbSIacM0CYMSHQ2L1IMiaRD69OqoenR+tlIdKPDW3GPOQP0EgN6qsnB7CjEKBuzJIacO38FuRjw1aLJYynn36rQMwboBUmQK6Hnb6GHdjABNQdYmMygjaZDQO6UPnKOHo3ORs9NOaCzMVb+6CVDi7kZtMl0yMJ0jNV0SGfZsxeeg9XVFXWVp3U3Tl/s7WTCJ7TPBzSlqodGGjV66GM8zGjVZujRU9lq+hhQS4gVxmFuRnUMo4bOcjg3meVgEehg1Ax28UAHhKz4W1jkYCyMHc2OYyYwGIsshxUjB5NjB4u+aczKsfZEE3JmCjOBxqxMY9YeeiycgN0w6OwYK1BuJuZDsOcSY6EeGrOUaWEFdmP0tJKab/eUq/GwW1Coq+Gm0Gh/LmixIPmiHZmLWdpkVfkgFSs+0eAB6lvyt7DKwSw577zQNUBbGDnMHaONjkLAQXw4CllhQs8cgyGPncousDkOwX0mz0I3xYAj2Mj1sDAO/bT5q13UH2MG9q0dbq+We+njH6sA1jwRBKxubQGCmNhKEuAjIcAUna+irRRHFwUuBdDoVFQ3U/QwDMrsh1KGlsegUAlMUakwPl6/2wiBYpwuQqs4eloZWhuDMnWvmsKaJkhEj5sK4Bp1EQnlOBYzNwn1RKX+/Ix0GD8u84IxDLtWEAUuoeBCZyoI7TGG8fNGJSOIuXDpCG1eHJPKtdqsTFuQMWvq3tqT6yeA60lHuPPijM20YU1MfsnnxvkvjOMaUSi3LD8UqMqBEnENVIVAiIAMUBWlMgJUpY8AR2V7HTpljHCtBVVpiUzrohJAhhZCBFTlWbs2reQsVEJjJ8Dby2BXXdXIogL9a3yKwa6q7dw4b286IunceFIruBzerl3Dmla29sy6ebR+x/q9K2801dduPR9V6yUTv89tUe9AB3t0EYlVjaZmibD7/zIe3wiqcqs9AhmgKi2ERBOTW7LEEda0AmS4udauY/32RdZn9d0kmpncQBumoKr1aTvwvERACS4PfJkRYN3jn9c9IRdChKhYKU5ko0ScRGQ9PzNeZIOzBCWyDolGiW5wZqajzikUGa4kHeVWnIlCuVaBdY9/Xves4rwMxGDZ8gKpZIC1N2Tom5yeOHouQHDgQHVMHKwstgsErD6Pob8IBrN0IYPGWFgcq+pJgAiY4PJ/EZOjkAmDC6QpxkocbQQi2Q4rxhYXCMaMyXDqHPEwk4o1m8EsHcfYwGSaPXde7J92fpXtA4AvhMRAET6roYY0lIVc8GJU4MENnFslTa4oKnAXxVGhEODayOQNHkuEiynoWOpogDgwV0nSwC0yKfN8n0y72CxplP/ngPb/3y4BJzrSwMmt2SJorbRiMdd1vHBQ6WsmXK4vhQwpVCIRRlScmQlGyiZRhARXMmmqleVHhYCXN87aVuZH6aIQVT0sdmBOTZtW1k5jZcG8ZXCrhM1CEC5CvcZ+o23HqSg3kWlTv/22nGnbSomNxSiqzgY6u+rWo/d396FNpm4j8iec0bq1U6Z+X84Pegkix4tRX8ADpnkibIM9+ssbYhsACIwiAFQjk8QqeQrok4kYz70lIQU4qWzBCc4H6xB0G5SGgP4I8KIuMEplEl77fzBcZuJfOVJcZvq/MTAliv5iKMQFRnJObf0bg57H5y/F+28KF02FEPhLZVIpQ/9F0Sj/g6X/G0Oh/sHAqfoXlYmCg0cFiDSYqkxK/MxoBpsnpIzs4Rf5C+7YdN2G+g8KlIZFnMq5SETKypUR0FgRlUHOp1B9Mq4YLr94LvziHkOtHnBbpSIESMAQCCvqChMAFJRUCsRK/IreDeCxUtk+VlNckPA+cRZALUIP8PAJrOIrxvSozfdc8md+H3njswyVMlUkVfdHgEzz9RtSKbmvsfyL7wkLHqOILz5OwNm/AgB9l6ioxyDqsb1EGvf7iDU1L/byfuA1MfCaC19VVfx+WnHtm7EPX/FoaP79FUNISHjxxL+g/37hKOr/5wvnHJ9I401hEhQSHurrf/tm6O3b/v7ukf7+0TdNVfVl1RRGEJ6lKx0Kk5SSmja9v1ckLK4PVegn3iz2N6Q41jbrkU36kzG09tmT6HkF3i9r49CINtckpBKAIQMUJhSfP3hrXrEp1/zLuYm35VswadTaOG+E5SpHjp0q4y/72aPwFDx8XVJU22vzILHVkm4ophBGZ3T1fl7NXRY5x273l2EDicO+k4usWzvuFD8F2GNJTevC6bvvhf74un9LYTFs1q7wrra1viCK53t/r6oaLMKX30o7ZeFjFYzFi59l/NVbe35J/kqC1lCzK+W8ijthDz+W1redzdyTucQ0LKFSeLeBXqcusY8gnGM0Rq/5SbRSCbaUIliNPJFKtHFD4112zKAF1h5r12ONeym69EdCnme/x4nI5m7S5N6k5831Mx2sDYfU7UmGbGfSXhXzyWa/M4yKWUVgdUah68vCm4eBwiVPjUSCTB017m1VElkFk0mzofUzc6y1pcjYoezqnJx4gLutm0v9MvZzghBe+KaDMyRL0WQP+XVl9jDfg1+k7WPdwyWhLAPyQ12xlepPdzo63Q8SX401a23GN9dfOarz3vEwh+RcoV9zYYkm4FZej89N8dvf2XO8kaX0+WoMq5grXKJ22LNxVvQ2SavNpff7pV9Ebh9GlYxB+ayI+VVKHHY4PwjZaD31XL9TUcatk/6kTcrS3jmeCnZkbGSWFd0bfGtxiLflwZYXPmVzk9F31RDL4QjVtwOs+iV/JLfrwn+sV7AXMrNbA+IR9OE1wWIm3C+Sk5n9Cd8xBgDO0S62h4m0sz7HTS+caO6zMGdpD93+rS+8f7i4UPqMdXMLLtZy53udz9Au304K/4AEt81lg6sevPzq3TWp+sSP2YlEdVgXCj7++OlYbc2bvNo+GOkF/HIdyCh1t1kmFsnCwvwVyiDv5bLLzO8NqiU0bG5KpT5XqRwtFFW8NcGWvEE1Z9HCaOpdwJSQ0V4EWZorMOEppNihWdw5KP60aZNnZL1vH6Hut/Em04MBY+847Q9YMrPjUwGA9f5nyFz2nQeLn2WBohneLud8xa25WP9mxsVeFdjwt28KPqxNhEKfV5pPXT1tm8Upq2j2RBiv2cPMDe63CCShVhMHPzf2FAb76uEa9WR4va9kCUk9bVYKtrWumBw/k9sW8652i38bHfPIbKqlwf1KxiJ2pymDl5g9wgRDt2B1rUYzZLuUTrwTe93N3RdY17K9M54/9fLOl9U6Uf6iRc8rtjZu6/1ni+n1hUHqaj8h4c3zrkI3d31H+fDwsf14d6VKf2hnhGr5LCldWSZhJ9J8DbDnlrzi8wuKZTFtKLqEXLrrqD72jrSSwVT26DR4PDl1W85jZs3NpYPj962w2Wp5ZG4bi05GpkqPI1GQZTsmPJpqovYhjXeWUWyIAEttSJRaGbnA9DaFjl47KQZZzjFelarXrB0eF1+s/QE7sypu/SbxYIpoFTX8vZ/uTjgLEXLvHu37n6YWw2paw7Qpi/KsWysjvYlfvAcNng/aOvQOXyG+Kygh73OnsSCdPja2bqz9iHjbNMaHWPzgXjW9AukoPuXz8Cu6waZtffP6Lp8JJAmL2C2fPtCbjBAlDWu0OxVJlPgQZAcvvZ+IlIN/lJ6CrBRJ7T2j7eDgv8xhuZC7YHYrGnBjyDLtlHSrZUm8siwzXg+xULX+bvd+eZExiUXjAyWE4+PM+ujXItjCVaEpybjXj82bqok7y6p3Ba99bewuzO/DMlk+fPCEzm1x4FJXUdC+dNxsP4dj5UxEQaBjctypQj0NY8OzUgrBu+y96+5pL9c+kYkcRvYk1pGV5T/i3+e6qet6ZNOuAbD/YLMFV9j3L6ndRg6HfVLvU7Csrr/CKzp+Dofj47SkM0J2v/s++bqwTbHzUeTDja4hLRIF5KBfo3yQ3Yl/3fMspizvtTG8U3M9Cok9+9trEHs1pl9ZFhPOx8ufSR8UPphccnc73m3Q057Y2L7unaA7c+3Y2TkQ0mgq6l6792ZEy2NWskkxIVjpKrHsGg/9sz68KRIoXRLv97tuXl1Nxi1zQb4lL29fIV9TQ9L8FrOQ9O1I2Xb/0ejn6v+tb7ZuudVjQ+zuQ88hPTiBKtLaVqP0kuUWW9FFxYs5Tc/JxM8uSYs60fC0vgcAS01Jy17TIoqKgvqlM/cfis0jfGlCfXQFNcOHz9+UjJOKXyubmcvauWL3MbJjmC4ELRu1wmrp0c81zWLr2Vz9oteIVPTthhD/smq8Ankxl8pNJuQvcQ8qk621dmOh/HC+B9VZpI++89q0w4hrn4pluDLJ+FS+tz4z1S8Y7LZuVmGk47czN+h6wLT02r2t5n6/LpvFryXDUw2lS0vM7QQOTE9fef5AZEdIOfzk/u1xJ+8ALu5IK26GAGenk4QqPBEvn6KPbImymDFN120kMheP8+4gVCYi7U+wf5Xf3CdhqfbAxGZZXNLhL2LsYyb9qBq31cPDgQOyl+pb2qSFhyPuDdI3x7dOGBLbHeR/j0Q4m8m3Zee+fV2FzKwcnT9+1GxS7FmuoTO6N1+7M6pa0dEFjbDvHOOYN4Uqd6y8W1jYmkmeCghphow8a5jJ/ZX9PepYZkJ9YcQsuNREfXQniG2FykzbkFTu9nKt8mluXDYL7vKkDGa1mpwxetFwVa9/Hyqn8GMEju9LbozXlLtT1Xf02fSJybvLwEORjDXC7KPcUWvlKrv2EpqfjUHUn+CMe2lnnxZ3TwJL0fpz85Jr5Xkv9hE374lNtHqc3tz07KhelNr6+pnwKZo9zGa9ZusQxn45x/oRM6rQUKA++NPSYL640uzor/ey97hGgHvZ3x/dtnV+2d647thlfHdySFNYXIvyo3Q+9bzy88ooaeMKnpw3H4VumDXYpfzcYLDrqZA9+2ZEW96ZyvOY+osUx9PktNlM1qphs+TddqMVGbblTTYisFpeN983XdFasp6+rHijRR0oysmkpY8auDtheGu4uVBS3p4i6cNZXm+Te47JN5whdT8bc6C/1PLRxyO7ocjLJsPthpT1ZO2kUrajYzBXls4+G2RNQUfukavbZY558tXZzAKbQVnGAPrW4QQqutcLyeVXLdstK/eQS0QwTr0786rcNs070yTcdbfKprI/vPbcXlNFfUmZhQXS0pwlNTgnHr/2VMMG1+jk4T50vnLmtWw8m7orsJCGFeskehk5yOjFC/pACKSG04u526W33t0wGZVknAVeb9ocKosQah1KptewhdrTasAOjBEWPQ8+jw93rbCHhV7VnlgOooquEnMqfXe0tz3g4daEWDbPJeRHh4z7ePJ86Awpx2TWy7eIb8npNVcMkky06ZItpDWqN6MOO+NqH+sTDjuYivAhx0UXDj+5SruEvO5AiY9oLp/5+z/GaPAiIWal88t8GNnYl6RJanRaMf0+DffyyruwJyUDHBYK5NuOO40eY6TL1PanT5N9O/YIJ7lPPGnmEGN4y/1sRHgknPjvl65OzHJ92kyapSySCIlouxwuCIdi6hR/7J+EfSxv/VD+g8bvhuR9+/LPWYVjrmhmjm7NUmsrYk/WxjgUeXsT96uAlOaQ9iz6vrUAQV0x+Hyyk5d7B9S3j2ysDE1hd6ix9EYaBnfaKaFAlOcN0z5WNRj6jWVvDKdJdQn63SH5aKSNwy/n7qDyvpt4m13gGJ8XL//dBzAyp8JSxmarPuJJEr/dV0KB7P06y1mqXjNtyt2Kxns/snf83sAaE4WxHooEhf1/E2tqVSC2tOs1icQQni/eMami47AA3JpLe1i2r+OPR9u9xD87YRDTihp5k3wyi+jfx73ehgk637+gH0EDXDl1nO5LKr8q0Qg7k6w3bDdIYiybd2zHWBrcGVK2ilrLzHwYapmiMGaqlOZYwwyfy6H5QoKq3X41nAwXCJ7Va735zQX4gxsZ1WVb3XgeYLNbORuvXDUrmA5hZLXSPVFNPi40J3B7aLE8Q/5j9fnlFw5/LKc3ZtzGb2vXbq3RScfvcO8/f2gCLA9NURMAQP7vZRe2EmSfj3Sdwrjjfb67T0Wf8Ohm3xxKLJ9mdE9NHYYd/hrc3Tc5xV7rq+8MlQ2Gqqy7FhYPPBJmn0eyyMDZ+jwmdvZgcnI/Esbt6n1m+PNkOFfI5TNuUVsZcEI935/szV2yDw3R+j6lTLN9gqJ85CXrZsM3oiEWAJ941eDf8mXfIzT1QXIF08at7PIq7dmbY7AXJeFjYUJdFEcH6TLLvlrNr3qJRe5Vf2uSMnPqGPSkvL2gsKj/jteDdeyPIdwoUNr3K8GrqlDt248JfhOFhx3Y8MRqlX1PE3GUgRd1W8m4hr5daU7JnLm1jZQ4Gjlor1IafrubkZfouWX5VDqEqXMJqjdTuThuZgZ/9v4d24LJoO81Y0eVO43rkVRPOJVaZYLymQdhtMGPqHOvF5tTMi9XzLT50++mxnjaZJPSm0XEBLR66ggqiA+NEBBSTGW1qhQkcV/b6b4p0RsYKnWq98aMhiYbmR2oXPN97QkGYTwoOLdmXyIO5xO0q3Paok553SfW/BOKlfwmy+7uuUujMg54z/jL7L2yUJHkfBM36ndDRi9irHlr5V0P4emZB+lvjqpfsxECNgge9slycr25m64m+28yWU0edyM9Va1USK81ee09CaxBbGy+2WDpwAprT1+vn6D41SblxuEZQN41pK9GRc6i+/WVcdVsg1ppWKf782yaIEuy6AUHcoO+aa/uRj4st1jonVOd596cmTh7Fxe/uroGx5cjhQ5mltkBXWSC6ym5eSnGme0PQ/dTrvhkAOzan/+w5AKvQ8ibPDTTNOyjqYvGJuzFabgjp7421axxO8CTbSrXw1JaZp+typlYNm1FJTd7mLPZj0fEoB2XL9cX7mbB5R/wrY67LLk6vBxbGjTdIq8n+CIFoZQdoI/rrZTlMCaonUzvsYqcXH6mtGDU/chGQdVIbP9au4KlubvE+2sMo0fsUrF+vSnNeXQ0U4ovE++JcijMkhr/VMxZIX3izlfwLUGrT/2m9g1XfAbL67e/MbzCo11cMHjAfPDKRB27W/yYkNo5cPjP2hM2GZ65jRfyByfGeaXDfqFLV002+HMH431kjsNi3Rx6TCnP6uLecsi3JOkTVkplvTVsQYUmzw/m9mfneMvulmiFDNwYcDbEc3Iysqt+fJLEsKBpzFqVJ8toeLDsnHH8BzIfKqAFF77zjLsR9r6Wr0HOIlhdvUbCoaQ9wOrR8aldxpNL35vWyxrisOV9RrPp7E1fQpTvEYsDy2TJuwy2eASLRkLKAZ7X/QM6xxV7xSfhtsLvNWmnTA/qFsUCpO5xdfMkHjTjEiIPBMdIqq/76WaG6rY+vJHZ8f3ql6NnQc7aOb81RhyPvtIxlG/rvErA9mzjembPzM+cOl0pSzmdSmI6T963Pf2aLEySKNvG0aBpbm6H/Pzh9ikNeQqu4WNeR7uGi5ctLwcP+cJ0nztHYSzlvOvdMw0bpC5bCpdfAK1iFKAwiDyhKUdG4Vmi8ADRtpLHuhREAkB4FivR8KtW2xWR+3MJMlO7d5dOxCjqD6YPTD5E7zwlhne4CAUVLTNIXL5Hb4SnMxF1BxIivQKhD8Sllphr03AwuVEKojzMY7IOHH81s8gz/ZQ2XupvuRzj1/VzAL43BX21Mt/6Vc43Ji7hsCLlrIdJSujn8i+bHvoWHWIOK86f3vfe6RjcEsR9X11qFjfJRos1vRvWcPuARQMXP10QWoT856cLcCEEnqdJEpA/Ly8rxVV0NYbr4Clgq36afpXUc/+yFyrWEFwZvGWCmoRTEB1O575dd6+bb1pdN13RkX8YJvlYjJjD+Gssa5e6Y9VOqm4b356C1RXJPVX6283aHjBqRC+cDuJ1B0Fmha/C+pT/YWhKvfCDr34rBj9Std+w4epeEVtMHP6Owo2ljQxTl/RN8ae0WyZphfV9Ml8NKDFCfn/2U3UJu03tZPttaDjbz0KSW5+zrdUd18cfpt6qNe+sUC5+KOFvjcduuvfTkgoXQbq8L2Sc5pJdccmZM5b5jp4tEUE2m9X7IL/WrZX21lXZCWGhUnr0i+ZKfMusRVaOwBTe3zIfr8OD4qGmg+vwtLXIwZMpKJTGvqdqkh7DykO+HSmxjtzt64X1H60x0h7WkZ3GDmtPuo5JrPKNapAOYGRl6ypppk0yT7pqtu8UMbyKM/hGUd4xho/gutbhNfkWy01hkfqsub+vk9tLiKxDmxxQgFatM9wDk3r/VvFDmKSRan+SNvkdR//0aGvFxpqfsnee8XAN7CzMD5v63X/gLL7BshOx65BpIu/ROORd2zbP8nbAwK7rpvXNR9mnxPz627kYluGQUTx/+u+PbmG+qPq695QvcERqsGf9in230fmCdkRQm/voe8FZnHlh0Fzd7KqfX+L36ZcLmuKMjUoznrE95BXfDmFHxofTT4vlP4YkjKyvp0tWOdzeNGbfgoxU0Vyeff/iN9OwDPyhi2iBKjVFS90O37OvcjQDhu1Y+bPpF7SjXpPCk58lb32nFvi2dmLkUzmZPsSyvUceauz2O0IU6ez6qaEtrk2g+seXV2n76AwCty/kxvNsH3nhjCHj+t0IRlaOQe+Hkl1XE5TjC+Vqom+1fNMNEej/Kjllo+q3S2MH794byXaavP7VtEdkLTJ7AcV1mAMjurMO89F1ZktzvkxaWAZZakRdzn1/p4OyoE3kLbObCU3R6LBzcbe1ojAHS5xQxV3nCcpRDAQvR+LopjyH423ub9ZlfY46BuXx0w0lw3LEEwOqVScfyNPVt/wP5TF8jZMks1HN33YNWauqH1OTdE3miLzxUqPp4tQ5LbpdFXkzQYOyM01C4qCkNWVHKSzEddCjf1fZ50PzDXhMTur9SLqKhQRGKn/LZoq9Ud8ZmUom8YhCgD03f1HeGZ8vqFnHZmSh4mX9zGgJdcIbAPkE8iFu4vDKDyeP37T3mtYqHkLfWHhVHRBLUHqmGGN4KadmvnbfCc5JlRhzfx1soFlWZze6QCrFexo+ZrMvVHCJeuhNJtLCpPJyzCEmu2GkAQFRV4QlV5qyPVgd44rioL5ieMCSE6XmYufx8IC9cPCnYjVtNsdjCSPpMsF608RwkrsO3BZL2OdtQ9y6ZpbHM0sTxUTtOeaLzALA+2XjTWtZr7qk6Mki/SeZPKS7A2MY3+rSpxIKdutsVS9qim30Uy6nb2g/Wi6xXPV5V5DR0BJb9nYBklYRyFlKxtV1OPXU557OowA/OturCk9vHFlJJNfIxtM0v4yzvTW4D90ezV5saXvirfPzeL+b58+2gOvZFDyjPWyB59NpoPiDsEC6HqtAwe1TI/4HXpg8Hs+pJ/BfGA2905rbqnsd2kwGYvBfjB7pJxVCrmcttOASC79XscDzZ19dLw+HF5pt/pFFE7Bmdclh7/os1ycAT+d5zrRuMeOl6rWB7eb+83NSJSr0OMAtbAi+yaGEe3FG61zcurJQp8CR9sw66/IIpYIxYplDcOdPmVDe6ROhHY3OcVEO2+DgsOf5v9oVbu7sPeHdvyJy8+CDIO9+SpO7AulBXTv/8NC9ONzab728jGMNM8kV2vm69oTgh1dk+fcxtfafU8w3uJ0HukdRouzpzQ56D8zKUybSv4rzFhkF4idwpsoAf7J+zc5IkVjjNxcZeaqyxBYIcYpdYuPmBoDKqi3bAVmTs9pVI77B2+u2A70pqkM/ZO7VbgazhxuL3XAdOengmg55TcbbxDjHzCvC/Dy8IS9+So7dOY+md7uXJsj4p6Y8QfClAYmEsNQS4R1Z3WfMIlobbs+GJ+Bfasul33kzK3YRLGf9ajy+Xx1+2R5RRHjxjx8AEP57P2XAoQI4qr+lMHjjitmMCfkMya6T3PgLoiJ+wUe3tcAA3Rr9xp37SEE/NfWXwv4Pf23v9BVWQBiP8v8BhtazaQ==',
    'bsm_bomb_infuse': 'eNqFV3dYU0vTP/Qq0puIVEkoSmgSK72EnhBKMCAlAheCCAQFREFCkSZGQEpAepEaICAoqPQmVZo0RaWIigICgsh3gPfe777P98d3ns1mzm92ZnZmZ3b3mLm6ogBa4D/PtkSO3/7/2W0WVxpRGv9rPk7uvvsAjU7p4YgQdZqD/6c0ZvuSwL8l9zkLzDMOHDp7/3pC6Q7VqIBcG3dvt1NmPq5inu5OVgeomKGYkqKSouIZRRUxCBLnQnB293IV0/Xyd/e55oXHeflBD8wzHOqQ0NK2ogE0AEDKV1BWL9+Xn8gprGUu9EFEq8/ji5CWMdddESVjux5p3wTxvCytKDtI6EACGtgXiNS8yUuM1mQWJ0pfsCGFyVwAqSg4iLnvY5xaf3e6cDeQq8l8nPhBUZ097JP6lgiI2XCC2KIY8ajW07SwUjg4TkrVwDyMEb4oQmyWh0TfbVV8yk+kV4XE3v2o2PkmjE0rKi3MUHVLmOiqeZP/0IaUpkFCGKNmpyBRTxOcASP8KS+xR7NImCgLZz5BFFNx4QMSACArBxKdA2HlFK5iBToBgFPDgrfjukjXA5Euiggb8xFbBjAYADM4ziA6zyD+owFJypYkfdDm7z2R76k6aEoH4gYAYG7Brnudl+lAzgUAmLPUo/NtovPdohei4pmJEaW0QAgA0INmVLRR5/UTdfot0WO1+Ml/NbtknNCBOBhDziH3q8WMUYp0QowH6wBOI4QrWrE15O8ghwgiOHJYyuCz5A9ZthxpCAr8ONmAGkBKj66HL5B9+7rmybA+kMoh27KngeMWyK1ZtqyHlAwlYCBNdp+63rd0hczVDlInywIS0uKoIMVQ5h6fZkQBKYP6AGS6EfVA39/d57YlETLPPlXUWJ+cPtAGUmbtSzNkzr7/GncQZNBfDc6IOMcpKPPQgpuYHpeTsNKS5uaiIotwGFnr8+CiW17iWWbppOtIhMxhwGkBDWbxcF6kwd+dU5R4hKBPN7Qw6y5CtrgoJ1apR76696A7+6W0muMcO6yVU1uurBWJwquO2nh8gy+khdVYYTzKqEgEND8RyXoQPzFwLlqMQi4JFodKoYVkH1bZosNwiu0vDQCYrYoMch3/3/ZDpJ9L2oIbbArDSqrDKF00ATeWTLCtC7YbD8duBk+DbYvgaJOMs/2vdug6WOhiYJ4fOgJtF/TthS9KJXL+7Sa4oIA3r/5BvhlWSRkNSb0ekjdbUzHjuWDBqzusgh7kw1qcwVuo4YZVsSg1LNoKb52Mt6slTD7CTW4Gz/6rYZkOXOQG9xKSJJQkASV9UI+XMtRw65QFNBj3kyV6DhL/QZ0kZUiSdie5BiQXpaYtpWbKPjkYAnDuD9l/ogtuRhffjC66Gb8YRXJLTS4qTpPrLvjSUL78/zW2gwSXAgA/KX0fKX2klC4SJA6iG8K+H12RFpiUro98z5DKoY+DPBfAgFr7hf57AQCAvauSt2dQxIRbegSpgEYpjCB1R1Do/+8xGVYx4QEDy7JfsAMY396yR/Gai6WPOiF5WWOm8Pm8sV7IXfICJ8w5pQMJ02ZvT9YkJjKAQaMHLMBKgnXCWkV8+gw/S+n2wWWP57fD9Ytz31ggKAWYc4j8WkuPD2TwtRuSjzEqOZ5v6fGEAgoBTOCPLXsggY9GgxcAQtmRrNDwRKc+6EICshs+L+IUDS8kO/fBIRmJ3XCZjIfc0HzwFbpATuwznCc/HDKEgG6/BBPzpRZExUUX4JQB3nmLmDxUMeGVNuHRNePFjvHojiSpvFZRtbBEm/CajFiibflN0MnSJsomJrxoFI8umg+NSjZBU3H9KvgJS/Q0P3qkFme3EWydTJhWNpnYfwW5BPAVW4uffvSPKvSYJXpSDeSqWvhhLdA4W1CzP9Z2DG09GgxyR1AmE3xodDJ6YgSHTiY4+KGnrbATY2jb0eDJ0XCH0eDmoicNXt3l5SVVpTtVp3Yavi4nGg4b709oRMcCbWJNxaMIeDse3TE+9EiyLooAagl2IOAmxnQGCbroJNy+ySQc9gbOug4UwaP9g2f9sNhHBKzNVbvN8GECAZuEm7XG2W7isB2jhNlN4+Fak7ERwjCaMDtK+JSKn9wCxQjo5HAHcNxY+PsAr2mBTAs0YToR6wCKCXg5nHnb5HW+Au88ebGqQpJdv6lSHjup1tBkkkKYXjym/f5MhMpwDR7UN+2HdXhEmHZbbjC3RGOtcRObaOuNYHAS7zeCZwXRY5tgyCNGkjMcN4Pzv7EloWvDwRkspOCxNrc/LP5uUvIj2IGylN6m8vPPrvtFXARrnlEErG5jCF14RCkzMEcPCBLJ2saaUbxh4FYAJSYgWwWJvXCokC9SC1ocjkTGCIYlwE9K+5oiINn55gijbOKoFpQSjsR4lo2kYWJUiUMYSD7VHBFTnC9s56GqF6vZSX5IgsvkJx4weuGyGWHgFgpudBh5aJsNXEY6LB7BJJ5PQhhL5wtqy1KSEp1AxjjGs74txReS30ZCeErn29gZw2sFfeP3jcscGM+nIpEeSb5IUBWOAyELqkIgYCADVMWhhQBVoRDgrJzkoCM2iL8ooCoj2Kg5MgZkGCFgoCovyqdRTTeFPG5niHQ7v3N5GVVYG3pofITfuaxx37h0OwkRt288rh7cDk0pn9IwpfVt4x74+p9pvgPFVAzKuH5/VvUMtr7fGsMGQAfbzBGxZVSMXSw88j/Go6mgKg/KBsgAVRkhVGsFPeJVN9IwJSDD4y/KfJrvCmx+HOWhWifoAdrAgKrmR53B+xIdB7g9nEwMBeuedr/u6cURMMZszSjYQp4KM2yenBgNWxDLQ8LmRYhIpQWxRBJyn0Ky5ueRkB7ZiUjkX2Vg3dPu1/0xFWl+JrBspYEEVuCKt0jP6nkLFfSEv3zXms6gClhZxw8QsPrwPYcIgTB9MAZNwGI3dSxUQQRM8AuHiO1G8LDlAVIb7qCCtgaRZNysDfYAIdgJWo3sI3i7MxF2Y4TpzXBH+Nk6r+WGlZ3mH+c6AOA7PROQRXvMSl8dKswmfzAr8OIGrq2mgXgYJ3iK5nMiEeDeKOgNXksUs9l5hau4gSgwV5kfgEdkXOL+Ofng4LDk1vqvC9r/7RiALTN1YOvSeBaUoq6RLS5HEwIqfSmYn+LDfpYFqhoLZ8xOTAQj5RgLY87Pe4MxSvLlRBgWU8edSslh5khEWZuwM5hTo5hSymjaOTBv+T1K4eMiCHeFdhvfvsbNBKQHbBTju9L4aNSpVHVhKoyzuYbXubx+413QCrQW4/H6wpYY0ZwygvH9vn/Ri4FtToV9By+Yl2PhC6LE76+YHAHgRhgdoHM3TrlUKoMvnlFg31tmFkCM0wlcYDJYh6Db4GgR0B+INPIA49Bilnb5G8tPjD0cx5KfSPoHA1Mi6xBDIg4w5n1q6R8Muh+fQ0r6HyqfyImAHFKJnFrQ/1DcWn9jpH8wJPJvDFyq/1CJSEPwqiCiDqaqoKaMEJrfMZdFQDTkIH/BE5u31Qp1L0OzF+ZaLM4MKyrWQkAjYNrdYgVQFKt4uLhvtDhtdpuVURt4rHLSA8xgCBQ1zBXpAHYOzotMmjIa3jXgtVLLJcJARZ4+kikJ4ILxAVInIR9pNcLbdN+2MfgJvbt76ttZTi3Ou5ytcwCrwctXLGfO/4iQmXpHn5GDZDr4OAFX/ygAdDBwcg2K6EW0M+pHdjAZGByc5Z3ASybgpTitjo5K5INsyqvB9z9ouLn/+Yqhp6c/+Kc9oA++cOgrkf/7hbOPaz0aAETl5E/19TS1dzY3P+t42dPV9bq6u+uklKSkhMKpJ+E0ntY7IcfW/9jb0h3LM3S+sJDR0IW4Py3nJrZHtzrU8OKbnSlB//dqcjmfBc0tuxRxU2czcju3vNiDzFu/505lPv5cGCfqVophKLkdPFvYLPOkqbQxY+NINq2f7Yi8vPul6fSHtSFv4o8dm5l10P+r1M6xDHOmEKr+YkG5jOx/891Xv4Ymx5ST9Ntux2sgc9xACB8gFvNgiDax1w+JoJV++zVd+zGwsteR8LGyif06tW9e+c5xmzJvmgxKsLzB78EiyLdKDVnEd+sSa666u5cn9O4rnI+SXXWb1J6ZVpJVOi/FsrYZYpmRGpCT5aM6Y3LPhPGcfEAtU+RZizTea+epabmT96a9M6/emq2pan8at7UUvPVNOBu+wZ79Za4zONI+N8iqveFm5vD2XY3rXwTbUx6c4R3dDk9QWlLwL/4djd9L+HX1S+9Pa8/ovK8vggb3WF+NGV9rLqxmyrSZVtdtxtEBT0WXzgbq3hdEJiO1s1yv4lFm3JBis906vOr27Pjb8ZPuy8/T3rpq1zYeT3UvzfmBYKXV74zaDqQqxYeuvXfsbB207+jwrVSlKdatRV96ujTYzffOX+cO+6vHpNvOf3hDv9JtE6Ojj6758E1ecct5F++TOEays72mrfyCvzegrvqaxeCU8eJVVF+uykVkndtYmEXjfR/e6kiGuLWb8BNNombhapn4789p0l/9lHRd0XKrRlkOyH0Qpp5SnsViZo3k4pp/0d42mNbp43QOZQLSAxSsHEUDu2ItSPTdq6iHv4IjMwfXHoGOXLLbze6oSkULqBKoOpxDiIuynQx7hQX3TqriehrZSeqrMIEqxfeyk9KE+rEKHud5DVblF1y/hDMr07KCmTtuqHu9e3q+b9W/El1mPzSg28YmPspO7F9N2YvEE3sG/BQLHo63WvW/3nMMPh8rRm5pG4xTV55w+dHzMvUjmiffg3HTURk7pxTxZwaa0L/JUICINvjOTiq11T5xTW1GZtr4OROcBjiVu3Ber3xmxqDxbkgWLBWGIGnUs5tt3jSuJg+LoJrqZlDE7a21nZ6a8uHIozsZX1re3pizEtvsDrl5iTpuKj2NabFhrg7Pa0px7PEUdqz5vfXuY9/y6fwbpW3HRmNl8XarkicEE6Yui1jQ1R5Z1ov7c/Rilb1uTpupotaGXvKTnUAX0udMBG/d8/fDG2bW2IAjX672SbiHlr7miSnJMyW8le3ieG/U5mmIixLh/sx/gouAIo3hQp6gb8hkOEwATTLTfs2aMwCgJiHx5QFymo0WcCkoHFDX1xRaUTq6Q+nYsLqj/tNQ9Rjn9rvuQbYXuAv1rz2+KaXxfE2XqqQ+mPiNQNVOht1a4Dkh9i0nPIg4LkQ2W1nqeqgop+HW5PEw0OJPoPRchhKkMebmSrC/37w6JcdIjk+teN7rYs06QzP09lqmVbdHOrn6Fu8dtiUjkdXF11+D/yCcvXD3lE+6+otpPN9toxyNGWZCKVWExQQqN1+RYfOdp5a4dvwlUX2m5n4n1st7d/QEYM803UukEwZevv6oHUmrn6av48V4L9OxQDmHG7KrqDn33S8tszW5RlJmabeAMlh6+ntHp8iJIIZMRjJ0wMUm6GjM6XPxOoNijTRGfjxmxWX3yVDuh6eUvod2BCxbWV6WOUvOkzDgbz95PkHgeI2jsmom80OJmt2r4TPiPx+t4c6byl1LNfb95WFCNs97cUa3M+HJWtCwnaJ+34X4pFxdxeApFtPZqsZqpJtOuc+4bO3P1HLPFH/PWaMCxK3W7Te13MVWU6J/5qfYtbRpgXedoYHOHFDSIjDZEvXmQVJtrIZhb09c7swOj3a1V+bj2TtCs5dnC0vO65cf355ZfnpOt53lzKoPa8/XPat3NHPFOz5Spx10S5Yk/ad9r204qGcmXPB9qid3dtR4JSaKb+JO5Eb99ULeGs023+VGJadniqmfT6Ee45JgPzIvQxZOzrcaGz6wk6nf0XrWDgtoapn2SNdHTOwRAo9IFvLGX5t5BkMVclHv7bbQ2DQedbtHlzHcEH16WlUuf+oO0DQ/VaNBx2oOyLj6HvXJbFs0eKPM5eIa0c6MsLyimnu74/FzT8vtAHtSlT03pbD/usKg3x4q1h9pmmF8xu6Oy84kTQ3BmFL0QTt34qy/1NenmiiRr8UYv5FIeUbXPUzKRxtoTH+pkjhnymbMemr6clAL4/SHvFa+IzObog3IwHUzj4lq/fRFFS7qjsQ4crJEgI0L60O8zJur9/pGhkHU0yaL7Qav6/dHqysaGve+6fUlbbkPC0zGzp7ubFa1b59ih4jTAe+kCFzcg6eyJTVzXWqcTT591CAM40QXHAMvfpwsJNd2qZNupEfOVrgF+VFCoSzmchVvPzcihO5kyKS17JyljmNfTvFXvLL8pTpdGsjDGKFr3Lt3bb1Z90xA0iPWlj3bWucVSedh9FFmJuXuyCNPWtsxCiGvaT+nbv/1oPbGs8Tr3J/1KNxFJ/pXX83VtLL5OMIsuNj2/K2rSqgYr3JTSf+LJ6/txbAE23/MeuJzTfeJ+y0nq+v+Q90Dlh83XlGpZs70twumVPLy6DRoRM7duLDKbHaXRyqO36ggmyRlrtR7Y6lw5PajCvsMSYn2mwaGWylromlYariAwPWdraKuz6dfzVLTLJkKFglXrxNU3ywFtChtlUPuILGGYu79fhzTJ792b+d5ry/gf0QLNze1uUPcZydCnCsypU/xuDu4uuq7bau1haW6raQ5WfFze/pIS/ZwvRG6F1bbXmPftIFzIBd7lIzJRA8VvV09c8r/dLxrwZtE/SGJ6Bv4cq8FgcLY3s97UTSi/lNSQBE7EGIy5pth92G9SoFbalC+k79yPArmR4rV0LWsuoV51Q7mZTKsCi/lfvPhMEqy9s7XYMdijJN//Ni1qTSMWdVKB3UJ4ZqhY5fXMsFP5myXaFLsP2M/M0L0NmMcu4VtOH2+bnFClKbH3GO9wrf+Ksc6DC05rQmTTGUkPOdrsdt8jekTztw15gtaKoSwwhq2uzFlWRKzP8vEHWfrIpfl1hQeDlj5euXqzps/+wLVhvAfiQyCbUJNlVchxp2UI5ulvKL5V4HbhCm/lwBbEUOfyLTfhbzBT6JBBl/U2Ct4hSSFGbqd8gvXnl+GvbUzfrv49Tdh7bXtz4nnbFULc1dIvU7ooV/rq6Ru/7r4Gm7H4ntaESvUby1HnNzGGS5dPjlMkqlK2BmOmqQrtF3+3Dn2uUQNXXgeko1fWWkr9YjoH598//vHUMV1IsetKAE+ppFl09RWtjcu35N3B9b1TXop9p2bdSpH/8xA0gPtVMkcxJOEeSBturIgqC/+wcc6z6YidTXBhz7d1YorjUkW8oz6tE24qZvsEI9Xc1pc5Klvhsc1bzT6PAIEL2AjLJVopYk6ybhdgfPDjNexzj4bf2Uz+MwUq5KfWZDuNamsXa79HBq84ccXLht4JwIbp7h4ouWpjQs1PvGKdNO015PHzOIfZhmFRP0eD2g2j1WJOSjw85cYKsc+Nj+dcHpe+3gX49vUctfH9++/OretPJ5mUgeVdBZYX4YuqPLF2O2YvXgaaI0+FpTXVKWS4zRbsfEs1Tl955LBZIGEj1kXZZSuY34raPfs1ercF6by+Vtp/E3oKZ2X4H3dW81rW+k+1zOfSh3aFNEClpZ1KfNXo2t3YBeRtg6kfvX+IOLEgpPRV7HbDMsXc4QmLm2kcdypvlfQV++eNFP+5l3AtYa60hOtWwa7PpOL8y8qCpxyL38UhFpl8F63hs4rxIc9yYJsk+zWPzo0mObMs7yMTEsTEIlm6jVfDKPKmTNqm8i5LrJdQDXv1bi2beXgK5uTjvI3FoxFJXxo9r67IVLTq+JJ/RDqsyrSdfp+3Nymt+RS94M3Nn3LJFu5uYxM6As65y+Xj8+oTFnuX8Y5slH9qhn6pErm7ko8/B4ia11Q+/jZFiHkxzMG+D5W6daNyRorNm6Z4niEZCg6fPqNmwBZVGRrNMFlN2DJqu2mdcn890RUa2BF5Ej2vXRU8c37xoQdIusvnxtEtyO7m0FdPQsp0HMtPuqvTzMFQgMKB2cvyqXHe3mrSZTc7sSJOuI5JhcfkG/F0U+UvlathGPe3JQsMk+kXLN6kvr9cjw/7YlecvNP3kd2Z7VoM1WnzLXiKSEMkuOCkkGukaI56Sr2eRbRWUTBrz4PFYKLB4aYCrVXZF6IshYMPHear+tPjVt/YvaUtiKpPkW2lH9+uGOuRj/oQ1x1ZlG//LZWMPoDPb3/+6U+K+rtLxkZx/lWrrjz5obOaVzuSV/xyTT6cRlxBI9YED8aP6gg8xZT8IhzlKs9PeiW169AtVeLLevyT1/DI5fg7D1a8TOxhiV5t3wzM5OUJWp/Nr6t9v64bPIcu9f1U1oi6FSA0Hpuxmk1B8/0dr1WTxN6gQ1pEVkNoIafh+3lUu6f35b1vk1H13bOp0gmaKzoqXTrslhuUUXjR2cC39dP9Pz5Gbsw/qzi/TKF0/PaRZWqeUzvauo6tUv5r5M0xQN3j2zPEZKuz3LbfMGpvVD4EWi7/UXw/pzVsT0h9/4fSILvazzyjm/Vifqd/neONrGLGp5qEe69L2K3NtgXbmO+He/K/9GEwmbz0116j/zz58nIe4O3FjdieeBOIqGt2TM9rC3wnqYL3MXebfXINzVdWbTPqnaKlDwipB9Ff627AsQixik0X/CbHbQSBiuKryw90zueLW1MljWUlFukbj3eio83LXKUvKUHHNWVG69202BGKs1culB8p3Tus7mHZmY0/8LdR2fs5uE73H4G49khBcE/aTg1G5IxDXV4H5cG3EyG9Br2TUzGAKkuzJD9lvGQIU38uDYLpyaiyRvzizNe7o9LRvVn09Hnjv2euNeuQbREnfGJ0IhdHXA61hdSy9DNO5bHZOC/NlrvfnLZMrhibwUQtYqOAJPKXFxhR4bqfr+YXum6nRl0zk3DSIGPPXJFj2P8Jvq9xwjiIflqmiJ97EUqpPfGbQe+CwOSNxhlDDzMHKzM5Gw5Jjos0KqM3PZD9vfNRi1EHyaNWj/iBbaTPDc/iUoBA2lnpCo1uxSv5mnBBPU7l4STbnnqKwEvv6RnoRw2eX/NVcY6bfYlxcwcC567famsLJfmg1J2uXx58tGdq3QMM9thHTvCRafHE9tVbugZ7Vyl3NOj7HBLRWPEDY9EnD0xj9tSw/vaMrRm5xV/qq61m8vEXD53cTJloneLYLZ9TGXsc/ourPViagZ+uH/ILHZwlAhva/d+nKNUL0qj+Vtno+pKNt3F5Of2m9c6AIapd/ZuUtrSjMC4S/lQjP2qZ5Y74lay9vbZ3gyh0PDdUl22EseUhF3HiQTZliPfMxOeB5gNWDJxy268YBOlVE87sdBX94m9PL0cVi+gpBBxdf7p3b1yJu6TZOJo+LFTSK3xDm4bflMmAzes5/EXnqvMNQpr6orpR3ur6AurWTj+B3C+SjU=',
    'bsm_charged_blast': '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',
    'bsm_cone_blast': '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',
    'bsm_frost_wave': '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',
    'bsm_ice_absorb': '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',
    'bsm_ice_orb_fire': 'eNqFeHk81N/3/8u+JNmXUGQm+zL2sZsIg2QYa5N9yxZjSIhsyZadGCJ7ITspQvYt+74VIWuyp/J70ef9WR6/P76vx53X67ye555z7jn3nHvva3Tt7fUBQuBfl3oT3vPsiVigTiW4QuDl5mHliD0DCFSL//YIlCE4f9YR6J5JAv8tecY5TRploVY9/a/rMdFfNRIg19jxvoOwroc9p7OjleE5yqnJKSYqJioqLSrByYuytcFZO7rac6q5ejl6uLm62Lp68p2bJ/mr4xrihiEBoAwAECwL/808LFMIzWXEbdZFdkS/0wYrQps2iF1M26wHio3lys1ChJvxPh6IRQNnAk9UHjCERKiQc4VAFYzjg3kUQCocDmKOZxgN4p+bGtwB5KqQc4QsispQBX+VOWIHMWMaEFvlDLmEqEsLLoaD/SCSGreDSeGr7CEtgrwRQa2idUwhxJK8UUFLop0jwRcQ4WnBmpJHl0PsVR4w/bUBUdGIDSZV6WQJuakCjoAUXscQ0qNSeDmEH05+NYRTwoYRiAWArJe8ES95KWkuV1ACnQBAo6zH0OHO3hXH3lXOfoH8ogkJGAyAHOynEZGrEbOkEQ8xiYeet+WnrwR7Ks6b2Lm4BgDc1qNSc2cgO5ezAQDyLJmIPOOIPIeIlfAY8pCwYkIgEACIQTMSN/Tl1RNVPxmgx2tcpv+rmSXbsp6LgzGkGXK0KyINFyViJT2fB3AYgbQRoq2B/wQ5kAVJ/ZKiBD6PX8wyoU5DlsM58BrVPvHpEW/hK3hsf9cyHtYPUi/xJlRpYL8VfGuWCeVfiqfcZyCN/4xy7/9mgadtB6nrJT6xadHVIEVS4hiTplUOUhpvfVDpWtXn+v65rbV9Y8fTn1GFDW+T0wfaQEq3/dscnqb/f/qdBxn0V5kmLNpyho98aMWB8yat1WWxbyqHq6IUl4PxiLXBVYfcRFlyaJI7CsnzN+CEgDI5VygDSuOfm1U4VxiLRzdfQVYQkr+o8GWUWI9gZe/5TXajuJJajgrWSnNDoKQVpe8iOWbstAVfSQuuMjR1KqlGIfnyElGU5/HjBMeCIGW1idX7q5SvAO9ByV/4N5ycZ1MDALo/2AdpOf7Tdtg/0UL16MAmNCwmOayvhsbZjifjTGr9zSZCMYf+s2A7wlkaJ9ua/E/76zpY6Jxgnv91hK+dBdsLX4Uk0vzjJjihwH0G9fN806yAaA1B+oYEdXcldOkV9BjUhiXQg4wYPWkXPSnbYUmMvhQGbehilOxiVoObTrGdPvSf/6+GITt3kQ4AZOO5+eKv8cUvysRANJUdOvkBZdKzZIn4whuzKBMP0YyHOsbb+yQXPk/79jyT/9V5F4DmrMvZFZH/IKLoQUThg5jV8HiH58mFRWkC3fkb9aXr/1e7cJ7gEADwhKh7QNRREDUUSJxHN5DqLLrsH2EQNQ/BniGJvz4O0iuAATXyfPzfEwAAVF1lDD2D7Dp00FGUEFpfaBSlNqqP/r8unWEJHXowsBRnBTtgiu0tSYlRWS1O6eTNzRq/BV/OHe/lDcKv0MCsUztQsBtU7ckqIYkkYNCIAT2wkmCdsFZ2j37NNYhaP5yfI68drl6UM6KHLM83lUPm1Rg4LeLB127ePFOt1xx5Bk6vykEhgAz8XcgeiGUkUGYAgMdUKEq+0ESrfr6VWFQ3fJndKgJegLfuh/NmJHbDeTIS6PjywFe+FXxiv+YyPmFIkxd0uwlMzCYEr4SNGkDDAyzcZ9dJkNBhgOrQq+kyYMbp1UaTJPokJPUM0DoMOqMGaBMmHXQyVEdcR4cBrU+vhmZE6yfroKttP0m4TBqgZ5nQozW2Zgf+Rsm4WXGdybNXkIsDXzE1LrMp/1aFHjdAT0uBXEk9T4we2tYE1OyFMRlHG435g9xRfZ1JRjQ6GT05aotOxpl7omcNMZPjaJMx/+mxUPMx/5bCV/Wu3aWlryuKTyqET+o31xM1h7XPBjSqqofWMap20ce5mNGrjTOiR5PV9HGgFn9znO3kuOogTg2dZHtmMskW421rVAuKuKC9/Oc9MZgUHMbYzuwwdBiHwyTZzhvZmhzaYjrGcPOH2sM1OuOjuGE0bn4M9/W5y/QRKIZDJ4eag/3GQz/7uM4yZ+qhcbOJGHNQjNnVXHqq0VX+jYv1tGLFG24q9cYyQcy0VH2jTipudpXtxmfpMInhKhdQ36wnxjwFN+uwXn/bAI0xsp08RBsd+IOD+HzgP8+CHj8EQx42mpxheeift3UhCV0TCo5gJdUFY/xocfVXo5gnzgyULe9tLJV/5+4ZpgjWPCk7WN3avEShYcXkwBdigCUEf0NbJZwhGFwK+EJiUa0sIb1wPlYsCsFXFIpCRbIEx8KvQ7G3kLzZebeRWtkhYwi+8lCUqXPJaJpppGTIkClvXvVtZGRR3mUzJ8mbUSqd+IR4OE9e4jmjF86fEQwuoeBCZyrI12YM54EGxyDJuPLikdrQPJYb/OVJiVYgY8LU+W1bKpY3ry0e6QzNMzbThtewYGPOjPOcG8+rRqGckrAoUJUtNZIfVIVEwkAGqIoagQRV6SPBUVkJ8I0aI++Vg6q0YGO3UZEgQwsJA1W5ln8dU3EQyqWz5oW2M1mXllRfvsH31/gok3VJw5lxaHs8MvrMePRbcDm8Vf41zbT4bduEk8vb/TTsQFG1qb7227NRvSUxwW41BA+ADrbdRkaVVJuaRcGf/Mt4RDWoyqn8AGSAqrSQkjUsTjGSB2mmr0GG073y5TTsNmx5Qt9JspbFCbRhCqpaHrMGz0tE1ODycD3xMVj3hGd1T8yFhJFmq4TDVnIlyGHL+MQI2ApnLgq2zB6CElvhTIxHnVEoyrzceJRTdiIKda8ErHvCs7pnk4AykYFlCwViKQGL++w9P+T1JNCTXoJdu6qDEmBlcZwjYPW59PxFcLjZ8z5oHAZzqKonCSJggiv8RUwO/IcNzpGaUHMJtBGIJNvOG2POEZwZi+HoGeJiJh1mNo6bPQy1hMvWuq7Xb5+07Mh1AMB3YjIgi5DNUF2G7/IFwfNRgQc3cG5VNLiCacBdNI8GhQTXRpb74LFENJuK4XIFHRAO5ip5HLhFRiee7ZNx55slHeJ/Dmj//40EONKVAY6UJrL4ymWUs7kECAJBpU0seakeVLIUfJJRcNLsxEQwUpZRMPK83BFTrSQsDVKzqHrCqhgffBuFLGm7bA3m1JhpcflYmhyYt0xOxfAJdqSjULsxtr/hMBblBBszxW43pIxZFUuuzATTtFQxWJe+PVjw3earMXXqUzjiDLldPmqK/X520IuEHc4EfwcPmHei4CtXQr43k1kCgHcwEaAaFC1eDMlgjCFlPvOWnALgpLECJxgP1iHoNtibHfSHF4o6x6gR5FCbf7C8xKi//SjyEuP/jYEpkfUXQyHPMfIz6tu/Mb6z+PyloP+m8kJokLx/qUQaBN+/KDrEP1j8vzEU6h8MnKp/UYkoTfCowC4DpiqLCg8rmskyh4L5SuB5/oI7NkOrof7TDJVemH0RFzmssAiB5AuD3ejmzOfTp+QK5cJGcBFmtxlqtYHbKg0xQA6GQFT5tigRQEVNo0imwqN8vwo8ViJswjQkBImfkCUBtDBGAHKdd4lQObRNbaqNxJN1IUh4S5YGQRNE0/oFoNRoaqaQlt8J45lZIM54iSI7/zgBZ/8SAHSQ0NAOst8MaydVf9JBpqFxvpd3Ak1kQBMXoaqqxJO47PLmwc87BHR0//6KISYmPn8SntN/v3ACFf/zhXOGG4rf3FMSg/W3j0J5RUUEB8avc3NDuCEQYQlxUdEeqIiwRDcEAuWGCIuKQrmuC4iKigiJig1wX7smIi7E388J5YZek7pjyUYaCmsaxCLClMk0OABzavpcX0dehU8+S4oYa5289v2cTZ5fUwYbCcLes5rcPblEIdb8IsV7BFOuCCBXINCpYNKuc0duEtpy/RVbwbLa60FKsvye09Kx6KHFYFK+UdtyyqkpqMAlu9VSJgN5rgABoIkqlxiZfIVDi473+e54BxA7BeEwkGPWJ3JsPnbXP65Lj2Hx/03rdv2ZuZ32T19Wp5M5y8SN/AP8R8zuTlsiP4VDONtNl61v1fisstrxlY0T3+lHU8KV/ivaz4uK4PGZL5dxZZZucNbBoHgJqeP3rHeGrD+USnS/iTOvayNZ+si+7DM4XY7q/hiPU1td3vsxtWIr0iQ/1qY4RfecmFeyZ1u7tX17x+L3az9MitzbxqrC3eWPMGlyyuQfQtMhYwIXyzJ72pgJ28sFbEMRk5IcRQDQkCpRA5GwWE0EAiMuvUhUPcwqaaveDXtZ+33lm92j6NqKn++jfVLg2pNyBuOWWBL9H36hQplP133nsSPkimwkzwrqPtZW8+uL8zjt65UmszHd5vN45pfMjz2+b7/edYU3pzLW47HCa+kcpovLK8f31gXbhMPnyeKtM3aqq4/u9oIfF+9MaLYetBbUwuX6nrzbkvZLqXLhgmSM8fzCEJCFzv0oj+ktZr2uk+b5LFPOBcsXRaYEXwWkTNH2ISzCWkG5advcjEBWorZ+nkpX4JBnoldc11Lwh4zKsa+6ij53pTe/vdZcgRJ1fMj8VTB4dMK3feohsXlfV6P03YPBLxSfLiRNkQVWME4vaFabtbTcWDxa+nm4qfyKWihs5tMLQu+U56YZb1f4oNp0nHjMzB+euHthvbB3/B1zYuBRF2Y+uheE2Hfv+9i1ZoPKIfZfVpvprblTAUgP+Mod+n6JuiIuNiE+Ml923cpk2UwOE1dWim0Uy5bxs16ylt91lpVft3oUpWtg1GEtEVe2pZkMSOhMkl1fIeAkfEDK+bH9YsT7tapLnzQqf0+rBgi8K5x2uK55sVFAAg0kuDexBFLxkg+RFH4qUZUv74MJGzlLHbOvTgRmbvk7SbqG6ksBgnqT16ijCJwhUc4asQ9Jc19GC7fBzMVxblQ3xOlbOeJkxbGP+qsmIjNNmWSJ/LeJJPRM5NmsAyFiKNYmeouL02b3eDd39OUq9PCrHd46Qi/dqtC+wovKBXIPgDzWeEBeF02AJz2x1ykLDlHxoF967x93peCVQUZO6jqsVyl4C7IPNzIoHq7Zd9j6Xs/XdzX+8jdS4CzdclJ6HQqFHu/IqSoDPNNKQvvlDz7Y6/YEyMsV1W58LJm8SFIQgI1cPDk6MtO/k8CAZ5+eazbJ3npS7wo1fHzSEGRmdPK9XrLDo7iSdVSigCSb1UEst8JOc4giLbwmSuyj1+yQ7C31C9d9GhPopV1XF7We2ECYbTh+wJn9Xh8Uy8Y9f9PgfCO87rh0on9wVNHM11m82G658uBSFdXDzZ8L89KyLa6G/Sm8W3RKa++wKb/NbzVa/WbMrSXcMZBUM4VL7Ar2DlIf1LGPEUvmD3j+LKpPcyMBeHNw3PR7Eqw3uPkfx9deLStvhTimn2pJfLj9RvMq7tfzG3I12vqlRxbPCvwNu480n7fmpjZBog5Ze6VOvcgGFSMRQX1SHhREbCRLvP5/EpNWtzs3sB8LyFOdNIPi46s3cUYPhAVk6PYmh4ceYGl/a1RbeyfWLoc+8Lxte2nui8CTsc+cz9LqnVF9HorzVIIfg7+PxPfJb34IT/xSMGI/1rLGnSZq+83AlX+58YZ7+No89XzjNZP5+oLQpLteCagaDSlcSJ1zXxIdCZV6oc6XoEvKNE38yibT/uqjqjTevi041YAEhrt/XFLe9L0wLKggJNacUCHMDwt4+VgZOAmQp3c+uh4zXvDztbcAaZ776JU06QFKiI5xfTap//hwOAMNeRamPGc6822ApMfVyPCUpH2+9I5ZRoBB04hqmf5tOm8gbVPt3gPFuCDY9R9O5s/o92us7zkp8JzQMQMM6oBK80H6Q3LyoMTMjKrQhyl6EV3TiXalk1uPyBs8LzbmEzJoTbTsMFwCwDkgEFdIY958FT7SQY3m+BDg9K1F0PCY1TOL6JfGRPtCyJ7ZyiCFDWBgPkJTMj3ZKuf0RtGd571asethtsYMPZVuB2+ml9tXXWkUo4bjSIUbzPWU9bTgXR7ywptoq0slNxCQ2uGvPlumzAnDlQTEbp1zyB2yiR5HIuJIq0u8BFJRgzts2HslTdEilyMNdHYM3AcS10+eXfHlbvQKzYkwHh29QIxVX1dT305It12e8yQ+4gaII+8kWZw6nsSZ3RtmyZAyeOkndI9K//FccMwbpf7mj7csaH/ZSZf5DJANXHwcqCabTahhNXUjmUGJUHmqwj//urO9Fqle27uK2NOc+xK7ATFspQQMlkb3l7b3fb3qmA5XkWXfA54nG5cgft5/19VsEuMkJ0Oh/oLpDnaM66GphfHir1HAI3XWYUN7KCeL6rEStH5uc17x7knzXZiltmunqHm6gKWNFFJP5THjjo3O/HHQ0x7Fh+LNaxj7GPOKuNf+vCULfuHCV0aKHKE2Hg8qu5JyETmSi3LJPky/gn30MHcmiRbg++OF3W9WCGtaR0REvKTW6mxC+7cOv+ZDsxxkPqfniDJHd2HgrxzzfLqXZCMme0qwgX5uvkbiU5RLv7bU0pU2hIzp10+ijPyu4jZfPn8i5IBpdmtDOmNFZxnzhEOqvqU7e5GkXbHFWKa/e8CxoTyBWBiRB24AcsDJZbuqXnVK5rFyhe9MZsMjZQ5jFQblTxDae6ooO6JB+wy7sCQKJkVbz+nkzflpx4OHR68sby0sytdSvs9IcJE6PHbme0gagAWWUMBXUrJBdKOq6tUmFdZcm5KRRuU2pjcdQcfg/uxQSfdjNLnW5+rkb5TAnZSZPVMUnR68sYj/WsVWSEPfZwqgvkACQFU++XCqawXZKmSwHXlOu70w9mvQLOHTn51hrnlpoKJmhuryTvbVYlP6GJIqBe8ARpz/3ecrCV5ivNmTIaJj0ODYyzDeFS7dU32l3RxN5x3P+dY/Mo2cWodz/VoLOmlF+m6WTI4kszyb+zwyR41rSut2Kgr4B9vDvutb87Vz+9TNOk2luWHykjlf50p+bNhUP9wu0Xs93+C252LmzkNTeetanTK+qnvJJd5lnYsuoZJL2JL6VAWPr9hymYvfT57khvVMOAYYJ6iXPtcfHRKcJMoMftyyMoXH9kd8KrG/qy7Vgn/itykV+hXYUB6i45rcxrYS0ja578ExIUchnOLuvwz93327ZO15c+/dISPFEmLCKzuY9vP0GkEIQRkG6+I0hH46Mvmew2DaTEjUs+nL+EXSXkXgkloKyUmpGoSTkGUpOs+2uf5aaHSM+1xhW0MOhm1cnC+SdEPZ+NFnyMfDLqoBcotrQt5OiAzswzHn5Ji0g0mPog/V9w8owKlGZL2wGLdXDaIMfHIRIlhdF2MO/5X8Q6DoZpthsvLIGlxjCWH8MDt44W7EnfR00qKClfeve02aZfc6S1f7q3yRvlw1EBJdv6naVJZMD09G+pFbE+XKKXtbfyouTl84wBOSdqmaedvtsF/rjhc+Zo38cE/NLLsz7weHEmOVyJiMEcHMLVQ7Okhq9PjmolV3UDoxVdZvL1fZhL0+2jsrF67kdnkz5zFd5upmkILNHqNi2OiqVIc6wu7e813TdNQkFvV70mNY8hVy9ZPdsL5WO36wAz50M4YfDKHx3Z3wP3NhJNcCu765eSTiMZS35ryqOP3Rz/HWnkkkM4ghOhUR/ZPNhHQLyoWrfpA/lWSfBo0aHtF39lzyhtOpBSNVeYARRdRlRLS+sEZwYuuedvfy4vel/a+GmV3bW/7UnwtMFSl/JUYNPIb2cboBS0jUPf4A4wOPtYuXDzRy3W3GCei20sYcT6ycfzIgNLXoLvwesnymyL2vKqf90qmOcM9w0lwQOjZ9qMHFtOtusUlkp4y8dVKD9s3V2m3gNexHbjFI/zpQXWAwn+4SKXPi/WWcimwjD8G2c9WoGBBiCaYJgPuj73Kvz+xKpqSbfYoj7cpryNIhfv+OriH3aAZYGplsqSl2u7wrfwPBw1DWJLirIbGpaayxyH9aVfjiacDh20cVCvbr93ANAVZU7LNjYndmahH5oyFs/BskTS1OnW2Y5PkfAV2/rwmVVSeGFT50a/g6LBZ+0EhsziPGsDeQXPHjphFOTKJJD7gRWEYGML1Velw2tXvq3W+6mazhJ0Q0FyA3cG1ukSZrqM+liJegwm6GN7632bsYRZsMq9nW7Wf3Cbhb7pM5eLLZRT2oMVBpLxgRQ2J375GmefTkMW50iVxBdzpltd0z0dHFTP0JppoOA6+TxK1LTrvxGCjeCxODTd7Svr42ytwQLs3bydGNejF3UhttzNTs6i4rFd4gqRDVrIYvg1Ss6TUicAqYesbHJceiHApmLeGCpe8LHaVv2VW/muwQiHx9jcLgg1kWjiBpafjIw6D3vu3e5hvlvRs/vLY4Eu+V2O2GaWmoW4ivZEqrWbixOlJM3KypYmCbpgQTg+nx5xBMUjon4cLhYNr9j3fvj9zJ/2I8K27FUvwzi/QUGAErfZHvZyqejJOsyf5HxxYH2w991odf19Z09fpf6rjyU84oV5MMqqgcTToREBLg/bl0XX6+H/nD+eTd3GK3UbrUJyZgRhXlqpryy+ApZsLi8R42g2c3seTUjeyZuizXyPqHT/gHT9lJ1d2pB1nNh/sHlYn3jIeaUS8H9h37B97c/KLrtHpiR7QAc5wu3OqWdv9h1XziY1BZe2VPPlNLlohuvZ7hVFpgb6Ltpuheo5NketjdmnKYRqz8H5F+hHBShGwj/KbqJvKV01Fj3/vuO0eogFGGJePaHUqyxml/QZQoCT+Q9YJu9mFhD7vpJSWCY2Lvgi4Dh7tPfsdUKiKI49tnaG7OOR2TDVmI0EjP9x2b+5xWzXBgem0jCy1LXJYIA2FZXYkM0LJj25RW+4pq55z5AWlHHyF3J0jhS1j7ooyMamjfHzu05c3wPwT+ZJ8CroWRECRzjr+2V/qAlz+2c6nL7yrGDTSzPtLSpbxgGM+m4024av/Hum/PwdALwRVVYCpt+4z4buiJzKf0O/f8D6m9nD8chlLrIu74VK/65z1cilTGV3yHqC/z0LsBTrACOg7mEbbrBi7vFpNNQ+iZjyxeQy23dbqeGkoGpwgBvYpDKIS031oDgSqgM1PwsM/J0QC+OCBXSr5XcXejhGJE3tgr+wXflUBR4BVZlf8fltZyKp3rVEpRDxRgCtkuGdM3xyAXWhUnhrJ7WkpTGy+HA913h64myWvTSLr4q0UuRiOx6t7yLgStyqi7pMw1/ocdxFnARMGfSro9dc9owUilk+RHTSe8RvU3q8mBXnnU5RaLzwziNMRAsmTneqmh9TVrZ+rpkOkX/tUc17fsiZZuVX+R3zuQGCec8IVTA+xk0mUT+yX1YaXSU1/H81Xwrt71e6XCwG8Jv90U7MUfOVKJKMpbFOf/PBCbu/7nnwci8Old3hfPABOEQrgFJUS6K5uaG981Vb5PDSTotZv89PLdZKufxp07FE1+5heMN6Yv/BkeaKzel+IibOpJsjNhU972ufN67ndLfYitMWmvarUIYJuwz96JvQrUXSoDBO9ZbMzUIz3GI7WtSF4tWBFwXone/Cw7wRzb+l52iI4g33vfiTSbOBBYhuGQIZhXerMJX0hP3AJKmCgXw48WiWdkUS0EWxNwqMdjwoUfP43zk1gttwc7Nq46Z4YT2rcntfqpE83IpvZZxG7MrwOqsWkbajadHL/EbPoK5SonFl+yqwpDTn8DS/JFpLf8X8x3CMeRNq3bXIk+ilx+43tk/7pBwST+oS3+tMux87165ZWHJxy0S71FN5u0P+i+ymOJw55+y3dXfEYyNHo/U7Ny91nzss/PDOlH4r3br/1+c60Aslo5P3M/VAAjyNQ+mYCAuqqvRCFHuQQL0tLtH4kUySSfiQu8YJ93Xn9VZYgZ8TXAMmonE/vdJpuyneHlez6+TBZBPuq2vuP44Wht0S4xoTZHTrCc9OKyD2ngoAGrZrMMoqLytFlweVVtdselOgcQOU7uk15ftF/3elleer/0mH4+4OBnZ3YhQYDLsHLKo9LCbxeX3r+YWpHJkLXyyMBV0Dy7ao4WL7/g/8hnx06z9GWQy0IG1ofClKmTKQHSw+ylz/zZ+GcY42sxpY+d4xPhBfKpBcNzSZ6/Z/v7eusVPGlunP7Sle5veEbaCnAash0uPiQccqa8GTfcL3ifiCWwSOLeHsucLburz8R3QNl7rNw6x7q6aYguXHha6741C6XB6mAB3Ps0QXZaI6Wgb/O3YqeYt+yzcfPyRcxzccmojKbZ/idXKGbz1q7K3duu0GbZ3ETPvd7l+NWJeYk1z7zz1lyQcM+hi23ji8tCmnYFOnbacmreYVDlZdWeXa/yi3BTV/fv/nwpq2W8JozG7jcb5HOZoc3pqq8ERJIElH16beXyJaMUTOYHVye1iSRVG38GbttNcLMny8ll2s4o65TtX6LJ9i5nywzfisarmzmq8Dx3FEPGKz+t7mE10v2olGPSLvCbWSnZeUn+g+mrkiLIERdszdCagt7vqO37NjL8mLfhKccEagmvjy97aigQpRZk7Lbez5T49Nutlxoz6pE7abRMlN2uSJnvT2XY8tKK3e5IGez2BAyEJ8YSHF+xJRHGXZzMd16vLi5Mk3tN0zxO6/qLvLry/Zh06LbLqEzl8k4C94ICzRY3MXdEgZSs78WbSSKpdYxPRn7kEdy1Y+fsZrlM3Drg4KbPu7IYPpKhzmNlRGxzoM3DryK6d6JrYqW1lv4IKdeX4zyxY6R58iZa7KTle14ASeulGqrNHCY/qiKG/IoX8ppXZu9b1IQ4H27NPH37s0RkXLA6pjuE1cTftmR05IGcWY/y8keHhy3lncLKofp4cnLK8lIoMwk99eHocgrWdU1T1H7qS01cJrd6+HaH13IJZOIrJJrya7+/mVxcYSmd1ujMh9jQ6LBCXn4dfZiBhHg28/3fsN0yskxbdgNkjTLg8Cwr9xLbBlWyC6+wQT6MLriiUWjI6LV53SnsjUiP9HbfTI6QtbPQ53HXuyuGI4zXEj/pqa8llCmUc5B+uDe6tpS21lTVV+Mk80yIsQ9WHDkWLRWm99V56Oms97bnB+tbLb/87dwrRi2P5/CxqfU3Tb3iPqo/q/gZOnWkNmywdkHTyV+Wz2NumeZS8jNjOaYsmhjBqFu30pnnR9YxIbhlN6mZ1SCFWsqZso/e21dqR6dWJJtp0xoX7DNte4u+vQcIWP/oKK75KaRBkdpyXyFMLLbJSshS7H7EhRP/qMBh74enLr74QcHgTvpD+6Qv3nm0qzT77jnQwerSkaiwVstvnpj296+Zc+K11eXGaoedRS047lm2+c7oXkwjhV7d/eTwGu+BDi9bfWIRN80seYAY//z7VPrtXihXUJRIPSZNZGp8VHhJW7JU9FlfnMvYE/0hdWclCXq+5Tbr8LLRWEfsI+/Mhmf3tv9M6SyN1nDzmZMec4QBj9C9Ao7TTcB3DpOr72xLJ7fGBIjLOTOsWPRvES5CHwk5/vK0SbjhquJVZq6hMCvifqlXf6jjxca2sfp98tmLhgbIbKPJgrtz+j7N+IeO3V/rru1i/LIffEtYc1khxLl7eGpZ+17w2k+hs58iRGmnREaUa0cJRjDRdDktpjvSM+c+NQqkd7Z8D7BFib0sqSxM8WYYP4R2bvj9HhwgM9ObyK/NbJ16vZFJUiUVV3B4657Mfvrl8mZM6PPSk3ebrqa7AgRzaKqjHw0AwcI7qeUZS7muVPUtr+BbQxN3qaAUzXVF5S92S+r9H3wVEf75J/yam6qacE/qQ0kUs13zZswzdtMOmV7P77sS7YgaR8UlrfplrGlk/FOR++bPyWV0qZ3dJz6xBbz5ga1iLn4xB0+9QqtjlKcZd5IkQ0GRVPJTiSHpEWda1INuB1nvPhudp1YGiaFyMpuW9CePyky/MUoFFbjZhl9iMJvL/cBktCS5EqVZ8i3qdNcZaERXhR9oeBcjLDcz+jtZrDP7KjOIrJU1NBJgKG5NiwdH/fu6KwX6yfX6CjNbO/lYtNcfu5zWNVzrH/9iDOb3g/VnI9BJEaW3UOvxCdvJFjjTWNofXYkD8bh89tGJz+I54j3VcLkmX0TL0MlMBq2ZEXOIaV3ZXvx3xRu9dFoNPSuViu/ImS01U+ZJAIz+49HKj2Si68XAJ2dFCl0Xn1pbcS74XL9+8DFedzDeJ6QAugv0OlF0Oato2VHVAoqG8mNfvWmtgigmP1sQ2K0y0CRTRedYPW0GgHiLlGQit6Xn3rK+U1koTJo2cWHkOMM1xU+6gpwOLWqe/ipW1Yxv2J2DdYX4vizZ+Au2fIoXiw8TfsLyXKG6ZpXay7xiPj/6iTr1dJfORfLe3SgvZBArkU5LQ2dV0BVf2U7mWNdX3KsUKnUcf2Z9xjakSPPssMFLnLUdtxloAMXkX/WCSvWEUjSBPqRZUhFRNLTEwMbiahGLyxeTQfL7x50w3ww597H1dtESCSOEmBzX86/VU5GiSop3NWpu/47PMS0cxx/yWBoWZLLX2ljEHuUxNTOai56MMY00Xx/3jExtFiV1ZSpj2WwyQbXLPa6DRlFThLl+bi6Uk7xlRpIKUP8/6NHnrw==',
    'bsm_ice_punch': 'eNqFendcU8/S9wkECEWkS4nUhBpKKELovYQeCNWggCBIUyEiIhiqSFE6gkFBCYICigrSQaVJkyJNqoKgUhUEpD4HvL977/O+fzznszlnzndmZ3dmZ7YksTx/3gagAv51LUNygw6fUaVrXyD8kCsBl928Aw8BiH7JXwmSCuToWQWxPKwJ/HfNQ849KX0cs/7Bf10R1H/VKIJcB++LXjKWl88L+nq72R2hgiaC8nLycnLKcoqC4jiPc0R3b//zggb+V7wvB/j7efgHSRw1T/NXh7Cunh0E0AYARCC3pCElkCuahVfXimcGrtvjs8ija8YaCZc3c+5EBiYLFeTpxjmLR/Qm44HDCjd1rnJEx+vAhKKRGg6pUWIaIBWHATHvQ4xF95+bAcYL5OrATkbPyKkwRX1V2YKDmAMLiH0TjD6uW5UTVYIB5RBKxlZRtJhv8Oi3KPH4yGa5Kq5oqJJ4YuSsXPvHKEbduJwoE6Ut3ujzOle5/raB0DFOjqLVaeeONtQBe0CLqeKI7tQp4o2WxMAEogUVz3ECyQCQ91A8/qE4AwvvCwagHQBYtK052i7B36fA35fDGWHHHGlAZwAwUM44vsD49qxxKsIxFXlU5m49QXW+OCryR9WNAcDKmsngEgfdUb1zAADLU4mnOMRTvOLn427DomNLqAASAEDBZhT1bNSN0vU/2OKHK/3G/qs4Z3rwHFUHfcjS7+1ZTBsnR81DezQOYDdIrPFyzaR/nEzixjI/pC/FTJFn8hyZc7DlmJNk44qQ1Hvx1Zh5cmDP+zkyugekHpIdmXJAuXlyc54jw19KrDykN0fykLrU8/0smbUVpERLQ5JzkipAiqbU+3aOaTlIGVeH4O6ZVhzp++f2o+U7nMx+SBXVV2fe620BKcvW75Nklp7/JXfkZNBebZbYJNdxCVj/vJegIasbr/x3nc1vcvS8UWTdH33fvArSVWHIjEs4rNhfh1MB2jChGA6c8T83tzihWO7LHRKP8yKxksVFDxPlO1Evu45uqoslL5nVmNDNLHpSpc04Gz+lIQefZcx8TtQrOyef0gocVoKSjmM48p8g2BddWp5zydZ/lUo8Jl9mkCz6607Bw6EBAMtf8D7Wk/8pP+EfWJHWbGCRHpBXGrAxwBM9hjOJjq/DnEdiCJthE2DZIro6ZHo4/q/y13Qw0QXBOP9riEQrd2AX5hsineUfM8EBBS5yGB3Fm8kLhGk/orsfZbmmaMmuYc1hMKCI7+MkWCv7WZ/yGFAi2Jwi4O387DP9nCuJY1keY5thU/9VCHRHJrIBgGqqiESqsETqjMpthIm2V7skoE17GCzxX8Rvz6ikIkxSkd6p50Myi7Jzvmffl3xyJAKwHIocXvGFV+OLr8YXXb39LS7VKzuzqDhHqqNwsaZs4f8qjEcBjgCAIITRZYQRDmGAA4kj75KYDr0Lf4dGGFxGdfYr/rWxj10DdKh9UMR/DwAAML1/ztHZBzdnQw7ipPE20oM4g0Eb/P91mQ8omrODjqU/TNhep8Cu0qzbOt9KstrFC/KGLTBzBcNd4pHkeRa0+902HFqPqTVTJzqdBnQaFLAGMwndjm6GX+4x+YEw6MFInqS0YoyKH320xpYXOqlhKZW2PjNk8LVDnOJk+vQkxdbnSTlYCaADP4z5vcmcEG0OAIhgwjFIxKS79UjMJ+M6MHNwt3jMY7J7D0Y8N70DI5abxiZBAV8l5snpPSZz5LR+E3HQ7CYwMJt0xRXPGQAsYsD0Rbh5mqI5B9Kc3cCSgzDMbjCYoditqGRtizfnMB+0xTtymeMzkeYK5uYceBt2Azwn3ibTHF/h8UHRb9QWP8GFH6z0cN4Is88kTiiYjx6+glwi+Eqo9JvI+rcq/LAtfuwUyFWyDiJY4z0cQc1XCI7DePuhMJA7aGM+yonHZ+JHBz3wmcQzQfgJO8LoMN5xKGxsKObMUNjboic1/h1lZU9flOy8kNmpWVpINxkwO+zQoL413ty+ws+G6OfMbjDMiR/MNLAhglrCzhA9Rof1+4gG+AyPwyYzPAjBHvavwSp++CthU0EEQhaR4ODpvBkzQCQSMjym7D0cNz0IbUPEqU2zgUrz4UHiAJ44NUT8mu03tgVWI+IzY86AcsMxn0P8J07ct8YTJ9IJZ8BqJ/zPKH9q8Fd/5uc+pvnimQiTUcNzFGHsVE2D+V3ixDc+vc/KsYoDr/xAfRNBhDNZxAmvhRorWzzB3mN0E2+/EQZ24vNG2BQ3fngTdHnsYGau62YYZZkxA18ZA/Zg/q4fwSF85ttug3wQ0RmsW97VUKZeeykoVhPMeVo4mN1m4tQxsSUw4AsU4I4m65npxHFEgVOBRHQyrpk7ugsjwROI05UojsHhErijkjGiyEALrHg+xQprmh89pCtRHoNz8i0dzHFKUIrudxKnVFhhE4opvM4+SoaJOu3ktFSMGCX9iNGFkcyNAqdQcKJzQkm0OGDEkFG3sXRClFSsGZLCrSdZnpHuBjJGnHyrW+4GilNaUrG+SIqDsxmmkjvw9mHjYkeNUypwOJ+MQByoyoMZKwmqwmLRIANUxayLBVXZYMFeuUlJDDpgL5SDqkzRQ1a4BJBhikWDqvzLvw7peEkXsLmLI1u53MtKK3j1JP42PsjlXlp/2DiyNRWbdNh4UjU4HVqUf81xKqluGfHxq/6dE9hbXOFkY1Z92KtqGsfA5fqoXtDAFitsYmmFk3Mi5ua/Go+vAFX5lG+ADFCVKVapktvnttJGjtNTkOFzoXwuJ3AFPTdi46P0mtsHbMMJVDU35A7ul6iZwelBND0CzHuqw7yHCmHRtPk6cej5AkUYeo6cHo+eFyzAoefg0Tj5ecH0VNwhhWOgFKTifPLTcbgLpWDeUx3mPZ8ikosOTFskkMwAnL0I7/ylbq2IH72Cer+m36cIZtbJIwTMPr/OvwiROHEkgycSCJv61kogAga4xl/EcSNswPYIqYw5o4i3B5FMjykHwhFCdOa2GzxE/JyVY52HiRObMa4Y1df+CzUrO29/qrUBwCqUDsij4rMzUpHgZUQd9QrcuIFjq2MsFMUCrqIUFhwWnBu5L4LbErl8Jg7eF2xAHBirsBRwiUxKP1wnU44WSzbd/7VB+/9vNMCWpQqwpTWSJ1Guop0vJAUhgUqbuCl3LzOp0ksoJWJo89PTQU+5JqJhlIKPTqYZgSxYk+KKEbcScpQVDlvawusOxtSQU0n5UI4aGLdcPiWYETjWW7rVIbCnfjMZ54Mecgpcqc8acitRmh+PYnn7isO9rHpjOnRFotLJp1tjSzDaqnzQKXD1cKOXgN4cj1oFN5inEzHz/NGrb+hcASA4ihrQj0xSKEHkct6mPXFoLYweEGRxAweYDOYhaDYoDQftEUfijjBmXRjy3D8YJT3xrxw9JT313xgYEnl/MRz2CIMdUt//jUkc+ucvhfw3RYlmwYr/pdJZdCX+RbHp/oOl/hvD4f7BwKH6F5WOMwG3CnAVMFS5dcR48Fyuj+hP8JOO4hdcsTma7Wxu5ep0oc8XC8HQRcW6WIlYtF6HYKGEDYNQjFBgvBBVfoudaQu4rLJAARjoAjltKzlqgImZRZNOR0z74itwW6l7LtZYEQW9SZcBsKI5AYSo+CyVdkyLwacWmiCe6UiZZVUWXZZIluYvAINx0xt6ZfWfsWLj09Dchzi6o8MJOPrHAaCNhoW1D24Y20prdLONztj4aC1vB5rogCYhKn19xZsp+eVv+j7/hLCx/fsUA4VCj55UR/S/Tjjo/5xwDnGejjS10yhUN0JGWk4aKSwiIi2NQktJS6IlUdIoKUlhhIiQtISUmLCgiLCUAhqFEhGVkUOjZWWlZWSlEKJIpKisnCxKEXyVBjFpWREpRQU5EJKVl5GWERUTlRSzPW8WNfosBzb6hpYxB7Mc/PJJ98Hb0d9r1GLW9QvlFel+LcsRIfONDkNyVlS+3r7aIwEtGlwL0KZGpWsPQof98/KrQg4ujTk+kjpwfW2yuNQnttzm3fp8GLj8tMLwWLaaKiNs6+cvrZXLCteWU6bMZ5ffM/F1CSq8M2P3gJ66OlWjMsG8k1DS1uecalHrs7Np6M4zcbrLRxSmXia2KPgTMfrU9o7TjcEncnEtx9FNU+GTMk1ZsmYIRxJmNT2pKtXWPAef6VGvYDnHUy4nprr3Vbxefe3tCXXs2NOvkWyXBmbkE4W58njvi19spqJQsz8NE2bNKeMvwZECWEJPbb5k79p4Netx8Hx+djPqjs+NvPcSgu/YRzrK4j975P8uS0HNKz+AKh3bIDOfm+DI02RoEiF1Q/iX9x7fsuovM3XemyNfvDmx490PV3GJ3gTMPgP9M8eT6aeDAeLbXiv4K/hS9YOqjPq9izsBAec7J1S3688ohV9NbFLYD7ot4HtmGZCnJWnQsBew9X6Ju2xh0fDImW8Oe0Xn4GDlt2ew/36SxP3eTGPzc0XHqM2c8eiHaO1HplVutIrGApAz7yaar7xULKj98NbasSU9n3ArI2DeIlwjeGTfNWjbGzh95kaADbrpoTU97hlg530/tEK6zY6cXp8v4mNANymS8CNmt9/hbVvpY+f2YMhp+xtKj/cAKDVQB3gmsbZeKXQfyw5/f/H9sI8apadMuHTP3J/htGvAuSJ+kiDQS5+3hOdoOamb2O3td6+LBz3g633ppJ0H1NbRbaCPWhsK9ECkak6oZL+1vN7J2pb7vWFkfXxApl0pUJXmtOvx6qVDkWsQ1Zy106wxSuz2GP5flXYfN9K7dgRDytOOq9ur9VszsTg4QLZo2qvd0pYWlB4wNoQr3MscrvTVpmtauXE5S3841Lu57Eo+9Tnn8KgtSL9gBmn8NnE5ifNWh2drGGtr9lj4vXnMzrkFz40BwmxztbuPwYu0In17D4PZTancqEW25OWKRnxo4YZ9ACJfuuHgIHjlGdbTWoi/UtJ/yHJ7Hw+oO4/y2/JTT5NcqWkZn0REdI36syfzXG+zzErf4difSnqMfSJ8IJMTQuz1IBS/bPYCzMa4KsM1m6ahVNOsqLIUqT61jW4+TknnsDeN1Tl9psa/AhQU3TlEjZ4V0+mPjp8IRwMM3GXyJkCeMqz9z52PuWyhCAK/7b0FYclSvlTzTE8zdoWdErEzdPqf/aQ2NLUvAGoRp0qzE95zwF3R874b2na/qiTEpZe1qYU5l8ZK+A1fQOA2OBz0lYA2TwHDdPNspdvDU4jXAWR5Tb+AgVOv+25sbiRtjatxhvTcILisLLE/+X3GjICPjzck/B4La49Nj4OY+d/ZWllqXTCZuTi8taWHuu71KeZmAE+GqhRg5lihS2LpnXrgj0ul/X5P2fKPDU2dtezcAp3A76/7JZnHYlmz9Or1fCTavgkoEnBvXWual0+dKnrJlGp32jMxzefXY5/mGyfKh/M4+346BrqIBKY+xhJ+WxVRKQ6PwsxuTok9Oi9cQduUFWwx9Se1Yr81oqtwMvs+C6LdF7X0jG/Dxifg8cnnqM8v4xNP0BhTA/iz16cnUyZVu2tZVjzCvLeXbAeGk4wWfDf4iLn7jCYvH6lP6BlVRx0A3sAdkmJHfnVmrojnulimS7vUzv2Zq3UtWiZNvDkaHkMu9KgPsWrVVdQwKkCMZLsT9mURoZrwRY2zHOdi6OSTcar1CRQ1xq7jX0UtBwfybpJe9wt0tFVaLRICD5Y/PNr7tHVWwcLNEIKyIdBs0rGAuUFzvcBwW9j5VvrqiSVlBk7dp93b7UMJr7agiG7etO8CgDCJs2mg/isxMuilxoxU7s0Bd0OX6ylsa6+gqEFS6YVdQB6ySFP1LuwynlJoFDLv5R78+fF2pWdyhiB1abbA90/PkNJt9yYhvqPoSGtlD12/tGPTpWS5tAIzSa2+Z8WTr2+MbD31UWuZ2nt7jevJfCeV2ZTE19PPvpynE+Y0Np/REd27YH48c7nAsFvZR49dK3BBy8Du2x9+jG0yPXDu+xjywY0Z0QsFx4DTAwkNY9kSz57ZmZDfXCw6sXqSX8Iha3Y2GE+l/3Un5SsL42Pelkg5QPtTmoOFzN7Pjfpog1oB9Mo2LguJMHN9oFJ7cdu0D5UEaD+2zKhIO2hn2RCNx3TzypuUsFEpElZ+XdnbnipX1AGmLdD9FrTl1L/n5wp5J8LCrz5Qx2SLUKuPTmt8qflxg6kXBpA/3bxpILbvLvt99DQ2NqDCN3aBNQZA4WVvd4mudHrocQKCrVXrevbidjYiWwY9D3YgGnUPvN4hsSxlCiuqw6xCCJvPUh3Pn5LPD1w6HQzVbrMWTAq1/aROsEgr/C7sZNtYzsq7J+vLgJvlntByCbVUSzoOUbSJRC55TwUK0QLXcBHntMT7ozZY5XvfWstQz6yt2lFPMGDnGGEig49UyZ/g9efl2eBGbwWPfdjV02MCxhFA4A0qgFRZYDElZX8M6CL39h+b9vgdGlcmNfQ4Wg2C6otzHx6oo/eFhyMhvqRyBWA1tP/+YtlepQoDqwFdHfH6sbsj39sTbr/OBjja1nO5PosZIaAsTUFYcGYo2x2+tupdFmoy8+spq0QSXgHY1ceyK2uSWOkEAasK0mWvvPGxymsPTl3Rl5zulbv4dbNN7lGtmRfc5KHBm/ABMrU1jAsVdv0huhbDppHqofTlzE3PhkZ9/kWnkMT5uFpVF2/pznwowsMXWV7LFSod+eGjAZU4cB/5+vfyWqg755soWpuH82FqKbEC23ubtKK1B7UfWigA1JHtfmxYYc8yLYoDIDXtMRVUxWkEWK4wAvF8djkF+3bnQ1Q0N6fHXk8+IusLGsgDu9oMXG8mp7oBLgagqVeZvslVN3NNq44BQBJO7FE8e84HFazSiR44NpZwecDk/WEA1IihY4VaZbvs1qXzVHIwaiAPSPzmZ6jOA/FKEZPwOT98vGLO6Uaj66nZ3RMdIgCTZVGQVfWKAGsNs+TZN895PT7mjzf8bO3r60OgWYlX148bfR69r+bXsr+z2Z8tdALqrKyYXTPw2OqbOAPXaZvpG7/va61P/iDAXSz4n5zhvT/0QwAl3ZjOBe3kUgIWx5+O5o5zAwYPmc5SC36UVchYzprQKsElR3h9oYy2/J7nkSxtfTqDHEvvdCNCFm2NrueaLPfoiQ1c4osMbQQ4Cv4gXb6dMnupZJcDL470uq/1qbBH5Fw/fn+f3AjMYtu2Rl61Ag4wTQ3wqAYBipy0m5i8XDmfUlmVqn46byr2OSNZtF7ZdIgB+oaLtLn00k8mslMUPI/tag0w+ytsw7F/ZD4PbU9UMwtrhgGzqvR0j2sEJsebhJoQAEAHfOlHKNyks3nodF/fKV+u0SFb7mKo1GyTzK1hTQBCNZI8XeKvSv1ApXCyvCJkV1n+umRF2EBi57q9BrBYVwwEVJ8JowBZ8gBLE7nsK05g6eF01273e1bn186n2Bqs3wGz6mimx9sAG0cTc1PA4wTys+c5q/Bo6vHtPos5glH2e8ChbqoYNBKne/nuTn5ZPuYFM1b7xVK61tfSLES33MLks0lYA38Vh/jXRsfq5sYJxP6VNGYmx3bPs592VOhHqqN/LEEFS3M0R0d9HH9p5dVXrF5IDN+LuhG5Fn6ZNMo4dS7vZ2dzl+1oV0pfvT9dTr1In5dJ5HoMourjDAyNZe09bWIRnaR/oy7O0C+suagmt2FmEaLoDi9owU8+oRhfxMKM3JN3bzwQamBNeZZI86phpNC8qGw0bxJO/VGZs3+SFupcl3DFDRipYwrX8Dp7/vk0N8l72k+89w6uiO3T5eCViRF8XY2TkpFsW1pYbJy82cPVVwAHHt/5nIcLDcQ5ipJoBN+8i3vlsyGAES3j84jIsA68umLe8F5uWGNYVoEyP8cM1Z8ohiTqrCwPPLLIPe0rFRU0qwhLuEbYxKB0Ih7QfXjW5kJH+p1AS+Syj+JIR8wUZ9JZN/XTiUetZ7uS+V4TzdU4FG72XJcYK+2pvTvwpazFd33TuAJZ+OUJkhoxY98dDykZu5PZ0Yt+IwwhaRVbvi8vocinhHzYq/z9+RH5nFIObnCbvY3MTrU+/dqg6MM7TW13JAMg7hBtmG2R01Ay37EKs3fqJkR/O+kifaa6lqUtqfQPQ2AShGmQhtL7oX9PU0SF2SM5tfeZRveFu2N7UTsHWi4zTGMiEwer0/3ZyWk7494JThzA7nhLe3N7wwrvjJuRkLGoiUVpsu2d+/UxjyKn7piVDh/kchFzd0sblKda+q+ogxmn0SFAnCplJa/T1ipQA62bldfDMLncuj46/Zqctj9bMFShb7SitXY7fSGzvQkcF0Y9gzNddLOOreWduKuzfcCF245IH+YJOlk1/LujpPrguCm51BZx9hYqAvqxg+Yzx9SFBx31dOBy9cR0YZzzxcPHjmWW3TmGDqIPHayL+bt0RwWqPGosnXP1eQt+b8tRvPuk7wo0sCk0VoqPeCvjszN+pWfqXXLMCIbtuhSjzHcWjcT0n7tbTHwJhT6HXeWZb2wNeiW4xmQC3+xaM/aDZoxk/n6IUargZxxmwAhDxs/WTavsfrSiGx1t/aAVCZuxF2sSnt4vfT/1Z3K7TTZ3SlCmksAOWe24ZaH8hNbr1FInbbND8ZnP+nvWnqvMdoCQkTMon32z3PrVdCH7Kt4BChSxZuvUPG+PrZ1wr7fWUeDTtylnoA2pEiDn+9SUnaQzfE7iGl6x5CZLO6Jqi157NTqrZRXqfZy6dXDrw/tH2coIQjFHz802wPFYarIhezKD9i/GQOLjlrqZJffGIehxauEbB0JDjFMJLq/qMnuvBgO7X2TWy/Xl3Eg+Ttp0QN1z4weu0Z29i/oVhMrns57T08O0L2UaNup+zpls3iHG0kBn2BlbmJIaX98dnd2DwrIdcybMAJJCtHxpswtEI71w6hV6SnlFLDdte78ljQ1A2Lcxk7e585hHSqiKoc0lXqnmaZOefxYYmJb6SpZuPZqe+6l+dkPlpcP+J8QdT/vwcE4OZ8bNDhd0EyTdG2DU5tuPThlfGUTJt7V6PnqwdvHHH3nXHGvpkkAqpzPTvm2huyMJlrk27iTe9QIEiVO7smn3a697cRVB/2o4o82f9U3T0hLMlCze4oJWmS1kcSjBjDK9Uvv6LnqN9DEuk037WLmGjdDJPJ1nLOGJ1iHxI7Xr+ztROz/dnqY1UzWbmf7BXfxFJ0cFIKff2JdKoXzfPXr/lK5AYAjdczH21tDOyiMloFnb9BJ5T4vkBdwDYvgyDFqfxI01iUtu07eVYu5NfF8I5u8vBSyAj2+Xf3ZIaZJgJKWzQ/dercwhxais9qD5/B827YoCF86Lc0SEiJ5o1jfKvvB8mK6XFQFMe1BVtRmK+KnqmS++zzlOe77hTumJzbWgkbk4VJNUl3bb6JcfaO1jdsIk5LS9FWOgJXIYKUklWRoW6HxSON+ve0KZ4uNw9K0EFHD9z7cS1OCTtaA3jEtUVgYljWpAycpIf6itucLBwcUBgUDqdI1mMuy1gM+0ZwOaRO7HJ4T5lfjHebM+rnOOm2eW3ruRK3+Cir+radmWIkXbDk1JogVMmy70XlbbMZM76ed4jTLodPvc3QUihm4pJSTm58c/yVNVzOr2o/z8X3pc2vp8qeR1Xgxl+ayOvbgV3FiH/KT1+eX48brfXr5Lf4hnBV1uBRfwKjobLWY8URtTD9B5TCMB9HQ8lf5DNfXY5bOKEd+1SzrnJd/SaLhr6H39ti0OMDkarWYEtwHrQAagLattu5yiMBXMd985YunKI6J1Cf3HObkr9YNZrRStRzI/1z/KnC6+PkpnzADAIRrXuRLHs+BXZV8aOYf9+dpCGXRwgjoLmPe8kOoJOA99kcl0fTz145MoU6K3ncWYlrSL+Z2Z7N4MA24PHV3ACWCRACxLIbjZdGoj2JVPXy31Lh/cGV80X5wq9N5TC5hWYj19jwG2U/rj5ObVgvGX9Gd/EsOLBml0iXfj+JbqG4uEhF3aUC5cjFhRrlPtirfy63fOCRhJ8ajL3FOai16b+ZiSqGa1HyfyIGyy9liT+69C9Ks7z6PZroicqh8gWvZ9+hORO/47qBAruJ5GNz+aeEGrVGHa01ak687e8C8diDjVqyZ/c2RUmHxK5jvepmtTIx3X+m+8u9ZyTz3hgcaC5lnNyqkzZRZ76nab9cYnOfA4XPTLrR7V4yq+ybvk+WduDy/9qqyu/zHavTTs++PS5HOS9C+xq13rC1w2l1yp1p3a1L79Mlrx1SiA0JIFlwJ3E27r/fRWqN69HG/0xKhbOaDN8vZ46MFY0rSBILjdsnkQ/zt5mdrq2DTrqjbtZxLaqfb0xf3vendX34R+GWe/O3ktZPUG3/jt47xATWFXxZ9PDM/UvaJKUmr2t5Z31vbCLB8sZKFjUetunjqy3yNM74vRVfqPsR34NkoHu7+Y9CmrFLk+QKapb/wd9HQwdIXqxanQ8Vcfy53Kh2Juc/d/aokom45XfhjpykXED0ibMDDa+7UKal7KxKBMasIekKcGPd3P1UTOjV94mKSfPdJy8oT+msQQ+cXLDz0XljactX46GLq2KEyUpaT8uTeeXhGQYhms4GPOGyYrHfzKHd93OudchttIQ9YfCH24QlJJNfEmM49CC8kX+7TU8jqE3w5h9od5yNT2Z8WTtdYcj7RayzsOfJGlQdNMoqnEaA+efk+2yLriVQ6txmcfWt/XBOePvX5+7YL8SWBofnPdJZWioQh1ZUJEXV5rfWHiz2g/GxQmOK4NW1tNk9vy75Y9m8L8w9apQkC3UG9SyJCQnNbgAt+XU1Woo8BtxmVirlikO7Xc22TEeB5D1yTdlv3TgmL/1F38zHDY3I1mwjCN2LO+i/NgYPik3kjFIjgvfcHu42sC/dbd2Zcm+RBNz48UbId5VtGXzjjIvRa4IW2I1tsYfkEgFkWBMYmWuJVUoPPbvndqLphPKMfAkN0Te7zSrgvdg40tfFUCdcJtvfhiQOPDFP+T3peFanu5DQ+HqhZNT0hB3A7uSNyd/npTYSWbJsz4ivCPplU+PnbIr1JLDYBEVx9tJkleNkD1ndj+ddmTlB1dWalg/oBcYvKE9o1Myi+mu1EdqinXU2oD0K3jxcSaEymlLk3IeZ4Pns/tXCyooR10/MA+/nruWm0hh0RheEyEyFY7N5Q+MU4QIGHdneJsR/nx8uTOmQ/fVYOige3wH8ohgGf6TWtzD/9HDPQtxE81caS3jIM/suBez+iGfL7ozfI5273b9j0xSG/26lxToxb9h5sUZ3W6Y8jPtKruJJPdkNOrZ9ERvIKQffxubZtaLoSO+T9/ctG02900O6NKzQz/f7EaQBT+948xhz9bmwGambsrJWdqqE79RxBgZmb+H1Lgzps=',
    'bsm_impact_bounce': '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',
    'bsm_implosion_pull': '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',
    'bsm_impact_launch': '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',
    'bsm_mine_deploy': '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',
    'bsm_mine_kick': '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',
    'bsm_normal_charged_blast': 'eNqFvHVYFt3zOLw3jXRKS3d3d6fELd3d3Sml0iDd0t3dKt3d3Q1KKfne+nzqe71//PY67M7OzJmZM3HO2YVFxdJSHYAC/nUsRma7/blGfpuOA5GAPBxdTKxd/yBAkhX/cATxgv5eW0Aqf3oC/9vzDwWVSNMAVfLlf4730P+I4YRQtaydrJhVXCxJ7axN3v3FksqRsrOys7LysHKS0qqZm7mbWjtYkko5eFi7ODrYmzu40f1VD/uPDHJxiXcgQBQAKF3x6KULXXFD0QnE3+LvEImP257iiytiBBOxK+qOULnGkRXkin/UpX0/GQcG/nT4IOaFHRohhkAWSiWklRBCIwSBPvJBcNZ/cOji/z5J8VlBqGIIxKE7rLzIIXu8v4ggOC10CO6QNBRNvCU9pIIPwkfJJfs2BI7vkCj0GyNtRHAvawtuKAwXbVTwLuvgbAiS+Mf0EDmuXwShlmJeuP/ooBSTjQuBExvEC5UWg1gAx9eCHToiVkIQSs+H8CaUlNMMB4gDgNw82og82lfoBHWvgEEAQBdVxR5wJhqKJxqqJUJCQNGGhTgDQIDwyUYUyMbsyiZQaidQ/W37n8oYR+r+Nva/3WUB4K0qspQzNvzffmYAgJDLG1GoFVFoFXHwMQYhNLwCCggCABiIGk4JdUGZRMkJDfBCk/3K/zTdZHP8v90hPkSftrYohfvICo0P9zcOEDOCMCJYe4P+7eQgPHnUPMRKvo3MnVxt1HT5Wj7iTNlG74SMiFa+g0zX8aH9TLZxCJSXqY2cDuE7yOzN1X71D0RT6z2ZTv8Hch4/MsrE6IdA1JXecenRjRAIttI6Jl2hFgLJtnqrZSg0/pX379Nx3xFRJtYfqKSzNTljsg8CqfQfrWeij/8fvr9OhoxXFD082niVDmH6wIpUGsOEgP1I7O6QFZEgJFP8eOrQqiCRH4EqyVlNnuYfh0MBoghkYdhqsv8+mXwkC8dzGaYrzg2Wpy8tyYtiH2GsH/174j+tqEcVQGbrRZdgqOxVU7fnmteyPec7SA9peKdjW9moJk9XmKj26q//SCG2iMPhm8Wp/iOUrjjT5RV9yT/uJP0TGgBQ+Uk0hUH83/aDaAKDShUT0phm2Llm1KXA7uYLye7azf66i2H6d/5rkPbL3Vgr2Vz7/7R/hg4pdFJInv8zELp+PNdRvkPKRPR/DxMSUMAJW+ZvvsnVUSpMU45NM6pccapgCaliS81wgqdw9FV57FW5zWe49NW59cHv7DWT7XWb3FdSzFfu/Df+p+nD/x0iJgDwJ1DQJZDTJezwxlDKiVoN0gOicH+SJWKbNmaHN4FSLoHKOsHSO7kkLf0oLZu+7C8LgP6H5c8RUeQVUeoVUeIVc/gxwSotuaQ0nWG46LSt6uT/1ZD+JjglALhRyrhQyqhRSqlBgL/eDUL+412i72yUUi6MI9Oc/4xxCksI4lBNt/f/GwAAQB6qwR6ZIlLCpJpTYwKrM82pSc2pg/9fh9IMpxIWxLGIfwp2Usd1tDIlRuywImWQtiB3QZlvv2BhlDY48wCdzTR1QI1NArk/WSw0ERbiNBhAFVJJbINsvUQu43LHlFLjfPTEhf18MqX5s6rytUU6AvKFTRq2O5mQ22HaQh2FcuJCDduyWkgnAB7yg/RlMg4HJIoNAO+R1V7RhSWajNMdxKkN8+0TmUTwFWeajvPRZiUO89FkfcakK4Tc0h1kJo7L7Wd+npajhQy7B5KYPeK0nGZSADoNsOlEpPSZUwmbSglLSgVbfwFLai6Jc4yTS1UDrIStNKcB1sZVAidTKXEoKWGD1bGkwDhg9WQlcKP5BKf9kgZ4DRc812Sue+uvmey+xqG09OcWQnWH3Oo32a+l/EcUeEEDvMINoXKpuumrgs21IZI99LUXwJrz/hDqnLrSEg4YnAxemjMHJ7sbuoHX3ukvLYC15/1X5sMM5/2/lZS1OQxXVZXXVTzUMT+0nZ0kys0o/jFoTlIVrKTZaK/ubq+LJbWAA55LllJ3h0jxN3Q3X1qQnHKXAieZ/1GZZK7vaa7ZDOliD/bw33DT109x19ey0L0Lm3F3108y39A0174z1x+Yd9+4U5xpUlqYc58Bu2/Mu++l2a/8gnRzByeHGUL4FsK2vB3WXmergt3XEvUNId1eOxjyLHc5CFbbm64I11VTIMt01TDqr3C3dSmluq8dEkps8YRzzjTYQ+StuekbprivWZ20vdUA62uaL92BNW/9IUZs3fpv4IEX7iAuD59LzjK+8y88R0oCN4VBLDhItdfXCtg5fOxid3PXhfStHe2qEmx3dgsXhtQ8HBGkuhVpocPCKxCAbRgALzRTQlHsI3YIZCqgC41T68ULHeWjw3dVE6crDVNTi8QLieOjpnJVlqf9UvhWXuFL6Lw4XW2Ymo5d5Vy6TiRX6LQObWHjW/nI0kICXVsu6SixwczPCXw0hYl/CaN89FkhkCkUMtHpMNL1afHRUIXEyMOTFSbIK1IV4knQ1yYlmkAIizp2rX2prrSFfQnydlSFWrqKfE14rjF/lNP8VV7YqKZmm+SqBhFljipPDxElL88GIUBEoYrLQ0Spy0OsMmGgm9OSt6mFiFJgm3+rFgkhKMizQUQ51O7Ni1kxFWCa0lL145pWVTYSSND9o3wO17Sy849yqv4E+eg/yqNbIdOhcu1euk5Fa9+irX3rTbrrZGmjjrpi6x+rWmG1Xc87QyYhA+x7Kx9V2aijG8X34V/KIxohomxrbyEEiCgFea4mPNsYrtt0nXIIwdamdj/d9YJtf1HdlqsZzxaiQwcian/eFLJfgkaFTA/Uie8hdQ/1p+5hyOTZ4L6IfWQ7KOBEYNvPTIxgOyAtUGPbJwpVYz8gTUxQ+wOpvSosSFCz/ZKopmZTCal7qD91T8hJhQsPKVsqIO4VYORENPJTUJUTvOTBOHQlOcUJqSzivxhI9dmP/INxd1/7ywN219e/k1TlgmAgCS70D0b71n9G4y+mKcyQE6wJwSSbb2jp/8W46+K9m/uDsdflCdddcF+7CzPm4292OGm7ePj2Q2AAAC5h4IFcKMJ3Mrx0BEiMf62CbNwgsRWTJQtBh6yihehq8pC5Ec8Jsi1h/YKMTVCHCXyE5CpCPGSJjE78s07G/10sMcX/zwbt/3+CBX6p8AK/RBZz6Wp5Rb+QMYCCIEJ78ApTXZD5Eem4ovjgviQmQjxlHMWGUFgwq6OQ5IouL1fauGhSkRnyVk2+so/AFJJT8zoVtfPpApC8xbWt4Fskkrdm6tdyHe+8i1OzZZvXcb3oTJk3qeA6WA1B/9aAbVrVervpe0HXpGM7JvSLNPRt7ZyO6+WfjV4k291qyCVkg6kXxXdAEnr5Fd4YADxDoAHJ4GiOCsosnBi4139Gi4AIkKKbQAKcCalDyLAh3ESQ8dBSqf3FoYojUJn9G1eYGPUPH2JhYsJ/cJCUyP0Hpyb/F4fwBzr6D47uj3/+gaj+AxWGosvT/gMloovT/QvCFP83LuE/ODW1f+MgofoXlKgmB9kqEPFCUhVPjAYfjGucj/iaJOhv/kJWbOzed+qfssRG2SxLyRDYSkrF5enC2SSGSYvo1F+RhZG5RpBBfel7p9AHWVbRYQAEiAtYRd+yQgPIqOjC8GI0ok4NkG2luFm4LCcjzAf4JACDDQegpKbdhRIN65Na7oN1w98MZj7nRxdHD0bv3QZeyfZ8ReQR/BFOs7oJk5WnBv/34QQSfTQAGIBFx5gikg7vh5P5MAAvK/t3LR8EeuCBHjIoSUnOD/Ffar9Obf0AYWL+5ykGBgbm7xXqL/yvJxzR/z7h/MG7dH7HEWdioaOhoGRiHKSmoGBl6B2koqAgZ2ahnyAno6CgYGQepGBhHKWgJKekICdnYmYZpqSgZmQZHiWjZ2JmYKJkYWGmYNKwrIU2eTdmPWYSAvtBR9uzrPo+pLFJRga54X3cgx2yS5WOQmvJdiD8+BOtA7qffRwczBoaPW4T8rTzpbvpgfG52/Zw9NjDmD2fu69m1QURrS5dyUO7rCNGPXutup29DmbCQ/u5EWuwxsjrzs5CH4KILpuPetUiXP7oN73RTs9nOkwTDxyrbtbciIqnb8peX8L1XKT0hkXNf3QiVyL19UyMXqJv+GzNPGuEIJ+HFGXpEXar8quUDsUL5CScIC9puL+m3pGzpNhUSZa17pyu/RpwM656z5wGbwQD8AO6iQFohkehkr+3In/35thFlQ+AGORNBkBm+j6vajwcY2yl3sIdPY67NPo8PtJcUF/XbuSUKEkn2IzXt21E6NN8j1+2tAJF6a8Ef1rLJkGRf39N7NI8sNNCJGTopN4k1SqTxzCplxP7nRjL/4cRbE3iKpCgK11B44gAbJygvQTuubum7z3ERgqafSm0CyLh4KjrhTJ3dkrvleicrbi7EKBEcw2vc57hZ8lCPoFttBJTni6/oajjZBBN/c24+tWwck7n2Bef6C2YLlaxjUVDUiYpwL9jZ/WTT8JDXQhWgKAyzXwVD//phJqb2YX2K+IEcjdOwr6jBInN38umUzLNcnfNqk4ySm360Z86izNJPk/t5sgz2wuZcB7vZQpo42pDL7xysXB7wOeK2GM99brRlKSsnOn4/gZOo1vWHeS28nMc6g3peyAZV3D5TKJZi/KtsvmvAdTPpHU4H9fAfkb0DD5piKE7ottyFDnnnNBkUICsyc+W76/KSZ2f8X+JLFdJeit6PotB2W3Ukf8C8OCAEqiKGctKDV2NOhuZ9IGN4NHlgO9luoYprnB2htswcHfd2Sh16u8Tk5+//LrdiG/GDHTfBncgVyjw8ticb00pdLteS/slK7ClXsNG2YYjKC6uFddE4scdE+I6b08kKT0v6Y/+MjooEsheNkexavdmMvitqOeAeU+Iu5xP+Aq4zXr8+GaD+S6iUuS2lM/NE3jvMB0qjYmUeJOc8c5nN67bdQshe3FBKInSJrvJ/DOS+vFbWq6Npynt/bowXgd4W41PjAY3n3fTt0qi5OfIiaXQXpynrNovk2GjufnaOgsYt79qCzbgBOfwsJThBS3RNDRvfhf/wZ/xbeGNamlmLTer0YJwdud1XM3jx1ulwRosq4kfP2J215fstUW80j4z1VQ0pFBhWSQ8oRWFziZmibbCKgy9URhSMfz54VcQSpNCfwMKaVzQBUu3S/mJLfsA4byfOns/UemQKJpCrAmd+Nv+1tXAjD30MZfdC+adKBmTY11cpWX/B1qhQs3q9obSGMca6E+yLLDvl9wOK2meP1K/sX9hsvcucc80rXNrpHve6kp2z1nR1e2pa/7q77sQMX/lkkAxalrCLxnQ0I+Havn1Od8BdqM/dVb6StY+nuZ5r/uFAxuF0LzR1wt5YZKlr0m80Arup2FdORpppM0F6bSLVKKY5c4CtaTbYXUy7BrsF7uzWx0MINQSpKqz/RMEWX1jgoz5W7dUKyU2ZT3O5dnAjvud1o+rY52RGG7GvWQbupkIyaRBv8f0jO+lin0pZrvTcujHeq3UdUdi3wxDh+pb7Iu9XFqXUUnGPTc+vChOOm6MkH47cFAkkI6Xb+Lyi4WxM5fguQZgQEECQNh3BhQNE7kIIvcoLpHUO5x6HSwEVE15O115pJ6sHBqg0iGDFDRqaSeTnt2ve61ewXxdqL7gnDrW37iYrOK7obM8Ovobwcz2kJD+N5D/XqwMSM6RFB8eeTPuAeaKt6eX8X455tv7yn/B90texJDds8yNvkLTzTwvjPfhLXwgKTbwmove9lZQ//gMlXOsAyw0x1OdUtsXWhw//imeW5k2wReWfVuLE1uxBgrIjLKqXVvLjft+WGgVipGI6t2LyfiCIKSUn8k+H2a98ltEY2l5+xYJrk2FQGTtStZk7eV3n88VFBFVyV2bU8cRUVUvxoC1ULfHvLjhWSO1S0fEwIzPim5jGjTN/vNm89gbnNIvBbW5xYMrRxyFLXTqKN0iOKci1FrR5QoNS8c78sPMWDrIEtYp0NDfaETEa16vm5JJhuzOUqSOjdbXPRlwlu9Lzc3NWfgKB+250jqwslxtAUBNTTlhJf+hC4fnt/ZD9UkUN11Hn1dnN0fIb4GgCtUiST9fMObUWSE1Rd+K5ffgonN9wGzpOvjb0+9DmF0AGBUejW2qfhM4JTGs0qFi+IQRtOKTYqfPjnC7ln0ISx7Uv5Ma7Kci4s9SNvppiF8mIj1n+DNiTB0QugMQA2+CyIG3wHrKVAH1nBZbM0rVaYstYRHUxwudLhoRErsdBOVraFIoQEa0q6Yql+u13BWslLvanM1LzsO0M/X9TAfIT5cYY8WzGnroVY9rztSjRPZ6zuZWoNlvp8dYon6ObPOJAcTup5WqkWN1f8Bs79qBEk4r94CaENkIK6gPHGnbxTI4fnpvPBOQUW+Tj2yn7H/zRMcCJtO+NeH/eQ8b2r+VtAlaxgGMkvLGtUjZOUwTo9A1WBo+kEnXhbNoVHoYpFnvXijouZkuT0sQRq0tDmwYztaXVoW9LJOw+cIO8RIuGCAcaCQZR9kxENvc46++Mjm52KeQDatGt3gmWVMYSc5dSFUPduT3v5odYSfKnQrtr+fqMG6vsINjcRlwqby95abAdAq4I/NryKyqTNTdZbJbBw0rrDNhfy/jfsy9DbGrdwjFWmAwtefKrZMWbTIXVyfUxkldrOhMbswONR3LLvMRBWnMsQWjkADkQbBGEv48B0rwxUJeCi24yArdzqvKzl1dvuRIbuaSmM8gRqMt8vfaB9bsWKYEmXkPF8L4tSf52q0fBk5fCMfWWgV/VoO0DTqdKQEzaztg6sW61B5Hdsi4y8fiIPKqpjWHI9qDbzcD3jA6nY823dL+yadVcV4AcBnZU+9Vl2OtrdEEgrL2jEDytxpREbgh01tpiqyl1bcJqRrOvz8PFgm1jh+Fr+j/yEHLvJpug/PIENXbNpkcyPZ6apti/ZzrRFiGKZXnJ9u/VmrGSPdVp++GTybntFz9+/H3hi8NFQuWuY1wZuxdLeMpFeFSHM79S8TLIwMykz9dLHRZR7QroGQQsmP3zPYtytl6fNy5jOEztJt2vb2nQr28vdNiY2N9sQ2mDVC+ECQnpEAOXfOgJXGxaPfkizdv/DZrwE4KXqcdHZnIerqG/CkXaDzEQQQA645AcMOzkz4XVAlVOn82En7iSdhULmCmachf1kkDhY75EcjmSSOJ9B6fQTbRKB++yRV6uDrKkBV/J6yx1kH6BGCDgjiAi0B5ElzEMDe8tNlp54RF7HWHet00UzS7lcUx2vtiBBikoJdjdUzdpFg0eAYhm4siAalhL/j31EsDo1Bupi46/gAZEESx+chko5DSd/wrVv2H2MOPBFqEcx3mltFVaDdDXeXljdhJVqhfTwqdkyORzFqZ467jJxMpnbTeC8w5MFBuS3iIWE/7C1AwUF69/DoYT9N7U89r22SBjyZbLd/2Gakh2zCm1HX9A8TQ0nwysbr2O4yfq4F3KxkDqVbzadUtuNk3g0qubwpXD0bSU8ko9VRrLC/blZvCOWUN6x4xHTAdNO76RycsO9Jaz/NfM2QKOTbuDVUoUBXIP2SUgxTVdeoR7oW7zEQJGPEGHq4wD0Tm9CXzx4Sv4c19rVQUPgTBnBxkJBS22Q+jUZADP5f78LBSZST83p8/sPBT5wkbHH/+feyXtwIErSsgZ8UThbAHRL45WGvy5vW7OJVRqPqwEbVkM6DTTV0/VtN/tU4sEWbjExM3tMTDRR2qPbcTZ1BNr4RujgNl8Vv9G0e/fbfecIWHNp97SOcKBTQeIseni7LiNFTOFcsVq42ZLOXW+7NZEY/7guCWyM7xKn2jrGOCCHwTj+4cPk/B19o2VHUztR4ZyS4p9RW2XRvX2Oa33PcdcSYHr5/8mQ7C+7mbHr4OV4EJCyyYqqHNVrTQBztLyQneQv9SfBF6Vo2MdPSobK6XuFnwuYT7hPzBlB7QUDVD2O1as2SJAyZbfFmbM81vq42qMTq2TDP8VsCNjA3a0IqqOiG0IWiipEE0PZZyH6wzF53FsS/PHKIaEM9F8iT9J/zsavOhNTTzeiOMa5szE6EoZG1fqCxix06WeOmbkVaj875X1zekewiU+1Ljnxt6mmBqWCIgQS8uLbihFnwNfnE07cbNj9YY/31ZN+vWJWDDwyzqR6fZrW/d+6u6nnJnDZ3AFxYxl07sSd++o+GVFgg4HJfVwqPmwMdEfpV40rrWTynGmz0umK6pNBOKZsnte/Img3vMFmt4zlE7aRt/3NMx512lO//5AbQE+/CtruFy5bW6j2p2o0hDkE7Eo8c43Rlj6Xxgca0IHqyvmTDDbOgA75Lb16oEYG4GjnShMc8DMQfr/h4GSms0DccdaWd3eVmcnbI5/dfMqigOkYf4J8GHTbux/lO9/ftvrbAroIoExpPp11HbtpavKviu6roEVrS5U5I/23N4E20Sc99L5ULtwJuYFumDALX9zElSmaLXVEPviYUNe5hl5+MKvtvNxToIOI4f/8o9fbB0D+wYJb5D9S+91MDyJ5VW0K8Vn5X8WOHs6nsk/VUqOaFrv9X5Z2Z5rB2Ha+NH9tORCnnBWHzXr8unNPWRYGNNv209VfI4qC7+lvr2i7h340s8roZ8NtFmpviCywdS/Nu7qOQmsV9Nk9eL0tTZ21aTEaO9T1PVrZkRCM9IHnWcl9O3d0XNnKwoCjB+iwWoWlPw2Tc5viEbKdvShQswQbDTRUHvts6kFIUBEoQW5kc4/EakhYPnPhKl6J7cV+7OQ5npP3HX8BAjbolBUZqpYM2HGI0jCWV/DfH6FKfa1uHgPFLAVCo+j3XfC62ouYRN9BRAKS+mDmdd0c3l5t0UnH/20DpgEL5pfEh5ctclJz73Zt16KvSQGFZjxSUuAlRVxWEEq4bf0+mgQz53AFtb3uOgQStkgWbTr+I3UuLvKcE6QnPUCQtIapbiCj4J45YY7wRhFbR+Xv2pX6RkRnBBMWuY/p7L39TjtkjV/y28+zs/eMk53GB8UyBKiloWFll5kLDBp0s58WnN7ZDwABGNl3zGovGmAbslDntj1PIW+nGyz6jHaPOcEZUUIddjoZPwZoleHtVTJ2jXsYmYlzvKzUOUShBc+8pyCY9UCGZf7BgKk4/qWcxggrfoC3W0Sc+qbZ8OTOBE8sKC+pawPKFq/waG4BodDL/W7Trnfphn8jin7Bav9PTqbtb5Jo7B5wEG9KVMl+2UxkvcSK3omDmYNUBvY7YKbmR1yYJwkQ86E7jdey1lGiuHyoToQFRJ3fI79FbkFdEa9IMb2YDDjgyWxlw4ZuPt09ki1CAAkDDqYB6zpdc/Mr8b/SIbx/EQWTN/ANJY6s8sjgYpwsRB1ShCCRQlmcapHtjmRb09+OXp0hIYsnFxFtXJ3Zyj1JNY969foop++O8rBmjI9cfWPbMwMyUVFRkVORMjBQsHGwsTAxsTAzkLPT0dIz09JTMLIxMDMws1BTk5Iz0zIxUZGTkTK3tfU1dPR11ZYWVleamGtnrmfbnHMfohyiK7rK2whCPTbMN2gGxpMa70zOywABJi1aVObvUq3U83ZjOASFUG8ecbALYH6nJhrdTh1QzmGL86AQzchnlzdVNpzO7XTmIoDbC/DAG0HVAAYgTi5hbLEm8elETI5f1nYGSKDH4qSeoxiy/CKILV05fRgpCDZHqUOT4jPX5Nj/X1/ZZVb/fbns8A+ahlcctyHE1xDPe9/cOEKxQ28DkkZKtk1zm8OHmZ/GFu+hZPWkjfH4oRPJC0vQhPimBUD0zTnbzK47eNFVSvOYnUOan1c/CYVRneOgIEp3Dfw58Z+o/CBAM9QrFvV+hd6z/bLj2Zyd0R+/+O4OoAKNW1UcbhFppD+CcH4hdJPy22ZwbK+dcRgLo8HvAOs6zy+X2SM7oz75EtKLcJOLW19d65NQqgPqnSIKrdah/4VA/yX/Ue3yf/jDZ9WD3GZkpL4XsTUy5MMQvDCEYSwDgOaPiMSgsEzaO6FOnvz+sVZyt1LBZa7Nxzlf8SBRFNnKswt2RcKRGX02rVvOyEJeD3qmQu3ga4XondfwnSnnPn6CUOHFGy5BXc2ryk5VxKhnJw6gfKcIykxQkKyEHt+4szrM1y2S2pJExIr7jh1DGuxy0l8o/VuBnSfYPtUr4pYGuXaPCubKzpIVnkx3HWEJCBkAz0nmTlY/YEzO1BlzU1T7SfyN3BSJVISvG5iSplIMYVZnLfDe3mmeANMClMmisotYvuLp9jPIM0HqGr6qhhuUX55cfhrvNTu5iLaBWU4EwdOzq0kyFMwRIfYJQmaqWgQij57S56EntF0/Ve02roCS/gR+Q0vRj/Cg4gOINrAH0/syZKC53qp9DG4MnyBM8dLKBiK08hv5hort86i9Xt+HHsRLAVTVClFE+xF0AhUgiCO0KwouaMFh7/5BufDTZRbKKGRzFvyrEythcxdkI7Lg40b/TvghIEq09W4JGKOuIXmAJUX9ifHkgLWTH69jcbz1YaZj88K3kyfY0feLcfmu6BusQ4gXtPelM8kWgzDMSYqewkZRIbPItUqc8QPgzIgV/2TfCxchhU2/XZC0GcAwmb74Vu1KEiAGUOv5eGvNB8msKd/Lj8s+6f0fWGI+0A9swymHcQ3glKy78Hpr+Sam5I0s+KkfzAQlz3lJ2lOP6eaUS1Jrv0cb147/0XH4BRtR7axPO2jhI1BBWdkkLZB13lzkiQaWnvQXgPZC9P9/hC/NqDdTKeC6BccnDLlGi/FyJs5Ayil27T0Saeahum+dVAVHyZ/qG7iF0QqVRC3T7tCMS48M7SclVpJ6yRHQSczZlJ7aa0G6G84T6/940yWY1sFvARTZ3zLEgigBlzeJP5jLYJU9MGwmyM8WIbll65PNpQpOyeiFOxlRKaTtQdPhcSe3QHqUMTqWx9qD9RdoQ9+ArHWrp4F0L38PDy4eds+9RIW3WnSMhChW439smLSgRAOZIehjUlosEsThgkRuCstB44m0hQNaeZccHdpeNif+F1Vvx1I6E8kowbe+Rc0UcEeAVMAnquB6V22I9fLj37Plxi3hi0j2VsFwMhVvCMSsLhHF/HhdPaJCB7SAWEA4RoF5Py8s4WB4ZYZezQZxEGFxkvZgzJF8f2bTIsbPBi8KfZO3Zzi9kI+CO92CKFNupnplG/nYjkQIvAm42M4g61xHg65eWSyibi4kJszYGgqcPujjhiQsRO7B73AQzN6TTRctd3q5qWD0/aJ85zYjkFHvdMz2m8IKKZ86y5GBCgQtADtdnwKVWq9nnOxdR8+a4S9GGq/jdHQSxMNypsNJjDscMKhmhufj1VKIgzCAz65X96Thg+6fN1Q1dOcEbt8fCg9hdbvJp/HjO7O4YzInAt24h1eR2tKaekWkPaWFzscc1+4vkiqNuomSsoTZJ4I5/+eNckookW0HllaotNqYDITOeQ/pkLhT8eUa3iStB0BiIwUcPRfXCHJ8NER8Y6aaJ5nu+ybo4EN2cEinKCQEjXH8AGcpE3Q+/8MPXfxX/dqMldcdT8jdH3hkdzmTklvxCWcqhu2/quNF9aFGby58JW8kBkwI3OCiFSZEjizevfDqOxPTBEEqY9R2jFQtB4oFmP7AublcDy9qutL5tlUB+kWGIHmWwBIjmsvBcQ5EleCsrdNfyOEIw/LY+KprgRPmKgaq+ccLQfRzQ2rV0aAAwDuEHZBm535WVWei/eVt3++2jXzeweGRw6Nvaakxj7NwPNGsCqrJqF8fj6bEZQ1QkBPenUnbfSS2XMXCZiYEbNU8ljFhuR+c+X5sCEH6+xlbaURh6SJOyGsX+/pgFYfYJgjiZWmI+R7QS5lwdrKzB5kg/2mNwrRZooFRlAnFItCC0cG9yMQ37QQJElYHQNBLF5EeDGTO1PrRASTKRZ2b3dcLRtkEPIJ8aW+wI/cQ8KBQD5HgY05spZziLw+jqOj8dmWFp2NsF8IX+EBAj7O3NbC/ujE2aQGPBh0fDm8Pm2+1D4QHgv9GrKJXtpm5BxwIUOdX2mOFQZAWEzJ5weK/V6rol64Afl4bKQ5ow4FhLjCJGM/ctb4/fkAKnfQCqbQXutkOfHwpQfa2s/6CQVIquhkL8vS3ngVLu+No+Tlv0eFTnQnZNBINchZOvIVk2O1lTfnjyCSpPHNxl3m8II4lQi+vJiUIReA49wJsbuXmkKSv2wz3hg8tON8xrdN5kleUXX0VHAQBvlZs6itUcOQJYrRdU1DVKFIrurNnlLmhQ00cytk8Ju+GvdS9xTLwJnPko56PxgbtVx7Kea0nxf2CmQXqJh1gdvgIV6+HTyeUihj0Y98ckszVXl9BjWJAk5EjFEfDEoq36jLzuwMJB/7+ZiMDKbpExj3i19X3oHZ5zlc6SVXuI9M6OFWkcDV+RroGLOsZNsUWFs5KB9eRNMSNo69NpApRQnLEd9VJxh1qwSZaJh3Kd0wC37JCtaI99jW1Q94Peg1bEHQj5PtecHnVdcc1F41B6bkzR92lxvbm/jLwNYEn85u81/f1ubrxpOmqAsVvKRmZUNLmH0x8gmrhdhWPYUnT8USRqMV2gcj6t5yHoOARE+PjuPz1eoNuvBGCJsCUK7ppZfxJ8GuBZSYuOrQsw6jbITVhKkuDHKqM1yEemiY7U89hbe+hF/iUKlWC4PoQtcaivNRAwaXlSw+JbEP2z0Sfe6aCSjcO5jN8/PdBmVJeiumform4MSxA0dN6If+aq9IOXiVDr8sfPSoefMZaOgoQ7G6X0dtzkSve/TGvf8vXzyC6TyWEHbshy1QNn49WcqJ/M5gdo5XCuUbK/dSwIwdT5jS8BGhGgdg68nwB5qMRudYyIj9ZV+8fmxGcfPONO4yfWzjnDG/pWI0sXMQ8oOdkpCYZnFR654qpvQ9TCp8WPCj3b2eyjH7q5rKm60zL6ibL90qjiIRn9eXTBcMOgVTZyrux6d0580I6vod3QHNfsf2miM0MWQ3I09ZRR9Qw1Jnqb5JpvuI15k27Od9fvrTB+4FD+4uRAZy/TgriIxBQpQpu9sti6VJ3UsvL5dNNxaTx7RYrdRAxl4wXihSQeBDi70Md5tLmrzf4FmEp1Y5sHH/o5+isLZ+kBy1Jz51bWsibPoiIZ79srp1CXJcWzSleygt/K9sUsTRemHPBFaqfasL94DThren4S6VdobN/p8y4W4zri/8shH+KD0DqVdbz7082madQ+3da+28T+Pzp/3VNcQ2Bq7NyQQmWPOguHfkSsY3C/ZRb2Ty0ysE2kFCn5oDzVeDkCNXQQPjhVG5dnSmsWbUd8dvMHjLfzg7k/StxeJ1fvdTgImwKrXDg2GNsT4rk2A3V1ywvQEz0dRZPgnrQBrd2RH4Zvm2MzdCaKXp9u+iPn2813+g/3C7G6p84yeM+YJ6ZW3b6U8FpnVLfyEhNjy3C0Pzq7qdZ78N7EYQTvQNlqeaPuRdKu2H5IcOzESj+xRn2jMTeuQZmmoGDlrK/HkfRHrhSp7I5eetHTlfbDO/ODSEQddtCe63UyK6lynBycDk2s6C7M6iniNUOJ0cwtrhpu/YkOt61EPic64YWJjcwLCH0N/YaaKhjB0e7iXZKQ1kRmB+ubwQ07JdYw8x89EXnTzRn9MVNPQNN0soSd4rRakVViMfMSJrVL2uUFJfbXGgSRcei3FOMi5PKwzwZ85KoAhTiM0dCXlV7gJz4shZXr9y+L762l1XwWqaK9MZTeTu/ilO3im1k367zrwU3N6bjPv4AQGg7fDyQV7vZXPR2gGzQbiZb8IGpkpVVFbygTbzdb9skHxnxWLx1wcGUjhqpr0AkhSe08JeqHhMr1T4p4SXSfFaTCANQf2PhMz1peKG9ocudMXGMuTE/NAJmmsOWm1uLsLYjkoP7gGE9baLBZ3x9tO66fsxUj+srt5SoZpk1Rx4/Rmfpe21+XOTli1Rel6J/qlPp6L7h6nJEH8wS79pJcUW+Yttq0J05xn4r0od3Gdnnu3UamZHYs/mpzz1f1ZM4Q7SbYIJSLmGzsTsh6VRcQiRshzkrT5VciB7JTQTcxtqEqQ7t600sngoAZPk1YUwq829xXSgQ2zVhmXgPXqWwu62uwZKWLnIrNzn0cBOFuXGiqF71o/SVpVG9tnKjvea+l03G9Eo6bcw0zelcoQMeH1mci55GEvfWhH4bjX2FRc24wuVDOyikxHD2hB+ZSufUPhIBM8VqTtOE8t706Vj93IUo9T0pgEtrb2XrzjXAg4wxDo1ObBsSQu3FHcwDgEulIKtkmOgyygNhK0P6/5V/QggCYVio/kxGH8WovzD3w0uhh+OK0RyNxjbDh/wje7L1e9qMErvCHrWrcdMGBN9i52LhtM/y5agemiRbVAzp7AflfYe85qmEicLEcEHZ2H1a6sx2xNmZe5Ct0viWwuYq9SzViwyf4z07tOyQzHiWFZCdd7qNzv0kLHaeSmm/+MSESh8acQe0556jRX/y7VEvQBt8bsVJd0A1A7GgPznAxziOEnJgfr92DN71wXI0hefy5Hhfh+Za+TO2TMNUduvfKhzutUScmReku6BYn60tqRKYb+UvfH+1mUdGjhJ81fLOIN3BE4Co5uz+hnCIk4akUs9goOjndF6jPMKPw+bppTNHWE31c+Em1BU9eZ5z1xI9ZExkbvx5iupnOPq6dneydM8M4hiQ4alEwnZP1g2f6k5pHand3xpqm9oTlumqdyxN9wkUw5jjUkC4ASTjHbJDERm4naaeM5PR4rpuAQ4DClrQ0VZWpk5Dmt0XS/WnPd0WDxs11+9vCwsN9bKp4NBtn3IaALoqTJlZutDGm/+V6AmLGo/Qgmpl9CMx63L5W2j0X0ru/+5uU1SOdTYjAfbXjfiiOHQy+iqKl73nOoB6aG19yqLbMZmMPIZ6QXX7TdoA5HXmKy+o1WbUi72ogcCtIcD1jIGOutkN6lRtQpt2/FkZqZAxBJUhKvcTvkWL/6w2K0upzz2zmiE1CmjXO4BEf1rHU01DP6/1xw9hN44z/uGm76NfXTCZcnbikSMVxTUU5RQ42xxhwojt6Qsi6ST+DurLEgtH7lNjJaJ9THmfB2mXMrU6NCj9Lvi0R7OL8BFq4HkuvtFwI/8dp8BaVHCwYE05meNL7whgfiOsk7Gb9F2XXFZV0Nmxxysqn0++RO9N1CKeBAeSR9UFBy8rMM1L9eclz89yXHn7+ysN91GyQoKS4qyy8ryM/MzyuoyC/JKfySnZYXlxD70TcgObGXS5qT3OFmUx+0HWDgWmzRQ45hobGMKQkzLN825EtA+NNyOLH5997ye/OSzxRtq02MBo1fel3vzDHN9OU/5H3mToE3nvNXF+0mPb6p4ZtVRkbcrhHGvwrgTL6/iF42q6+ujoqtJTqu1sKG3v6tx8gtnGlRHmVgkwUa1xmHHnhULuU1rVbZCH0tP5mAS+P3FLtMUVAxm3da32ruKrpVUSC5JfT2AyoQkIy9afADRtGpO98ipeBg3FRADnFQ0ZJSDA66qMhaC2VqteyKUlL8Zkq8a0jOoey+kgR6q4C3avue+8fvguWo8oZ5B5nweKQJkUstFih/Eo22tc4ueAKbTylVYQ+0NDy24aFGtTrtMh97vSytzWz8YXlTp87udAk9/d33hMj7fVrnMfnw+aEMfUsPuFcRtFqzKkTHJrb9EsU9F9uT/UkE7oNGM4U6UAmekwoO8QVF2b/eaOo4tXBXjxvkvj8vtONjo+gZkzsa5b8yNGGIv9RZImhmmbn5dKWpcNaouUsX1cRkzxMgR5OSCEbzDkQfSTBy/CYoafyA58JsOgnnMV4ZyPqme2ZtsEn/55IrpfuMofyIJxz/kKDLLX/UUXaPlSN/dqsnzq2K5Dyvb2WIEr5kyzGL/w6GqnnZqv4gS73ZdnoDb7HVuooxGtpMppcsIJw8e4kvCBDqbRRyztzwSnNLFqCKprvRySHD6WF92O2YvJgm90IzEXluWB/mk/W1UzFcJMqwQSXEwiCvRsmDFcNbqLIO7BI1zb1b7l2JW8/P7+vhJ698p4LftGoXWzt77Dmvppjrnl1qXaRDz7x6zvi5XbaX57iuTUal87VIixBxX773FL4k2jaRfkjTpcs+jacjUjx2+lSo0QpCPWjA5PVW05UUbMMV0yaoK6l3E4cehLVIPSXhMax2GzUuixkMyvS+qD+662opOJ+aEStvjs0/2J8VoVrwWAkNb7MPraL2zQjkyEQ+RC7BbP1GbjqKNc9ufRpV8m3uuVtnS3nhm1OC5tFVWrr3vfdW9M6he0FX4hpSpD2zJLSx3/VmJMNHljZCbtnrpV5BD7qGn4ezkj9wVuO4FQgjNm6lt20quY6CuXieDL9KOxSLMouygdaTZg/jp3vpF3s8SbfRy2UOZBHURC2ixvODEeC8jgQliJfOtYXDPxkzUvgauC5rRAQ+SaubfihEHPKck8XHw3vYl2dvXV84TKxA8Hi8UTsXNaB5IayPPkbsj7HV1pEQTEsb61vLWaDl5Ia1DVmacM1sdSjKPtAn8hXKY4vxB7E2X+Pzocu5i0yUWT+7PGQxPuAGMiDUd/7oACdwlHi97zgxcLXstMDlr7ECApISD3FYe4C7lN3FNDa8OnXyoMOCybdyRqJKPGda3esrKnMfn1YC66KV7L/f+SOOsGR31r/0nzNOrFebd77OfwqNclweJvw1+MgpErtU9/WbbsCA5RjCmeievtqDM5Z/CKYl38kV/0Mctjvcw5B+HrixPn1LUgXW7xTKmC7MVF05yImL+2d4M66jyR2PPEaTlfiuPnEle6Ync1k6dEpvXKZaPwrERuxrnG+ibEotASHj2fkL0kXKqA3hyzGq2bnoyJfh3Q1Kc6vJ6GMbeF3oDUtYzZXEhz4GMFKtSm3ZaFftboYx/R1h/DtQ5vcq45xtYPhHUSqzsqUNysBKH+xholRXgTs+hZKVfpnP5fZmntlJc09518SjQ5F9Hm3hPVVHPr01pwUa0fo+OAIj6nDytEilzw8ox0yYww3HU0+yk+yjX08vO8WA7KTra3xWUeiFyMIlBjndDG3cSXunKdpPX4NsFGS/Oz4uJw4YP6h2zeo/qwyX6qI5fHidgtPAQfZ6vQ3BdhgPy6uW0SceiyTA+PPdxhOZmT6uM6eF5dQ0EZYClaH7jNv08Dem6Q+O/QV0G+0T3uaGcv3KtbLmJjNEfJnv0b3zxmh6tI91CBEZfjvPDIfv2t+KyT9htMHGg8fXNj/2QXclVZw2YcFZba5DuZt5hlbekJgrYIaAqsi8fw+ZfHYlJh6P/p1GSDiv03/HUjo+q+b0agIsHQWW0eW5L9m6PE5uoGl9bpFutipcQuRHTjcR7W0czuQMo6VHZL9LfWZI3ivU/aiQVSsXJm7wsv7eI5dYxUM+Y9iFEyZgmYzv4ANMSP81WS7d76jT27OYV17btivFNODbTByzX6BCaaSNfeI64BNsV5LdfUAwFEFL9v5iwfk5qwsT/wJ5/q4axMz6TqHPW/uCji1CzcuehjMOmL2+dlX4tvjF1jtlF0QFuuVymHRfFt9oKyEJipTnrU6oZktWyKy7fZTww1/a1W1jRcEh+zm/WuUIV33LfD/gKL+EM6SmFk6vH86rXCueVC+u9hZ16XC25/M+V+eZ4MxPD1v3NIX4+rLi21kZ+vF+5TC5wrmZGiygK4nx/LeVKyvnJmvmon2UGSU6klL4zzxKGGgLAt1NPEufJpV36iiRTf5DDw96i0oG8Qyty3OjtuRcZyATlp+5vRRWFzQkA05vTWXy8zUXcqOgjYUHDiO7GSjqccOFD64FpjqPbjXHWxTFvl5HZXFlHz6w/rCUQkImtV1b4XnYElU7e7J5Zb9WFo140IvArNRlIaNYF4fSroRWUKMtcM15Hrkglg+ZdYiensY00HGc1pxe0N39zQpG8aZpP2GQ2id9friw5fF/Irl3ZsDMvr7NbCwc42iGSRP5RuMdrtJ0EhvWE8r7bomgbj/UzNzlgGttPYGk4ZFm0u6KicVyeaeW3POb6p5o6TfGd8wiGuFqESnCDt8LMLDzimxNr+CQdg+7lk5EFX11CdRrV2YZWk0KEy90PqvBvyeWOq4bHvGP0LHlPPm0Yvfbw/vq+G1rETQiFvCclPn0xFDEmhvkS1FHx3MsdVjoHE8lDZzsNfV+VWLZfnn92xBtfeP87GH1KsEvvUQqc3E25gO+nTJOVtduBONrZoqU7/223HpnV0R5+2HDTx7bFuVIphPxXkgMWvmeaYvaSWQ++s0Yv0kyYNuy6WWTXaKaVYkUf2XoBsj+qJLvssA8wMB3c4tftGEQC8mFKzJN4LLzrjHtir+XjTOka5GEswJAz0mCj2fFVIfxlOgtJALs+xb2t1E4KOgW9FS00rmZj2Pr15rRMo7l3s7wD9FLuji0UYoBshwiwMFH6+p3eHnYaaT4azSL8DLxAbwbyNvjzOnj3J160fBWen3k5wXPPOVxNIdj4o8g4pWEvi3XD6tKIgciNh3W4kLZws5dv2gJ+8/uLLzRMBrl9UNGnfN95t7+lHy98vRRryJM7dXEZYeE3lRwJQd8CY0YxJWCMzdoULKbbcaF/BHZQ4mZn770IiTKJPlcKc68joo5DLRcl4/ayMfcOIluM696K9W53Hh1YPApYuA+g8ruOvJVr5ValYpiLQPpUOWcLalkWwBzTXQeVdhNMWIvt4XR4e6ngOVvp6E9OvBwQ4+rRYgBFR4NCBtx0JyNa0OspWHyVW9l22vpmASEqkl43mCsMRQ3NNEF+mScdffK0RzFAc9gweM9GRrRIL3WqXaB13bR19/cVCGFLXtUSzTtq/jLQBj/Jd9ttJFq8QrcZJ3+4cxsiPl4BuCbbxx856HxBrcIVLhGu/j4OoiJa1wNG8Mk0OocGs4b7QzVs8xZop0XPkcwTfxDtkIg+uW6tcFPAWLnvbE5blHe1aiDZa2RHDapZInyqFmbxaxGNkp56DZrDXcBhrcBfd0p61ch189KIboCABwt8Gy+GnOQIk1qbbEKH3M+qr3YVolqJ9o/OfheARmOtJGot+GbaWm6iPnMFVpgpraB28FJbIIjH9m38ppLR/czPBiSC1LBEhWteKku59A49fAQ8V8q5RNoEmbVezoHlKcab6obM8dtdu0YrUxpbzxUyuuoF2wfzXt9WEzjHHm4/FUv9Aq0pI1jOBr7qUULMTum1d5ODyzENSdTKCItcTdBYaUCJO86xgbQcHqCdt7nH3gL27CaMeKaWZErqUoDQfx1VQcxJwEv9k/4CV2p00/6gZEuK31NPQyv7b8cG2vOeJtfs6Z/SxEy1rkumeM2ClwnquQumHNSUSCw46OObNahCzxDd/QtEHq+9ubtutE/++3i7fVFNX86TfyLq0hw5I+3aagzZIUf7wMCX0qEMbRZDxqsrJ6vtDgb1Oi3LeRw1XOhIdbd3UTWQ1MTcdd8UGyPP2otwGYPAQFe+d+4b0qFzjCfu56uPo/tfzD6znW5WDm3jvH9y9V+ku3n9s2qpTh1H2u4YMJoIRfSItWpi5vbyZGPglnz4Qzir0qKiJI23igOhzPUmY3kcxTtGguz1nbqtyM1KzZ9U/LYZdxnPN4LYpaBcXT06K8gBn/ppzTknvColJM5PNYqgguCI7HwYzwhpMKyc3rDSHdA/M1CCHoyLTzcJBgdCDJqus3sphAT+r1wndqsWejU+/L63bgVyMRPTUTt6GyFzWUZbGFg4Jx8shSKVhHzadS/SOdHDnyzj8InAmWM4UXn8pl1vIdPXbQK6hZMTeVZWSG8PtHibmFPKO+rzRe9GpLyUFfecXuCau+bFyiTFKiIH1qjqzomqC2ODePz2yR0wqM4SJcMgXVwR/VDBnlP6HcQxQkX5xJBDYKSm8knDCAo9zbtkomrbq2/JGoMvy91j5FjhXzSL5XJNxXzwGL860b3baBO+6osnNmCnDbFbo4i5p4en6VUmEDlhPP1b64Up+fQnrZRotr3mVVDHfZeXsFX6IKpLfMNWDdjkcPQ08MZKOgXS69OHDL1LC7oWthfLPuUoIhzIeXqRzySQdoT/h2kY2YXm5mpiQwaTISBxfgK9HCRHkROpQRWXFz2y05z3TBwC9tb+gVbU0fChitlonWmgT9v91uybQmK8iyr5ws9k5uwY09/GxZ3sy0aHYhvHvDdgzaW4eTRzdj3G8VUdrdSU/50p/SRE0nn4qiE5Wm8a236afC3voMiC6zlsftUe44I6OmoRhRa+N1jB6NhBIgwhjCuUaPOPRzXDAH/K5BrZT7e4qU3/zsb7WxrZ+hzRZLXSU4KeKe5VOwHJXNZNgxFl25D8EBZZlPxQs7i4jyOIdf1NXoWI03Vu8OrwjnB2rvE9NMZX4YsWstp10nLh3cX6ZfPUUZh5BTp1L3DZg5bY1HdyVvIMugz9EO2TL7MXRmwXsSMlJBKfFxkdowACFEJg+JszcKnTCQlWYEe6GmTR7nTp/pOW6nl4u+FCzPjW2kwz9MxjI3kdElNr5uvsM/yFduevho3rE665tGjFCsR7ulVyIhlpaJAsX11mVxxyIN2pG6ggYr/farZeMqL7HszGfEK3j101jppRiN0bJr8Xm9T/g2NhNadE7IgIoAJsWNd2TEThBVD2EPkLm2GSyMpCQMNAORfYjbuu+/uRCyJhbjHVzxMa+9wfmt66N1ZCOY1VePhbDLCyx9sq9kbgO6txPZLRpmmH5yEeS0xBl3U7+3MkYhbbSewasza9eVjJPDsR3YECOJreIsLJ3/Y4mE/lelOioEYgb9vFWAAHNB/3irAQq7pPKhir2wcjY3NFFSwQaA/9sW8EQewYig4JFklJf+wzliev3x6dDZoNGyZILHGoCE9YtPYZ0RZlz4bje2lhGFDzo2TvpV0CH9C7swoCuI323ZJUIaaZ7tp40ORsaIqvYjy7ZKwDI4TbeNJOOx5D+qxgI9G5QT+anKUBwghmtjJyf98KXI6cFGieLJ7v0IxHbqUd8DbUIqfxJba1s6/wV16SMsTcAnD01UzTl1zcGJYAX9ZV7iDZEbeGWMj1LABazt211EcXY+eUVV0K5sryuNNCxsEjyEnmmE9Hcrx3pb6j7rlP+ogA1OCRB6GHKIPkfx858Unn/bZZYyPXhf/V13ANuhLfzo/9ccSJnLNSxuicfD1BL+vA9xwngmr6KyBomLCLPJtMtjmpyNxG4mGilNrLFRcWHipSg3w6o+CpVsepT8KTLHxoEh7/nwSU/Nu7kFt0+yzEbW6tVJ7T5NpIrZVJQv5/CaO57ta8YoVH5qwjKXzYhH6syytzEvoj6GofF2nv5gaPxChKxgsJyUEjQZciloHBTcCSLCQimo8M0wHqIlk0uO+ipIGQwLZ8/H5h3F3NzjL13Ts2UVYXcd/+JNxrVl4svpUWLNnbH7c7f20bBMCTySVTz7qAYjhu8GPg8nOdfzfzdXX79Q78IYwrvMUaXtC4AgAL9A3GED43eojo+Gf8P9UMzIC8P5EBTHG0EBXy2aEJRFJmKmwt0IzULqzhNlGK4yL8fR4KdxGM2tOOO4BPUTYdwJgZJrhFtIAUfbAIJBARMk6tkHMjaZ8G/z343fAKmli4ccwy2pBtjov3tPx3sAHNy4fgpXwsgmFcyc/o9Tzq7MTLp90MSP1EL+O8J0nhiOQAFFzDmAFcAonPx6kdXGCVv/7LxQAVNT/D61Y8m4=',
    'bsm_nuke_alarm': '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',
    'bsm_nuke_boom': 'eNqEenVYHM2y90JwCO5OcAvuTtDF3SG4LgTXheDu7u4WPHgS3JbgDsEdAgQP8G3ynnPuuc/3x52nman5VXd1V3VVd00vKtbWGgBYwL8ujKYstz9PwwY7RxhyGA8nFzNb1z8AjFTNPzU+8sP8fX6GUfnTEvDfLf9w2CLlrNGlXv7rCnz1jxhuKFfX9oPNWxUXa0oHWzPtvyilPCUnOyc7Ox87NyWDuqWFu7mtozWltKOHrYuTI8jS0Y3xb/fw/8h4I/lOGwYgDgDQuBIyyZS64odgEkuqEm2TSkLsT4gkFbGCSDkVDcZoXROoSgokIwwYAr8naAH+NAiX8MINiZJAogqhFdFNCqYXgVIRAlDM9g+GKfnvm7SADZQrgUQWss3Ojxa8y39HCsV0MaHYAWUIhuTnrOAaAWg9Gh451WAEgQPSkG8sDFFB/eyf8UPgeBhignbYh2eDUSUjsoLlee6IQ6wlvPD/6YNGQi4hGEFimDBERgI6AgSBz7ghYxIVxCFMAkgUIZTcFniABACgoIghqogBBZO4EQUwDABgiqvhDjmTjiSSjjSQoiK91oOHGgOABK0nF1UiF7cjl0Sjl0T7t+xFVrGMNf4tnH+bywEAqmpo0s64iH/bWQAASAX8UaW6UaU2UfsRcUghYTWwgI8AABy0G+53GsKyKVKTmloLraCV/yoGaZZEf5tDbYg5bWtViRDB/ooI4e88QIfxESuKvf/jv438kRCIXoRcK7CRs12gh54FbBAgy5Fr8U7KjmoX2M9xhYzs5XBAoFRRjh5aFrTefk5/gR7KPxR9g/f3LKY/lDPk8H0O1iCUoqv1TsiKbYFS8LW2cVkKDVBKrt1bPVuh5a+8f9+OBg5Jc3D+UBXd7WnZ3weglMrg4XoOJuR/1ftrZKi+4phhsaarjEjT+zaUMlhmxJyHErcH7MjEwTmSR1MHNiUpgki0qc7qQPp/DA4LEEeiCsVVl/v3zSyCKozQZZSxvCAIyFRZURTDOcbSNP73JnhS04QuhMbRj/mOubZfXQPEM69rfyawnxXcrK1vX9uiDmQsTVFH+Ws/SuhYJBGILBLU/hHKWJ7jgsJU8Y85Kf9MDQCgckk6hUX2P+WCdBKLVg0bWlhnOHlmNKS13C0X0tz12sAGi6FGt+A1aLlzN9VNs9T7X+Uf1aGBTgn1838UYRwkdB0XOKBJwfy3mtAJBXzAlf3rb/KNNArTNBPTLCpX3Co4Imq40jPcWlN4Rmp8IDVeyxkeIw1eIy1tkE4ayKDVfSXdcuUWvPFfxQjxr4rYAIBgEjVj0hvGpG3+OBp5cZthJoA4wh9nidpiiNvmT6KRT6K1TbL2TqvIzDrMzGOq+lsFgPmnyp8rqswrqtIrqsIr7iAiySYzraIyi3m07KSj7vj/Kqh/HZwGAHCjkXWhkVWnkVaHEn+t+xHtj3VJ+zhopF1Yxqa5/9FxCkcEalAdt8D/ngAAAG3kE+7YFKkSNu2cOquWBuucuvSchtb/dSnNcCvhQA2L/Cdgv+u7jtemx0kc1KQPM5QULCgL7JUsjDME5exjcphnDKlzvEMbTJMISYGHGg0OoAaNJI5hjn5SF4j8EY00RICJrHRQQLayeFYN2FCmLwQsbdW0386Bvo4ylOorVJOVatpXNUAbARChf6iF3xPwYMRxAYBANHUUxtAUMwjjfoL6qMAeqVmUQHmOOUSAITdlVIA+NxmbsRT6yrifkwKR38tJnpZngKr9BeqYXyQZuC2kAZj0gB8fSJWSuZVwaZVwpFVwjRZwpOdSuSe4edQ0tZRwleY0tfTwlbTSaJW4lJRwtTRwpLXwtDTSlLRaLCe5QUuaWmv4WnOtlgY3YJ009zUupaU/r1CuO/TVqBW0lv4fUVoLmlorvFAuj5qbkZqWpR5UsoeR3oKWzjwYyp3TUFrC09JK01qas9RKczdx01rTNlpa0NKbB6/Mh5rMg79VVHU4jtbVVTfWPDa+few4PU6Rn1H8M6A5KTUtJZ0WkIY7yABHegFPay5NWsMdKgVs4m65tCA15S6tlWr5p8tUSyNPS502aBOQlgd4w83IKN3dSNfK4DZ0xt3dKNVyQ8dS79bSaGjefeNWcaZVaWHOfUbLfWPefTcTtHIHbeaulRZqAq23ELrp7bhGkKem5b6WYmQCbUbgaMK33OMoXA8yXxFtrKdGk+35xGK0wtvRo5ThvnZA8m6TL4x7phkElbfmZmSS7r5mc9yhqqllpGO5dKulcwOGDmLzBrxBqLVwCzV52FxaruktuPQMNVWrNRQ6gv0MkJGu//bB7x5ON3cDaNuG8Z464U5ntzBRaMwjkEKjW5HhVWhYDRJgCw5AGJLzTlEiAjcYuhQwhiSo9xOGjAswErmqSzJWhqqrRxMGJwjQ0boqAxkKS1WBCoUh85KMDaHq+g61c1n60Twh0/oMpS2qwOjKUmIDex6ZGInhnOQkAfrSlL+McQGm3GDoEgpd6PRZGAd0Behpg+OAiFSlSUBF2lLCd0wNqSlmUMaivkP7QIYrQ+lAEtCBtlTXQFGgldA17k/n9H87L21RV7dPdVWHirJEBzJBRQGBHFAGVBS6JBAqSgMIHZUZM+OcLtCuASpKgWNeVT0aylAAckBFOTbszkvYsJZgmzPQDuKb19W2EL9j/KfzOXzz2u4/ndMOJgFj/3Qe2w5dDpUbdrP0a9oHFu1B7ddZrt8rW/Q1FNv/jKodXs/1rDv4O1TBAVVgTG2LvkGMQPi/Oo9qgYqyb7iBMqCiFIA8rYT2cTw3WfrVUIa9XcNelus5x96ihj1PG6E9tA99qKi9eXNovvQKHbo80KUEQuMe9k/cw1EBORAKJSI49ku4kTj2clKiOPYpS9Q59khD1Dn3KVOS1P9Q6iilJUnq9oUp6up2tdC4h/0T9yTctPiI0LClBSSgAN5/IB27FFbj1lryYBm5kprihkYW2V8EGn2gsX8Qd/e1v3W03I2MbqXUeKAI1MFF/kH0bsAzmn+R1lATbi0dKJJmuaFr9BdxNyDUnvuDgAz4wgwW3NduQ00FBNscjzvOH79dCA0BAD/hEAEFsCTasvyMxKgsf0cFTdygcyshRxWMCd1FSzHVgdC1kfADNC1hL0TDJW7EBkRAfRUpEbpFxqb82ScT/26W2JL/K0H7/2/wgDsVfsCd2GIBYwO/eCEVM8xHqNAvhKUZLmiCyIw8MQIIhSkpUEuZxnAglZbM6iukumIC5StbFs1qcoJV1YG1A8TmUJ+a169pmM8Sgvotvn2NwCIp0JZ1UNcV0n2boG7PMa/vet6dPm9Ww7O/Goz5rRnXvK795ofvOWOrvv2EyB1liGrDnL7rzz+JXjTH7WrwT2iCaRgjsE8e8vMroikA4Bn8CiAVFMtVQ5OLF4dA8EdbJGQAJaYZdIJzoHEIVRtamxSqDwOt+l8MXRKJ1uLfWGlKzD/1kEtTkv6DQV2i4B9MHfgXQ/pDHf4HY/xjn38o2v9QpSGYQIZ/qBRMScZ/UdiS/8aS/oOpq/8bg07Vv6gUdXloqkDKD3VVQgl6Ii1802JkAvKPf/0XumPj9mtrROZKjHNYV1IhcVRUSgIZwzjejVKWMWqgUIVSuUZRwRYOaCsMQLdVTDgAEtQE7OKq7K8AaOiYoogS9OIfmqFppaRFmBw3C1w4YioAiwMPQEPHsAMrHjogvTwA70b0I+jtmSCmJGYQZv8WAEXuy1dkPuGLMPrVH3C5ReqIfz9OoLOPAQAMwWNiTZHKhA0iyIYPIcrJ/d3LhwFfEAFfqGClpLjDEwsbvk5tXsBgY//nKwYODu7vE/Yv/c8Xjrj8/3zh/MFJkZji6Fk5ZsdpqWloqd6ysLFR09BwvGUZHJsZH4NizCzM36e+Dw4ODYyPG9r7I1/2ABHT0OWwabL9uWxcFDkSMc+CH30drz1rEXt0G+Kjj34fwaWMcM7CWYB+wNxc/EqogEXVx4isTPuNfVLbefP8s+or02P+oY6/DpM+LyQd/WtOtk454oFPqvyD3PpHF3amAsBJr/79jNGt/0MP043WhQvnbZ6tYswUPsMMGFL8kn6x3vB8yNgrRuFvf6wbq6LHGmWQXU6/WMF80MkjcKQPU5FffJbMNC3KbbjQpv1VHB1nDFdnOTtK3gKnWLgCYlj8JVxpW3X+m/LPT7zMFUHdmqcBv38rutixfDTyv9f9OCVA6hhyNKSyKV3a7dLhFXZkJ9SOLaH3QOXvCd9kNuvG2VyUAxFNr6HdG2EIK3fr+ODkXpJTS/YJQ6m8MhfsL5rXNkzTr+T55ZlSRoyBEaZ1iHRaGLipS4v2Hh4QYe8Ch51AxCVpGQa7e8q72ANzzjbduni9ZSQc/3Levq80IeJUHm+A4fnYbP7rvdt15Hx0Wll1ut467EABY7ZI8mQd5NUeicjJybZrxchRR65XbCfYiH/lkI3j8Tv5T/ag9NbBh3ilaz4kNmyxzej5XSMhsp/J/U7WxoP72h/I43N5AgmP5fFzDe2Z5ucwQ7VEO1EwTqW1EinnEhxumcPItNDrZD40Kj927LCdpqtF8zK6UJjx4jzMi+KnpcquUuM2A9WVg2Vg4CSYYA6tHTKISO3T8ffFnKo02ZQI/df0N2vv6Iexu+S6yAoCDmhxMCVG5Yk0QDpmlT9KSsgIhBa2FUTpDjkn6l81y3ShPABiAPgAinXNNNShRF7Qc5vBsx6Dg5uCwxoEv+oNG3KN6GbUm2JAEEAbltDAqZ7BRDWyX/9BM+99BdgDuNSJQIrKWQErPJUeFVW34S8LCAR8wa1tLhfh7tg6W5dBLAFNOvtfYgKkTDhhRMWJS6i/iOtUfq7T1rntzk3hX9noxso/F1sV2m+P+FDvcTdcykHVpsQJMLS2cPXkncvlQWSCUbyOT+on8mUPn86mE0Gu1z+6E3ztctCp0+6TfETsAkGXMqGbIBP9OEvZjWCI3WmfeT9P+pTtvndt9ni0a7Eo9kCPUzgPYjedPUceH9nvBFjYlgG/IjIEw7/+Yk/wmkSNObNIqt7Kp9vmai9KEWKnc42gtrI31FaX0Rp6CJLAtjCiG9W96V0kh8WFIZ1cxX2NYmAfm+ZswPRQZs8dILbTNaBgYbTTuIRIifQe/sPDAYczXUOOAj8Hx1XjCMKnWmBZcRNxdCvAz/R18eYrTLhPAO6U+0/j80Fa5Dkv+mUBJYZPAaBqW/v5lAqonH7sexgrHBrdn69VtWmu5ww7pz0Elxg8BX247W90naxMsoRHz6d+WCGcNX1XSSvGdjNBj7O7pU4lSUCaTk/XMMtM1lg39F7l5849f2j7yAVZtYmWRB8buxGxHTHMg1GcotkZ7HbHsuHVLQh/dGgTObLxNSMZsRjs+71O+3YTLZlLeHey89Toss4NkLXCow+D+hnm7HFBZf/W/97Pl1nf0ZGVMwthOmWroohGdfl5j+JxedIqnsbrOYm63T1sptobsz5d/XtV3clyA8eBM03KdlgnQmT85lIAuY6tEHLk50E1gcrVm5lUH8ZOEb/D5sn19xCrY5zD15rWhuU/PKwbwhMKltrtswrS7/pgQhWWs2C3okVTPH49G1zcW3MM07+WpkYJoZjNKKjioej1BiL6gFfWx5yMdlZyVEFWJArZB4wqTEh+Uvjxi03W5mf6JsnfmNZZjHGCfsoocU4DV7qTa1uQHjoEXS3Ga2gRdh07hk5cV0ZjJpsSxV5+eNLPW285M07lwrduwBmUG9b3ZqbkTwJi6Nu+wHXJPJHkFey0lWJoznur2TdXgvC8y25j13XKdZe2tWaTLHJylX2SxlXJKKqRsp48PFof+ZpvO+YU/MyE9AvQOYSMRVzxUjCZfElB8ch+mg5+JZyNCru2kMqSMqJrTjZBZdZa7DdjSnqYCfe6G5Mi/jU9Na+pYiq6aaKlkV3MaXCKu118b1wB/qR5tGGYoXTBdy/a/MMOnDpWC2gATt/ITA6ZQJclVwGsXvvlobPF3qTtU7L4drqLD57I3V+iSQhsecpknhISdPKaLhFXJwAu3a25o5+E7I56xNIe2XVo4/XbIjvlDqmRX4bZCE0Tzc+3O7+86lEquf6iWmKatC/ccUOdfKXRi9WQudJ/NwzWHno13O0VF1xUKvsqcTz6UY8MCytXjH9IdW9VnEwmp+GKZtnTomIzvNEDXe0WElRSlBTCq7KHv0jUYb3fUVO2gMJI7NVweuPdyYryGyaPxZgm+Ds69s9zUapIvQVwi6NPPF1Zf0FK8zj79vi2rUinuUweB/FL/+/NWY/uXVzQElOrLN2wlxaT6fj2kY16ZA2Lx8XOt1y7Dx6cIV7tpj4TyWPpMrMyRttOIk3ldJhZMPuHhuvNOEY6bSnGHfqGWpCYy4a5hrmiKi/HvMalXtOC1RXpNcoqTzjzaVFdZWm8R4vyO/k0LbgG32+FXLE4yNbBZBh0v6RbkZdSZY9tBbGZxvA/fXbiSzT4wf3UuagxtIy0/xQZdmS2L8jHKzQv/qoFkAtuMYABrK4QAWiVymQtaVTzolMTSKjter1+Sn2TVNE4fXxwFqwtxTUI20+VOR9az8jCQXzVHbeYUFZapJ5cGW1eVdHQzaD4KNfQ7XU3nI7lu8Cc7rZ0q/2hKXYeT7CiO9Zn+G3kDnWtTiASOZ4eT2ujG2gw4c4/WYIw9DIAc1m0dY4dtFkMk86ZafzrxLetffz7U0z0NkFXjvuh4SLJXjptFs0Q3a6Hey6xkBz2PGejFW9GiwLE5hTbw5jzfjoPXmkPq8BQzxn54DFd4yM2gPL1doUucYc6OdHaoSwyxFMeLuy9YwK5lhrA0PQC7loUQA34zhgYeRc7jA039uyyBBEhyBaVUHepNo86A1iY0lLRkwPefMxF/3LVVGunuQOX2PPU/mlPV/PLhlDfYruMMsDCfERi75Uc7CJj4OmhQ9LpaCeEuadXwVpzF7T1qE4K1u2yvz7meBKgYsBwsyz2eAJMU6Z+xDDhYaliuGxMaPbHMTg/zKOvT+umz5v6Vnpw/k6mAOzyGmBhUmE14BYgQqwL85mF+nCfIt5KrBDkl8LY9vtoY+JyLJqJ7joWuNmKPADXYV8H2R5fEIdZxgNQor6HMbWSIZBZQUox0HvC9cA8y8/+7ZpFJqbD7z5Sybm/wMFeFwPR2dDJKoX8emui/CWdjzRcUul7OzschDUt0ffDu4R62FCHInGdVwVfOrN6+xJwNwxny5ha2K+04hsb4g0bmEobf4QSW6rP7SFeCjOKWXaVvdn+7jlZK1cN59N8m0Ke0VkPGy+gwPrwJUEPjtZeSbGTTSZS4HSl/qvsaVIEeJjiBJYpvAHvPqpsybsGw4gZQsJQWs/Va72Ms0eMhVdHCS/KktcQro+RNZ98Mvsc+ko2vp2rRNB9B+b7TIkkThkOw/byfMHAQkmvTZJZ83MAKgvaXKIpfVNmx+jTHJILltKKr3rXRPNFetHIy/LWfug32r30I7aR7up11a/71CryY93fzpNHqb4IKWySa5ihrBI7ofEhPXcl2KZeRxiJjDoxFsg5y85SBMwubhiBDJ6Pi8JfUhmdp58qLs3eztsRKi6vjnNSUw3JNmxW2qzQzAPCLRDCa9rNO0wNyqI+9/xCOgZeCn/ejNBZJ/+9nJZAb209BSA3XD+aVrcw+3h3tuGeUHy2BDFLIRWxkkmGndHzx1GPSy2YX4V0iQz1dtMe+/bC+sim95HOfRbvpjUWstWz/BylU/ybrd2lVj78q7pFNYxWmeuZxrGC5YM6U7+R0bV738JhWsXQ3IxKG38zpQHfdLio9KWzr+qYpax3Who5hw7n2BJbcoPgSK/lAk6hMnNOZUMwGb8J2QrzvMSyHjrG3KGZC0S9p0ls2eUrfsQ8vSMfCacUh1FA54MX6ul2fY8lMx5mA1ccKMdZwf+WNXONLgb2maUnFVsQ7uO5786qrQOpc4UrOdEKwMIqnidFEc5gm8mJiHA+V1OsL3116bAMKGxvvp2pUPnOz8HcCU2BRH2IYatOu5c+eDnlWI09snzx+t7qzRLKu2sbrmdjb7h5vDJrr1u0c6DW9KiwEEkmid3vHK+wfPKLy4VqAOU+wQNarlr3zsiBgLmr9QB9eHCI59Fj8fjsvBRqZL3ouuKRgp9eliGXb9xCP35astsuayTj6KFy70uED7oMdSTa1+VmYuDwjfR8WD7AX3jdQiB8D/Bl8ri4bSnmKvJtxxkxPiXXSOvI9zK0edDdb84+4oCVOM8NlemIm1/42cBg9sNUvacbCQnwrgXKtmRFMl+DXHq9qCGayaO4ljAZ+ocgHJkIVqoY9BUphESQu4rFqXRPw2M2GrL7VNM0Yp31oHk4ow/2W85az8J0kZFDNbkPFTUE8uG5bMHB9aDEmO9dGTcxc58Bfd+ypaafIdZ7h5W8JoVc0a/2hgrYuqkYu3JaK96MWFkTovd6zWQjlQlwd5a9IhfumebxyUH+qOJYpzg4nFsspPMO1paTyzaL4dPYAMt1GjxX/CnLCKKJUFIzMcdbaw4SnyQ0pte1KuHUQNak3oBT3ckeaTlHSMXc3D7zR+cvrIEG5pzVirpBV8fuK6bP6gEMcWi2ruYSq7XJTZJRa4WrCB++405dDLWztzYwyXefGdH9lptOxI1cVXuZ/9k5i+GtlobFxcJi/lTbyrlLj6J70dnnVwHbZ3bsp3yJAVsK7+SJZxvP4JxumdLJu1jc46lU1LKA9h1mXcG/A1tWFbCHByhocy8fxyQskleqeYd8AgMIAfdeZfXRBKh0VsZO5JPwtDZsujIxA2ffrkNNL7CeHTQnCd8KsTEuLSWvsopnAH/5BW+C4P2YlOfZPKsCJBcYzZUQ/TLo803egVRYWZ4r3dlSKia+SFvv9oFj/G6rvAXfdMJXG72KMqNZV/kDrkaF2+9nPGqm6cg3BSiDc6cTuSSevSsC2hOlD/I8rQedpKXhBhdPz+6duQjJwkoWsYpVPE5+L9d7+H6c6MaK6xbnruKAz/kM0R/P6pqi644j0Nc+/pq2kCFCTvHOGXpj+VwUlif/sNDjG+Nk9I3T1rmoH27UQaq+ny20mQiuO5tl45LG4WbkmEVW1c2g98n84HMjjJr6jfaigeIPs8eZ8DNeFxeMqbe9N6vBnIs58dw8yMMP78N81UhmVUMqxIjfoyLFSL8dpdoEWATG+K/EglLywzZahMGxWDP1tZmWeTTLD6xueqnFkRetn4QpW45++6pXwm/73W5HTTY0mOaPpjVGRlUBfzeEkgGMWfxlkKMRAc8bJ6RpESJuqkOJlBI3eUR4tIGc5Ab5JsiyXKfMlgLj/G7YwVXKW9mksac8slYUD4WtPhfUcZVqjI+4IEgGjyXu+4eZN/FtDjYZNl3hWYfZwY7OeMo5nW+GtWyP6Oc0ciLqkD115KR3MOuSLtYHFUnexmtfjdsW0noZvoODl/UISjpd/iwX8XmGPHntcmKtaXiKR05NureWxmHjzq0JPOctskUQp9y0/1sfa55ZYjEuURtYnR3Ficql+Kpe/gNwbIkzkQXwr5OK3P85qXgFfQIX9p/wvo0MT38bHOyHjA4Pjs6P9Q+Njwz2Gwv30MPwYQCaXwQFC1wX43LN3dCJE2hnQpIqxA83KE79G2j7D1/ckvDXf9nN57Sm3DF6K1AUjhMMdeXpz9pdryvO/G6VobKfx49Y4FBp/lAtYptxac7yXdYZVljyFZJWvTKj6KJQue9FEAff0OsjvfPb/cGwbjPgrjLdj8/YFzwJRpfBorzW1rgHcrpipXbkYsG/7cmXKmO9KCKl59Ipkp5bH6POC/HjTyHjUaMUcXax2cTO0+Ma8WyfnNQ1ZRYFaYXpjQ178JFjCUh+vHjXfFyffycjcxMFx2letq+OzZBO5v4ywgFxeQA3zD1DeAxwSvg8Tbp7F3eK202wRxb635naEkT/eH92H7V0l5OMvxUeYd5enxSJ/ubnQ1yOw8vOY2qDswgZ2ScC9IpPEVF4+WzN71xM91++EKc4RvZYw4w1v495iezGiSRKdDwQ1e9aPl0o/yHUTvlcSacNmzKar4EuucxIcMoqxspOHJ2jF9VQHxuwUbxXscrdVi2fc7UX8IrDoOpdSQn41KObZvjZQDTrY99rwOmkJhpxbmsdPZeeOkCEayYtBw6/MebDFS/1SLEHzo3CeAoNWyQeU5a9vGDEFy5zGBTtHCuWk1p9vt2u474nfJGTuuSGckXIDaRF5cLmmeRbmwAjMi4q1psoctlsV6Ho8X2qXT+UHKbE4XykjnCmpnkJ/d+QYreumewEXVEv1sTWXWjaQHsXOz70fYBXeQKI/fPgrHTeYQBD5+kWIF8CjMMqAm8Br9zPD4l48p3CHcLqbQ7OjwVuo/eW9OX0tcOQRUnXfRDaDClhX1Q4g2R+HTAcOUi0ITHYcs5YMAROX63NrLRu3H+7XwkQIeg8SX4/AyxF4b47n9ocKfNPZu2PSbJGLs2sZ8tfzJ4UFBy8CJEMe121P0J3/xwiv8ZxVYD6LA+TY1LaFkOHHNMk6O142dp4leDcOJKn/H5ZZ0KM72tiX2dBF7UUkc4FLzX/KfD4+SUmS+F+EKWOwGbj+EDE6uKZM63oVVD/N9mOmFPjge/xSUz+iPGvSrW7C+16E78Dz7NFZOw2nbl4qzHXvge3KH2eeWXMIlryMTcU9rv/7KfqvlbvfXy3V5xcXO+kkVnmdjPN5WleeJKFt+OsmfZeEwe1vBif24wHBEtaaDVgU6manNJ+A+1IsYx6LXHsbWgsAdfSlm/eRMl2o2LCI/AW9XMctZlnNO+ZDi3e7mRxuE1ybiXujq7DhyyyJOpClCWyqB14NJzqsFw0SJwQOA+RK6Uml/oOnX2brJB68zAU0loO7zcHvu1YAJTgRLkFNc5jDUVW40TqhTi3cTUdtBWuOGLM6mqOAOSKol0fIeiA05cnSuTsa/Tyaw8WQKZIJRlQsyCnI7m1Dsynb7fQOrsMYSlu/W3wgPaLXGxEqaK6sUL4K8Vh4VPkyXH4q7xqt2PFDoHP9oxo4ePRGsomc8f5Ek29u88l7mb+yi+mlMoQtUFGA+lGr7qj+jxpl9Jn6+NdeuVHys05ZVY2qVqbu12pAx7F6usjD3CZxeKjNXiCTdje84bqTGy/ble0FpKB6k2/4kfU1o3cfnKZF+HaiY844sAVSxP15vrkmuAndh5pTxxuFDzgpa5ef7l2m1/KijGTI1cKfvTF19PI/Dm4prrFXu7Txbu8y8mJocZRRb+VGbxsrBadD/MuvV17ImIKW48Bcw/w2En8K1SY3XP5RsDokJ8TR8+LXeDDOCk1sh94NoGvRpsneWGrLzYRrzr9v3ToKIyAzmYe96gLCWCotxdrh8Bvx2UxJaSKnlsJCidNwUMBwj6oDyeEX497PrGSk3fWd4vNHpr9NpWjKnc4abzab5QGM10gyAciCccohzPBdA1Ew/sb9vjARJMAlimkzYTi4ppBDSCYJS6NRBnkFJ68Gq68MT2hbPl4eWVDZInH/U9Pih6Hc9TF+LKrpqtrDIIYmzzT3XVc0hRvgHKqaS/qPubzmPfXeuL+oF/vejbqLhX1OY7erAyTDgqUz46bgbgQ9N9KXpKZxFqawkbM54Q6UHvOHKiN6qPH0Ye9o6yN169OoTZ79EHMj7AaioteBo7spUdL1m8s/Bw0q9ZnJ5c9NbIuLSH09CpqpUYfSxChGixrQCq3jmbwr+n2QotGB5w3iFiTtnzqfvrFS4SsCixzppMxKMix70j+9XnNJ6aMjNzXRkbWLFbJYSWxP3uNcVEDPXRfnJVTC2eSqEnKFi8CT0rDprPtLae2+hF+z7RVwih2Pfyy8mNUNdpVGC5lC0hWJkeqIaH3G2ozcc88JmNlVf3+SOGW/aq/3eMqouPjytlt3NVPvbXm9g8MARWdfSNe1oMZW2teG061VXk3FLJzGS89mJM5VyxRukbP2Wzhh7N8XH2fbvOFkhQT9+SIsakxZlTbv8D6s/S8RRNEBCzvS4VxL6wpNR/oc388ySQSsRYKvGR5UpjOhXhc2Z37SD1uEWnfZttkFk3VR6qJVy37rpzZP49+eNCCZYiI+eWFl5F5ahJPjufDvVuxne6NJ+Ciz6LRoSQDblG2+BWUlmOhmFOqkRw9Vhx3pWfgHK3IjoPtJVxO2kBVTDZsnybhZumfTbtmmmsA/qUmQmv1BjYl+ULE/n1P+luDo/fvWMmJOO+FI8mJh3QseFZv8+usPen1s30CnZHZxocM3hvVAH/LsPb87sZDiUYGnB7XTjjQJ6+wJq1/FLeyQrOXxl/0tfbJ4c0j/93Ee2LTc8vWBJnGdfQVWOIzQrc2zHGAkeWZSkg8gUs+/BYes4e7Adl1iHDseGzPVsm08VtBElYtb1QuPSO1vYDL4vBMbxP8gJ3jpJfddBTZG6Zk05zDwvnkdVyQc90qs92gggcp/HK1icw9vKWeyZnJ9Z2+evbO0Tiu8/1Gv8ZKbv/FnUwF2WJX3nnvar0IygAuJFrsIJrOWmCs3s+Lyt8z3IqaDvrZ5YswEIf83f/E+QfhRdGZaaISoNGamngUOYhJz4ShsmRJJAwj0xRcrJ5eyOEm5VsWlB+mTJrxuG+vvdh3O3Iy88XV1d70jUKKk3mT2Bvh+nBzHHPGC7GjmFU64uv3piUJrx8YHGO5t1YMu+nCHOVdDi7nZpSewX3NWjcor8ufv0KGrJFfLwSn7ZJjmQiM5VP+ECXLOS1TmWIKJMqVn66T6x3qCfj64M7ol0++b9NAV6ykXrTWUXELJqi9QuAZi9/BC9o/gVv/3S2AEB2M/NPEIu8M0HSQGiItnjb+C5cYOYVaJ3NJ8pLWw+hk0C/veb9IYCfkymN8Bh91UitaBjG007l3a/zRu6WdZ2XYcaJRdhsYatOQYF4n7CC8Vdbtbn0sKL9jqumJlx0mbRLo6R/ONHPtqKdRL46nMI/jSi7yRrhSzFtALE3DDQP2WP4Zk9nDsK1iteJGKT6oHjn8IZz9g1c0x6urbh1XlRNqMWkqaUYkjh/aHuYy9C5+GZygC2Ohqq5QlJWoReMXZhqXpV8I/mg9JCixrwAvQ3X8nBZD1OhUnVwwnL6TMUmkDDrFX4OXEFbieeBcMPZv7x8g/b85KkF9ncO1A+zdo6jaBPWL9QISOfgBHO16N4h8p2Lz1rbJwk/U6cdenIttrGlOat+1sXzB1a0tafs0bbs+p75Lx/G1C7Pxb/zkP6WPFMdRzEeoD1vpqnC/udDFm45rdc9KxhlG3pSOkerJ7dd/iid7PxGCV+5YQ9v2tiVgdmzna9ukmEt309ut7CH6srNW9qzXp4kobNgqieb8CzgNWrD0FkFMYyElgq96TtbgZOX5UAHPIFLZmA5CktEWal9CJTQlC9W4dBq86d+1tgZrV2v3fLJ3bWoU+zP2ayLg97YK82VTvyBYEAR9ZslMBnhW+0u1jXm86Lqvr0ZCVSuyHngiXQyx27WQ1ojD2g6r5iJGMGJAVJ8fBlsOPWTpwmsebZMDRh8eskGGz2jH8roRRqkyRevvPQylRxLI4i/9dt/Hm+lKH2TpTrNVitjspl7LV50HssahjYeo+7Dio0pTtYqE8xz2n63Q1hE87Z4ADYskf1KTA54N1+HYfvwEiHuqOE3WaHpStBoswmeMN/epasKWimxd1rMJ9Jk9mkSTs2Gfrx8pJDSd6xuJ0U+6BBscy977cev5VgkoDaCcX5S/y7zeX1fgE/28nHngj3lr5R1linZUOD2CIhmqu83HUMvpFX/zUVSgH3/6vYcfSKFGiI7cdVS1/vOKEIgkHZQYqRDH8wUThx+c7R3g4+beipHbnkU5U3VhJrbbNZrg7vSEakrefucqALb7NuNvTFZC+KNs96ZIwj+ZaQfgf7LWDzR1BhQ8yUgNj5vreDYON4vHxRCZH/QX/K6yNRlUwFI65akdJ2i6V07nvY0rMnSm3qR2iifoIY3zj4mjdrVnZTrTWDL/SNC6Eir7oHhqDxJ5Gy1tWL7Dy3H2qX1TPtXSV8VY+smdj18Ly2lD7MN3kE/+wHg1P/lgeEQgDy5ZTrEBoXPvnuDUZtYpp6PYWL/tm2y1WFdKmCfuKXPP3mj+ysLfJ4HnW5/zJFGIOsTWPzG/T8L+0IifWaG7xSOsRLDgqDf0DrAOXbuQ+fgAbgubkeXWzT8O+qiwE4r7FXFk6FWt0rS2L2vemjSa+16Gtu9RLy2t+Ry/1/r8hF8ud/F0k1MS9lVT9vhoa5ozlTWKRtypuDnqaXDJ4syeVfmIdMRSu1W2ht/to3DcygRHnnB770OlkhLJttDmh7PVMKaodyyG9uONPydscG/9MuHGS15lrlm7Kcl85uPaq8Wc+3yy6oUfhXbTkizWtoZwtSHuR1HhXHL1bZInym5UVw9LIdGreNQ3VK16OjAXhOyExLrbBEL0J+0hify9BFOwdiWa6bPTMQhptLAq4QC+lzUxGbmnCXnJPhTyf5p26CRPfRElBY20Tvto+dHgCEmLmGo57gfgavoTTzTjBGHEKWovVBkEmvlCVrIVdR29cUxzQOvz55x5pJc/2PGsh62F/dqJQI3xGXy4/NqEjEANWIZlu+VKHAkFLBojV/vIoWhvp3LmIWp/9MNEEVp4UXbPYpYhsB9Ig9aeuKWg8Ku35Er7nuvbF+qLG5PtRlDi8NtuvEUkPX/4G+dWYYHiRu4e0vV+hk/QWWnuNLAmXFYrtrCK5yyC1ejs6is7pL6dtioSM9kvXyroWpLqs05Ij1FhKl7P7KZZsbwekVtLtjBP6S8ry+cj+KmxG+QYruBlbAapVlDzwV4wsnryLyEEf9siJWb6ld0UQd1ipeE7F/PtVwbGN6/ac5d8KylmBbn0dduJJ1EC8J0YBqn37lz9vM/TTM2sytf745V3w9SHAysCJyTTaG9uygf89leq04zNl1zEBV/xmtfpWj3HhwkTZaPR7XN+Pn61TtrjiRxOBljuvh1qGI7YtiHhEsGxpEEC5ueVX046rOip9fZC2gLu1PYURaJqpAl4VXTJB6Xf7N0ZY74cW8sLfnnNegBGGO2fpp9r01XloM5Dffmufyry9OkJmNaNgUG9siJS+30fXfrDSzjB5emiR4mlgpewl1wQD6ejE+Xs46x37vg5NEkcUzk3A3Vf+FDo1H4QcrPNIKyozkFX3H92ICHCbr0j5q1zE9s6ABXun8ZcOxoT2J7Tj+ZIsmbAn0TgLTn++4Ti4n9OKP78p8Vr/OwBvOGRsf6xob7eL/0DkH5I38jXgf6Z/me09X6aH9sA8UcI/xFl3CyVALH6x/HxGG51Dgb7rp3cyW0FK4gVnVOkb9DiRi0BYsh4Axur86qk6FVRO4PdGeJTz439+JqgSx0SBWdB2rcJ/9IwgTXvEVeVHZBQ6ZGpJ5NwBMUutxIyQcWmSLSBN+EYp/wb0HSek7nw7Fe0dc3iIfYkQSepIw7zp4HpBzKn3hyqcbb5PFG5Z0yJtnGI1pH2o7rLp3jkgNfF2q8kIdXR8ALSk2bJAT49N4XELUZpp8xuibEorhAS6BbqSYVkgfjxhqSTxKLR8ag5Ct4mMzMTKF/QpXTSYI+QLCvs+CIc7rYcMXrsXt8jPhNy3PStRWB/nHB5Jn+Gy6VMuJMSaGefXKob7RtV4r43UHg6YXDrEeqmUXPaZVNgcR6BkoXb5HXQya0k9MXADR8jncp9KHHKYveD4vUU1obV0Lf9d/d4g4zZ+bLOTmv7raIrn2FyydAwtMJoQy8dl8ScF+yEamv5nJNXshd69dBDPITNnuqQE1tXWFS4vBW8Ncq64t9N0ffyrCv60yD/OTLqvSQU5Hcjw58l/cjJaU4sj8abdJfZ6DcUYN2xLSokQRGJp5QjbIbVmawUt/WZx+7dl3G711POwsw4YhY4KWaFRwe/vhrVYlbrrPlY9FcMmuApOJW+KWA6wz1jUskmG39l7H46PnLPR8NKUVFW1sau83LVJlY84qbqMPJRUFaFbtvTOL3obcutJQvvfFto/2vek7bl5qK01g4iger0KInVBDY1IUePGJIA4TD06Cdz9bQAr8DaHmTtXmL25ROrzI3GsWhk8tVuGZh6PcDPgG3VhbW4NZsh54x0hOFf0yF0USgp4bXTX/mSKSt3aOvWZESUKU71UNINB7drKJDZA9TzEXVoOZLZf9SudvI0Aa8anr8cpMbaytXvCFZKNcDBn4j2ofHIvT99B9vy0FOo8IJu5B87Xq3jbu0mN6Ow3dqvl5r6WirshMxrjMw7cNVdSxDb9Hngo3ytLoeLKPjTJ6X+3Csbm1Zms+RdSIMceML5cdwxgTPFD7m+P8pIsYUkGOnsJooNI2146dW68HrJm82fRYGzv8/bhYR47YsleGEpuZp4k5LFBXQCYrvT85Ty9Dw/+JaIgOvDpbJ8MZ9k8/I+uVtULhAiDDV5sevbsVbIJnkt6fltejSKJFfYWntH1qJCKgPrpR2r1nWZkfACPvkGpxTq1+elKJUiZi1nKPYvHpIMjL0Q9vQsI3nGk/UxTU+CF/ECuLrlN0pY7WwZJrM889s5f+e8uG6BnSZ1o3+jvrgGfDdlreFxNYi4kem8hceDFPec6dlPS7MjcB4/2VZmpIB8AXks/jXYglDPEjPGFkDPFGq0HJt/PZxky1kMTQDihsSeWO/lH/A7s8iDhq7MO5gnGx0Y4kq5DYJawFvvv81oJ+y705w+gjbx8EtHWtt4e5xIkCkOk1bH+jqDJuSmS82DCyTIn1VV15XJyhjhjUJ8D17Qd7lheE3TvQsZfzB4qC2X0x3aymMusAe6xxRc0GExyOnlFPRxUH7IIggE0oUr77pd1qVbsU31dRzzl2PaY4poaWTbvVXx8vtRW2B20LY1jRydErDpBBAV9pcJA3vBFIBrlY3O6IiQJV4x0HIpvqMNZFUZb4kMF5jGi6u/NaDOHTFIupwvoUTQg8RP6E0rgIGPWfUc1Sfr9YaFZaL3zcEQOAuZxorCSjcvx5wNRTQZ5Cg2NeZOlIkopEEyLcxT/9dqDIgmagvhBZkEJlhKTR9ywG1zAJxa0rtBnod2FiZSUHxsMOPxPMxxPqKtIgX3dM8gw2C00B7K/ay3OViOSVrBQQau7MQjNUdahKPJkV06pHr9o2yr/tQ0nCipvxQCG8YruSKwz9pVjHcjRwLxR9LMPBq1QKoFcOVn0mLIzZldF7j1SUKuH3wi89a6XG0jqDQscUxIm4IbRwQxwnhvnidzF5mxXl3D7DHNsbTbih7NdgfRLIuf2LhJIyBJ4DTVvVdvwaUvMNmke7OdV2OckhcVLiXTcS1/iejtmpA6ni6PT/yOHsUavPdOHtImGQVHrHSS7COjjal2p/0NNa7Lm4WsXjmevgYM/rZeb8YdSlmHTHtjf4x8D3vAM2qPduSTFybgeeOIk7R1VxElLgtPfJI9FqcUO8ModiDjumXg5Q7RQ27auGmFnD7Q2tglEFQb3YG58sU4KusI1isu+QHUMj2GCD5uqEj17nljFLWNva9iuvzSFclzJI9SSVvcpznyJUV0WXrrtMpM5fpNN5zzTGmGyuC3IDYVhe3T2L0KNb5ynaTmjLBcO/YOlafhlQd4bXlPXl/W5jnsulsJjCfKGGZPk5Gi1EEakFQpecCOeynYOjdhhy4abYP8byA4igLu8lwnuTuli6+LCBI4NBjpkVNSS5xFfQc/tTg8G1cJHDYT+RyMxYih0+Nidxp5ucJ8PBgV+DxRdHA3wzw6x5dzdDHSL/lT5ChQDi15ZsTtvOlk0sIOqTHqNulZ9eQ0fLcuY/k5Mz2WmSX5Ufar2e5VWjyEiz4JGfHIxmzATFpQ5Hwe877vOIm0zFpA6FNdMcH50Go2rm3/i6qJrekuc/92n0F2FftLlKCVnGXVKav6zHl3hpoavkM9JqquCED0N7gO1sMRYGMi67FjhYoa/t6WkksjjAlYoOhGaeTI5RL/NqAiM3h8Xjk8A387zDrnZvkHv2sXyvJt+u6x6XzqYJ32V4iJmhYFChabGh9uxyp+B79TyprGnrKhnNEJiRTWRbLLcIYKXiz+13xvbqG9lM/blgJTXsFmX91OPol3PbREp6Z+XZGo+5XRN2OxhhCeUGZJJcqkdZ0IxjZWFdAkMbJ4HUG6IfRbmBrIelsLPEAJbCGzX6eYZvH0GFxG6QrmfhJ1w3om6fFktKFiA/zujPGym+o2ew3+pThJKP9+4aqHV6SpzqM+4HPcWfyoQlMin5hJrWvFDTf6HD2CvllnmJxNT6tJV9V8Y/nZp8DGCrvYDym+Lg94npHVvB5Rb2WY7zEbYyh3VWUlZ4tOc6gXrVaBhh3cEj/SDEgJiGn2diJx24770U1xEGXOTrNJ19hNKyuDvj757GnI7pEd4WTacOSpqbsyd4wxwFTLp/b/NAn8fjse1kvb0c5uITzI+m1VQFgtK5u6qFvQVua8S64KkWmtt1X0eI1eyWcRms17Jn7Fsh0r9b1JigPmfXkuc31Odl/o6H1otX76dAp5NmeF7SUNuku316GYr/3ydZGnSOOJa7lTo8tXo9u3jcG8NZSUCkz5trpJY16YK3FdKpurszlda4vKr1bIyEbbnYMNAa9bBvGeWjdGlCRiXEOk3F2/E55lscHx9Ef9dpdq71GT2HVYt+zEsm99+1rI406Sz4DsVar37q8cp9kC2UkXvAguuxVsPRnRim+N9kEPB8PfHI95cIgW1jxxoKFdD3t1wQnz+9EN0j6it49l7pv2SyksSZzIYfrUqKfC1qxJ3vzuGLO9G5zK+jU4niR26L0BHp0NCSeZYTRJ3TcNF6coocbxvZF478uOxettz47tKa0zdkG7G01jSA3tN68p5Rqid658JT3jOHW373COrj6UKVnb0yV9wi+OCn9D+/VLnBZ68lfBOmbAZTj91ttzr5kICu1ZFlb6umGQ7MTXJTmpPbC6wed6P/sbg19EFhzmmj3GftozyWSZ0gm9eili7ZA652G3FXXNVlxYf9R1ZWzXK3ZAc31eZlPfYrvvu2BAVp588nIS4YnyVbuy941X62Whx+ETaFutJr/Rg0+KNbHad1bBEVGuoLJk+hRiPuFXz+71Ob3yA3x5DL/KcGvbB3uGO077n2k2ombkqGeYp2mmh4gjW/o8mYqgWB4gaWPLqinEyoYvNu8or4OLZSuLggZ4X6rIvJN82t/Ocv9shY7qNMl2rLkvbHMX+gQ61pDuy5qSX4wY/jp7dmRcNTWPbCcalwAGQ163mpgQWcKSH4tow/z59VSkhTNG+bQSdHuSOUtEH5ikuXEyGSOWWa7U0y1/sSG6m+7+rTr3qtJE9CRIu/h9GAtq6hB++UG+ZlWJtH63rYa81a1CtIfesTWT4aeKbNrEmqHNZIxkoxCDfQ3dKSaudrnQg0L8odtTiCD9vqfIyeWl+10RYmJ5J3ecxQyVvT2vR9OgIWPWYG1H5xjLIxPdpMXqJT1XMjnZvdn76x6lC+wnI1IXr7Yb93cDgZHsV5aa9n5zFgMMteeaVrba+rmqTbDGKyKekWvtS4BlndkVe1cHirg4QhJtXpZMUZ5GPL2CX1zl4Qlo90ljsVMnLJ2xz29IL9+0M/B8w3tcM6VmbY2zaVrjfDt0sg0qpx6hmYJNrL2HD2nu8iOsk5IKCxkHX4hc7D6tvA52ZzVMJfW80zHudMmHOcF2n64O3lpJI7XmtsQdtxUGC2OVLNkuZeFAzvSzMfKL6RYU73kXjzm0i1q8ZJakGXUuWYdlwXVaMtp+BgZL3iReHWPCTl7MSplt+0t0z6NrshIdS38UEEmeIOQNWl8fxkP+zjVTukOjapfkR+dvuZAYQJYlwqOgUhpPO85gLVrfuDEP+qj8joVDv1XQc4Jyclub/+7uMyMvJp7Up/TpXmxJarND8HnlG7vEB571vYGi4A+Wr2qXKa+6b3ouxybP142myzxV7InySZcVUKth4bb8wEMgYiO6qfXeYB4zRhfd++K5UBmdU9tFHrF6A/dz7WbFZzB3y9qBTvMEYw3FiqVY6FsB/2bnu2l1HJeZPup1mPXH7nxsD2PA3a0UhXm24pX88jg7V0xScIFw39bljslQNK/tcXDv7vLnXn/W2pWW9s01fYEaA+ed46NGpBApzz69/UeFGO+ZGUWvvH43HY2SfLHIYB6i0RWKtQZmkjqHuGZvfJHhPo1xWXVbyp3eppUW6gtwGUKDefYEjIlhhLdlwvfEHNc3nOigoChXhwH9rml6x7EFZ60yZN6RpovCwqjVlm6TbE8HI28DqS71o1DXEWlwmfuNKrE35wL8WjH2MWV9DGD9GHyC/XgJEO8cy5OWOWpv6zyj5lIaTBFvl8vxz3pf17FaFeDV2azwqNfvbF98cbkZe7IIrIVtN5eSNlAqVOKAVNcjnFzPdFa2xEJ+KVk/rKqpPoLCjpXv32ROx5zT7HG34cyFFMXXSXLRSNjCuR4lLY+voz6OLqGQ8tNG3OCnHsmusw72RnqNpyiKWTXEeS08Kdty09VzUiurU0cJVPx8irjOkDPbGPM+6qc0Ny6F125FHlPjsbk+1nQXOr37jbPg5o/g0wrSe0ixNcFKKrhJJQc8j4HJ0DzIAXcUxXFvXUjDSbOb5ZBsaBXQjBjk35sknX3oon9nrmAhr5SU3uXYgpHLhtOystxPw3/mOItdpARMmrNKaBDbOxm1yXE/cU4M3hRNjv8NO+xbKj/bSTcmzibVYddexDqwzokxt5Sf2jPFACsbSL7PAXbKvDm5Pgimund8NVm63fyG2gObMbLr1PH96D4a43rbC9eQo4xsiVFzzbDxKdaey2u3PWm00IbT2focH0ycm0p4U3RxMXMVS1+hTmwrk3+dPEjD/OfkAR76JFLHWsYbHhsbHu6HDEPGZoaG+r8Nj/T1DX/NW+mOxb76O40RukSILdD0ZTaDIdAF4sZrzn0hvNC3QVKv89P6qm17TiFA2cv/oSbBN5y+QpJDoNlYYVPo6m5T/7ji0y+Mqgbqmq0vnBbFz5nza7Wjk1ezN+M/t2PWW34Lt95w9St2q0149kzfZTO8HFAwpayMOIke8ee+cPGw1wEFp1pmLB0vp28CM7c/sNqZzyN3bs3rnOmVC/jEro4hX39kG7TcYDt/FweGDCqnBBwMG7HcJtxaDmp3twTNBNjaudpy6RTmHXfzRIK91MTtlsFbdERr6qxmFpPsSiXYDCqVJbVKgx11nrkNDD6PN+dP9OBeo+6K+um2fmNFyDjLAheQNPH9WhBkdoqS4Hp+8FxKTA6flCRSr5s9DzW6sjiw1Yf/8rFzvaHXLTlhm11p6Iz7c4UzQeOGIyp7gTroBV+8yIVFS3SfQpn/ANdnOUnks6PJe+ox3Z5TxissqfjNRaqzoa1E85eoq8v6pOH8vOzamv7wWk/6hdP6Ceaf+6NKmn6xUqudHNct9udXqGZIgLxxcD0sOTSpzKfutBiv5VL/5fg9W/wGbeY7IfzXJFeEZDvs3ubXT2c0EOrTDbP5+uuQH0kLLTL0dlN+yBVF1YcF5Bp2yodVgioYvASG+816l5M2v1t9TE7o4+n0HTpO7boL+ZhdVhoFusxquqrUlCqPzRxZXVVtZYSEYg5scY53PHK+czWXPpPgH6WVP1LITBJckJ5yHrNJJ6uozEQZYiQ7eHC7OOfXlLyxvghZVdOI6h5I12udrUfNNkiekKlp1nqaMtoQJZHJnGIC9KCtp2j1TYTD/QwgN0ZfsjWQWk7jAoj4pjHg0KqS25tsz1y4PZv4VxuJ9mFhfP1VSA4yu/qCH0Z0REmNkxLyRnAi/bSWKY1/nl40O6M7rOFYvurNEWN8NH2O0y2WVgyVTR07PX5lYWKmvVvHgqiKitFgzAeRyyy9ZJVyF4DyAhO+ZB3u4L5spfddflxIgf/NhnsOhboMGp8ORRyM0ohwyomXStLr6UXC05j65jFQTfysZUrOsNwl0/P38kiW1oOBFscrmCSbFIM08vG1FJoGDAxsuc0Nb6llmFrIgQhXMQ1ySmEsEBR9wnu24FM9CWX9COiTT69OZm4cdnDzNfGW9teMujtVQQBq/hjrNnHHyzEE+kaMRYP5+zhtWfPaRiQTU7tEalbs6jzsDv1cPsVo4oDqxvArQy9UNAaKOZhfBYknxCjLDiPCZvS3CkrXOUyJvBGu0VaM1QEn4O6gzByP3eFEGspzsuGC5+ltpJIxlKTjcWbLSo5uS7CxJgivrVpLscewpq3vSxC5atdaksGwz8dgPvmOe8CPgEQh1NupVzGk7OIJ8pCMpBzxzOTuLPI20Xtrq4BOTgExXLlD4qClEqY1+lOVM689X8GABhJhshPmwsctDJnE/du2ca4bj42Q/D5Zlwal/EKVcj92KY0cTju172AVtxZ2B66PSdeC79w3OU9SvPIJqFyNiGK/aqbouQvKi1hWgfibNuYgdFMBTi420pP6bc2ONDGOyPXNrf0W1K1YmmHvybSO0D3Tny9nqhxF91bqUtEPff8fUW8VFQfTBYvilhDc3S24O8Gd4O4wOAR3CIHg7oMMhMHdB3d3t0GCOwR3uN9/1z33PO3nXlW1a6/a3asx/E1vmoPoIJ83XzcWtPunkGG25KRbywadDVjKiOBuk4Eg7mbW713B7BV2xp3pXJfNZJsPEf+aSEWQel2F8Jp+WR+Hpt/nV+0v1OkLttiwEGFE+LApTpYr28LJHCJNig/e+1KVW/xZZbDuSjmeqWUEE5UWpJrwu5cZo3Vh29cLX1D3p42a4O77Mh4LEbSU+m8n1cbjcPkVvjl39DxLPrZeH6erulbdJvKlQBEq6evn3dpcJrv0+eRy+E1QK/hyq1EzkB1vpoZoVEBKczyJxYkl0+xWG37CsCb/nUbhP4XA/RMdekOLYxO2YRmu/7nJ3clBn9Yjmy0lKjrYnHPkutIfa15x2SMVZXjAZswXKJ+WxgaJjqng9cB1+httAPKZtms4tLM9D9sYSvZChK0n/CV32vlnJdeUa9JGhiSCcoZmA8/YvqEdW5Ao7UYqITOXzT8gMaWZ+coNpt8hbE81wQvY4rQ4Z3QuuBhhgUGD2j4FcwrSpTVnACT59yr57jbhVmROGUMaq3At8s+evcaXhEWiQuT3SEPs9psieV59sWBMPr8Tet7Awv59WRFMqfMk57I1QJY4iLTbo8bLNDV2pO6f9pJ5EM/LPJHJ2mCIu8wizKKSBg47qinIsc9uCg52L7SDjQhohRw5yTOWSZM4dm+axjz/uVUnwCs609vhKfIr7tx8uSHAzZy33zlk5Q7corwRJBaOJ1V4G5PFi7nKbgg89OScYxTc6ZXA6/wCqcslDcp1AVVa7KdQJlgolRu9efR/nCYoduBELvDX8p5g+VJZsHqpfNpN5+psDaxitUpfQnOgbxueqkSpqtEw/W8S2FgorqPAgHntZh+YTHaXFm6WoYSb4eZOkVUwe6l9nlzG1ja9rr8M5iguDGyuOlC0JmNscY1vs6dkF1lYrsFMSPrijPPpJJOknDX2Abp01j/z6FlSPo58fsrn4rmk2chObqLNhay8D6s0949dtOQ1NOcA7TrAT37iM8hevTsholzJirjRqlLN3JxdxvMRvGLu8faDHImLOI8/w+d7Q+L8EtB6jvMoelfk8OXveEyUCQ2eDIJhp7fkISQRS3PCigZiz/VsG/eCsfEPQWx9gwdMG3gNT/bvcjOjEaybIC/M1WDlwRRybZqiP+x24hsupvxytWVqAYW6bF8xeDWJetrz2SeJOc5bqtgYQxA0+bTsI9vip3bM8rSxWRE+9k9edNBe+RrSrO0dE1v2pYq+8AZMaWThbwzp1Ax3kez5LrngH3tSmIcPOFr5deWvlS0kOmX7/BGRLLbamsTyzFZNxNlOUvBs8ZDNPc9UyplfT7FfObNWt/7K7fDcU4WYMDEkTeAO/sIquH7RRHcaiO0SzEFAg1xkSBf5+xn5DX+umThoPPB/yRfs360rToOa1kMDCq64jD+HCpipCrpZ5EOaFM8MftSxXfsRNgJx6PMls6zBejHDsoYsjtQ5eIk/Q5K42kz3rH+F1TsjWAcmFVPdQbPX38zfyYJdI41Tq27jjSZ/xTcQZHBjVkAk3HfKdJJwP1N/YijA6oQt4RQRjNx3klBfDF++dm/77TJ7aLHsrU5txB+avVjSxlTJpUu2ibxafPekSxvggItXzupdfTO3ZnCIYVpS+VJzxB0Z6tjL3Zqh8gAIFuTuggayJzfewPZ0Rwh+oYlbzySj49Yak4fbJx9POkscIB6PdH/yf16QzWt/OTCwYuGqZTZNG14g6C2owN2Uc/h17LBzEXBk5vzrMAuDf7A1H5hEsHWSWgcVah49YYHGfTytOCPYTeckmqqatUqW440YaGUskXvmXdtW3Wcw8jhp+P46pU92UcrEWgBb5vHGH1jfscl0k/mTex8afsJKHrrk5ay/udNu9GrnVYtP1l6MVfUJvWPKmU8gW41HcxhLJ1ix3y9eXMmFCzoNPE++/Qff8yDuJewObWrHBqIQD5hweUzJw41H3TT9WGq1rQW8EJ+Q7tHXvNJ1fRxBK0OuWVqKt+Yz/2z+tfRgKXTNZUqgwEoWKH0DD3n/zcq96aZgUfzSGaqrL9c5BldT+7BJ+423I5pdhDQm2pUgjyTHYtmpI1uUqZPwcp7I4mXnIg1IgVx+enG4/r6/1c+2d+8kflqQrt3ZT3BRqtjlaeuLtrfRiT8q9tIulySWoNutVyS4u9QYeeCxhFCHPam8/xk0HpibdfvvPyiGWSZ74lNXuVPGfJMl9C8rN7faUl77XOAhvh93/8yME3iJSRGj1WhLv9DfTnjqS/qQEkww+9FMknKoHRhC8TsJPb12NWjz30E51ffSTvCuFIQelMyRpSMLZQ7j8a2GRfkqNew4LlICuZPXyx8yk/n8+W/s+zm3IGdggtd+YAdPafLT/enB5r/bo5OAEddGljDzhJksV+5wOqtnK3ZhBb0/fkWOSN8U/rS7G4wrZfHbeWykokP3dahhyV/fWrI6KGE6ggcPopuAchsPQE8wLBc3+JMUMWKzsn/1fV5TUO/leO80szm8VB/fL2FVef/Zx3itC9mbyvggJ+zNKbVDqSFRQHompW/qkap6kE7U4gF6A1IOIVfa0jKtpKMXL6IT9SF1XU9j+ffD3PDT2mWgv2ZxjZ2Jg3mCd7uzKVRtiWRKtqP0QcZDXGhbi2eSIAIbZXFvmqCbRcgEb5o22SCQmYHt3SqfutLIrhdJxmncpdnBOBYbIaVJnPFcnOH3WQO6NzYo+21FccUXJj+wm48IaxS/wFMSZgTEOcSokF9ZIxbvNOUdazutenPA93rJ3DHdWBr6SzD16rcgYpHKr2kE+uRNQ+OGDJgYeaXkLJvYO/7WlDEeFTJ+R0hbAuS4p7HuV3o1ENmkCXmuuiMpg2Z39XgoqH3THkdJoFr9R3xRLrG3Btq8cKORl0u9xqrVhPWCcosmV70dhoaqplJ1zHIz4fqBdh94Omi/6w4/bXJOEMRSJSJPC33ZCLOhk4y/jmk9Nz4M/3u9A5g/hw1qD8z7TxZwPd15qO0V7cg608rsxGO/8j/zka4Of0A1b4SfDdUgYi43jgDqNpvdyEEoMKQ6LcTtrjXYyeTm/nRNbLAPUsULuvxybd/92XStk0so41b8UgU1fo8+VHHv5/PUerprnybPmDfRdscyRaaHBefY7PrwPex9W6TlRq1anlbT50ATLPa40Lof4/45t9NcX4AeAr+3+WzOHQ1HE6v3GsD1S8zOx3Y+kZ5M4dktIrzbJNCV6ld197FfsRW+LPe3RF1+neRw/nv9CP8+3lDIosS8JBvDkBTiOcIV6BhqBe73UKB7HqPinPrdNKJzJJcuRNas2SufjIzEo0N3n4OMCShPo+PpK0cS9cVpT3WOaFfhqhzDdwcibbBd+AZrBPdYJy7avLz5Dihr1JU/X+jnshOe3F6p6mX3CSTB5UKVlzdPz39kGYxaKtViClL7unvkbJmPj91uWXjeZ2ol8GSS1e37ndMx/4K0iT2qbFTvnnYaenxlWbGq4/hmFVWM0/qta2vaFEbMXlSWypaSH6bxRYwFRWGpU3Z6QiuV9jtI3u8va3xa9nxRcNfJ0z88PvLgdr7xNwW+k5wOHU+9kurGxPN9eS5012R+t7fo+VHT08ioiXvR6LGI2/hfMt0Wq1LP/ClfznM3ixGupq2QzrFcyocGInWFZCwKHDnqpqOhCPF0v5u82fu7s+qv6cqqFk6t0w3MMlahCgivxwNda88ZxqtJeyJKwJIsx42Wjp2RGyaGYSGxZrZthc2sQ+Ag39C8SHfSmthA5kakNMHM582sTnJs//+8AhJMzMt6sjlCqcLMM5WCMHb/aZftXv61W3/nZTS4IE51ZC2W4hKo9nzz6ZKTG7WAds0/RUuLkhj7nXy9G+HbC7hIW8pSK7NzRfacOkgXxR93X/8lL2pueeeNQU260ftdSjfr9PDXsoujJnnOn5WArATk60J4VQ6eaM1KpXJBs77GW4ZPoeCSTd5SfYpGsFJ4/sHfI5BQDIRrXL5MR0l6j79xd1U46dISfDOyaspBcs5g47u0uNVE+n9uRAD/by6B9F+NsPAkxBsYGB4YHBwYHRsZGZ8cGuwdmBwd7+uK2bhtD8slgFm7FJL+itqOaq5ACASGDzGGHF81fYhb+IHeno3PHals7fGTvuGkmA/1E40kon8raBbmc1ROZ2Utqb0Do1YVKXafG3PVV7x2NTh/M3tbCQItf4kzN8vwQ0wscZzDyPYvos7K+vKzw6v+tfdLpKI+IndgTEOkgZiIJF1d46djTBP/ifn2vyT1dFZfvplHCBCp06c7iHh4TxJ9F8uIdEsQNjxFADxHFskJZmtmTNVs+CvORWfhKTxro3WzWJbDvvsFOiIqk8PYBr8TjmaGqvpJ0azIAACFSWvYK5defHmmFxXvnuTkN36eE8FjJgWzSQQCfp0cnrLItLM15kU7ZnQbErhUFA+31iSKuBebpvTbFc+8RnZCT0/aUV+KcS+XRZsn61RyeLANr18oYqA48DxpjVP8BQDobmGVTvweTndYashS5+Wh9FLCz5uj77cYCZ3ct6ns4jhVt4GCWKGtEHQMhyGx+5T99+9Tv85XfhvpU+66V/JDpBo65vgR6mezRIsx4N4NApWxX9zgJSAPRjXnE/n8sgAAsQKckv/v5gyS9B/XfOyzwQKB4GMXmhYWB6ib96ko7Gmbn6R9SyPpz3F/b1yTHpY1CXMvtqussjt1shfmqkPztVQoV+pLUtmYPStVHsgjWT5Y4K5QOExBG+62l3rD7tTQd0STP+83lhcPeSEGaRzdn6iY3+VZuQIyocdVUpkpT1TBPrPN7hTaYRd784E39+Fv/TFHg+98Ts8Rsn36RFEFc192eQLh9Nidn/yDfe9Cp7+Dd5CCYt4EeI63YX96mTa0JqS7AawBQ8pq2CuHL5S+z4f/TuWM991P1oLuSz82rY23K/guVgqH2L1oAyPX4ab4QKCFy08zfYoH4uVdmnEHpt6/EPkuAOISDXINkLk9vRzZeIHZ2PIID6j3eQhbiJWFTTGVTIDPEV2jzrz0Qv/RoUg5BnS4FsbNlN1sxLudZKkZxf614rdGdjA2+ZrxmfVZ4+ec0RFKh7Rg2BTJ8VZqDFeiNwG2HEKHM1GeWZCadoDSGgr0gxa2q+JNiOd+G/mntzuQi6C9frINSWJUmUZGIX89OUAuef1pX3GxkP8FaOrrDd713PJl76pA538tU+Wwlm1KT5v11FC10VlTbB4oh5OzIH7jUL3EdAhowCCSO+SdCICrH17b0ZxB/PlSe57N8kuzaglRwWsMXvUilxpDZeB1F52GL7a+CHqgGHNT7em6RwTXOtQU+AKneX/vWOVb6ezQqxWpeqwzqWYV8xwm8rlE7aDApXval/zwFkenC3WobN98dCs8NNPQGBbkvxGrkOhsAvO41SlaonO4JF0oS0/Jfa9sOIsaK8oKfgOKfohTlF1xGNmnvqy23DV1dfX5/sGt3qdhwShvG2El354fXP/Ct1W4lFBx3H93i0H4UqjhbHUs7BIVMVFh4yjaILx89vVeRhWTAWN6wM9ptvpzusmW4mDbkLXYv4GIzP/ao+wITz+jF+SaKKOBXu7hxcuFs960U8zLKaWlSZe8RSHBPjVHxGvQVlCAQKCxMAH4GG5jrPPWDHPOl2XPOpIOUpfN3Kx4y0JfD4D5F7g7mnbn3Ai2xP+D/HNicz4liTBVDvqQw2p88Is2OHaSfHtDUpGh2jzz1j+yjFkTSXxNzs5VcVxWIoR2m+8jI8kuTf989RxpqvJCDKI5bn+1qApzJU2tpkwGcFsriv8mFlmePGlv/1hEKnXzvXtx0F7gu0H2EIER8gA+NSamFTv5xkazfk90Ju6j34PoUvddkH1QKWNcL0HCFjKZGk0S8eToaiB2oIlFE99Y6fq2V2YRdoruH2MzPxaE+v+xyYTuf2y69Jxtj5hpb0WOqo2RAACK3dXh9pXjXBYdZUndOT1Vce59yWManTnpvuvnZ4fvhjaX9j7/pn3Ubh/9QqBuGtz271Rx3GgBcPHjQFltGds9hjF+oIH6rcT58kCgyjklHUhYUY7I0Fq6gh0Yhm3IrEsw/JU6Hk7qQ2TM5ikTiLScj5ZEbGU9LdpbJGVhX7koxrpi1fBx0M9hIpdoSaw6Ln+XyHLbN7b8dFOf1OzelSWoD3ff5Su+cJjTQQclf2ku5kEEVbyB9m7hYP8GRj7LV3liUQvRRQCSgCby8ytu+WeAKDFNB5fUDr3jbqY88yaX+iL7O8qNtIzUf3oo2lFyGV9tMkq6mb+bxJJ7HI6cQ8qmb8KDTcJIfufcPIW8hNtXTJ+X718TOKU9uem90DTFsr25/5CmvxicjWudL14ica5lwAzH8gINEEK+T6lhIiL6jWN+4qQXbnip3jjzsP7q+Vmc0RdxFPcWk9yXD+1YVE4YmKz9n2ssBm/aQCzaT7qySSjTVM6LHJZ6hvERN9s3Ygf3YeF6/Pfc5bnt3NNIVJAk0kFEYz2MtYQNRFOvGYv05I6ZwrmmI6JOUi6ax6zU1XTYpjom7Pai1/ZMGGJBerkuXEda6Oerx9/uURhN4AUNQWYH3ObeE3HXKonhvZONE+IT2dzopI3Jm2bTIdFSr7zW97fmU1NfMmCovmDtUu5XCjRGI2Yl4OA4b8YdbcQP2mQ3bxKaN8m/M8nWkleXS4dejJMOlg8eT1e3nHthMd1JHzs6PNwaroL9Q40YEtaHCm4Fzz5vxrxt8t7vwv90SfhGz5SqACjmslbKD+C+JAtnoLJfwAx+X53IjpP/4bCxF2nQurFaYiEH56us3dmg901VE8wSwTTGbuIFiYVUoJD6+JdeDlRImx8gOR+5/vNLT+dwdRsQsHnSQsa7DGi4UN4TvNzavOJYfoi5D+gamyNKlIhYG41qxxlbM4vqPvDiT3XgxZq80FYugavjs/u3636HwzX55m5XyCOAm7GgO8sjkmEzEW/jbJ5ruKdb9ZXOKglzT0dG3cXgxw3xughofKOxYQqeCmZ9elVhiQsjYvsnzHc/wGep3ZyeLPSg1MaKxbXbDPrTfwY3UpJlkVutBCuYcHCGXxEzojSVKDsXrk28i21G3Ydu8mMHsRNZBV3vTj2d4FBPysay7473zUaRbAtHUUqvz06Yh6NvRfVJEK39yQ0DjI0Ipnme2D4MoQigwcllT118XNUANUes0yvOeqRZq0BozcWfndvMhsIVfgFtWfxBXIP6lJw6vrStgL0nXasfaL/lpKm+bAltmcC3nq5l+GFFMQJWnUygb0DlFwmY2g8TpkLfSLAdV7KexOgZUxEthwL+DQkGe3GFE2te5D7Zx+1xkLnRbZxp8IbMTEUsktNffR7ShzcyOnvftKuDC5Xgf0vyv1ofmeEo0l5syq429+iLFJP5oidZi8CpsgWBrbhFgyW2q8wl2lidHTHJ/uFAgRbvRtqae+NHPGMnJw9UsuaTS8IU0yu66OitqxM9HQybGehrrdi+NK9j8WuiDI651UbkTRU0lp5/c9+k/qmTWxocpHu2ytfNSAdpjnEAvHB/YHZlv5moOGOi/32Pzu6gdJj9BUDKtymuAycheL0cvhdeeieAna+PSbzZqBiWXUubxHdvp0LOpBJ8SD7B1Gy5YPDk/cOvCEThc3Fjb+LOVKLN/krtjzMgD/gadVxwmCEf0GqLHtXEOLv9g3MPp30v7BKycCPZhnxOp0hcxSQVYE8hfS4qwoSXiEu3iHeNT+obDZb1ZEaby2aFvOxMcpEK+TQTBGfeZRNFBabmFHtDRlcsaVh+vTuH+Ezdl5V/17lmq7yJOdUwYhZzeCOm+59KPuRMHTCb6M76+CRGQbPWqQhj+y4Aoyhylif7JU/3zeDiity1AQJvOl4WVaffng57zlZTAbMEo2q9pdeW9tSBC1CaT53pwq7ppX4ax+ldlZB/yifw4zv3wvRPF5Pm5EdPYdB8xRUdRzWS7+fCTtwla0d/+AS8mIqm+b5WrYtw7Ks2bjxQn9BgqrpRWfB4duwd3Zkpqy4PmRBebuhn+pLfG4VFv7B0J7AlPujlLyHXPI4kWfA4YLGfrI5Kj3B3KQbyRQU+wfz1J/W1upSl/63SK486MqEMHRUMSSbi32p7HediPhdWrXAJqKeE/RfsEYxTQoGGl/b6SJx1k0ZaiNSytKudKMYs3yE9qgd1nYqnHUsWassmm5woRrdNLlnnlpo8usiN2pBnd3CM4KRrig4PMqtmssdeWCLBA8uMKdKAfs/7FB9qpPMCtYdj4hW693Wj29BxAoLEJZGDQH8NxaqPH4zHPpncwG0hHwQlRRcB9qrEbv/8y/sginIxqYLCmBi+ARFF/rPyD0LPMPyK4yTsAthVblEcWQUz2VWZ3I840QNohuBhRuomQ515lQnJFdqB34NZJd7NNs8SqxGvK87Mfx5OjdPgHxqVgKuJgDjE53sErsVxxDxsQRXp66n+4FK2agn1z61CbE4SC+J4Wc1SOgTmbLZxbX1HALjvaPDAOdETEa+gwhbKE5GO47bud+DgQuSpZgBgebVgioOC/bWUINtOSGCEITHlp7vAh9X3JaVLMvFlq3QR6q9VgCf2cVe4/2aqxojQBAqYzdOKjWmrw7GVWL0/dDPclmMryT1TDxdCoWTno8rxa4Fq2VudCkLSucNn+501nvL9CJ8ym2jA7vPz5aZl35hUi1yfn0WiV865f97ALG++PEcTU5gsZ8zoRPkLsIzhfrJX0dEpUH5rn3fAH+YPc5WznYQHYKnMhM8WOjeeit5Pp43e3vOySBl0rN/R2tElMBeVwd3lkjrx3oj+yDnP+DVu8IZkMeWqldIt6kTb0fr1S/Ey2UXNjMlL1yk2lj8VXXypdwYzoZpJxVtr1nEIjFnwOlrZqf5A8idaTL9prSFG1Ik7lPASZ28h3QZAimICpHGSHFR11GRQ/vlwcOAcTMxl0G7vSr+wcCd56YD2m/kWxVXWZMC2MJDOjJpLmY6PiIatbIAF4ycM3rSAdk6Kwmr1uQm9/v2VBdij3UhBjOHDe6k7Ht0lDwLj/SgCbc7gWOfMqaFifzJolNsxGS0vK/kMEpnhU6mdkTEYvzNrFXRPls15WkZtxpNrDXx2V8gzQggutX/3vdqwe7vYOVjjgwHZv2XS/m/AeigtxeRywIqQ1yhEIBT9j1uKcPvecmp3Kf4XDtnG53zdJC47zYE2txeRPiDhFvCOUJ7iUWAaWUXW1yMgleNa9beGGhkM8Op1dsSwLIRFebhQ8UCygHjPd+9tq1c56ZrJagxtO1fNyiN24o38jxA8k2wJmzcX6knTlosZobG0zl5cSSrLxpaQKA8ZUh60SUXHcWpG4kc/50wuRpcFQd4tpVfepqROaxQThdE9vePiODqRFWd9TUBdw+AGTiQcyo1zWeN/rcoE/WBfCmE0gIJTznH+BaVpnZYnP3ViRwE79Pcuoe9H22WdfU0Q29Wpwd1eR69i2HDh1s0CRA632iCxQJObgXVYUmsPac3rmidUuwE8SKI6Yp5kPXsxWnGPXL51vwz8a5F6YldNGgCaXnVfmDZP1spx0QPpER6NpVHkrFkQp/3CfpFwIeyhrsnMk9683CPe+8EVuGpuCNkVYyDolxx0ekG5pgw7aNwT767vprbvorG4dtq0H6A5EmqMXCrItNGC+//ih/P/Gz8g/1dV+pYw8XpG+waGensn+3t7x4dGu4eGeid6+4KIAyfhbkaRYdZEL6dmoRvJkSDOYjA2N6MazQvo9IF1ODH7+uH9ZT6h1SKAQd0Lw9AFCPT9w/Us4JMQ2/WlgMizW9Nh2Ykl+H2nDWCCWp6J3/cnVuv2JvP9AZ1E2248DB2FxPCZvhECIfOyxTzlLi+Wpc1eaekncVNH51N3OG/8JOz653D1rkNqRqA1GmhvrblwT3L+oW5BLZU3YNftP9byT8w7yqKMbs9losaktBs0ufa7rYa2lc2v/FTLqqkMweQkQBX7pq4B1uOy9JMChd1hrdsXJuwRrWJlRbgiXrl7+1j2Fc9uthSaTrA+kWh5+GzIl37bAFwDETufb6be/v66qyghvsbiK6e0WOZ/EOb0b9wvSBL8dpvU4p9T/BG4sH1zXLbW67GYRCoIlTawQy3VddpsMkXNHksNi1yzbtoP0l2D903eCbL01h3bTNarVn8/pbstn+cQDInMIO3yHXSwtOpL7urrf7sgHZiEvHrFgKmDQoa0Hwqe1rQBW32s8pBrPZaBKXoWhnfUTm/Z+ys4iZeso1x3BY0NfMzEIhIpayW4fXvu7sJx0qjIB/99ssYa1m8a6STA5krdPNwg0LEapmlJEvPU02lLQgsHeSWBJ3uaAT9VmbYFnUJK3Hi8AddNB1GLXfPzjeVhPu0F9y3CeROX6tednytcWbWSsuLkFxi/JDY9jTL0uG/T/H7iuWzp3Ratd/JDnBqrlua6XsKMLuVA6vUGHR538wscwwVPg+nj5/NvMaYWcuR0fCjtj2qgLMsUPh/X7kV4k+cAMribsf9RaczSf8aLa+CenptYqgxh7F3h1fAWzX8gcS+mHxDQ0PXO7H+cvaWI2aFcnQ2G1Ygv2nwfI0nd50kfw7xX/YfQblRnREDeXoI/P8BxCzhQddrxFdh7l74MkFZTI0OPYRa22a/8yr3uINeFZ62y1TgZ0/iTd4h8nVaogkHR+o/TDk3G584pH6R4WvneU5WYslKkw+fN/oT50j0RO8/t/dKGgzd+7tXmWpAS1mqo9sEIPiPZuReO+63z5iS8CXPgOfbLFWzPR2tAclI6+UY/NiWCaMw4j7pW/ud++prAKmkof8cEqOtgSk+y3Et/LjWVBiZZ/Xtvg0UCVXGmsaFK815go3WURQJyUnQfA2zIsDOLNBP/USvD7ZqoiJ8FWZ9mdZRWl+we+mbSveuLzdy/5goqArIfi75b6MPxN+dOwi2ry97UNcWsh/DziDGrV9e2hhTRf6xnUcoP5ou1G+I1fs2wL4Sq184Q2iBeEgir0d/SRy1hW7SuOGdKTapmBrlRx37F6FrtUE2+dW2AbcybGMghA7YnVXASEwPtCs4YUVMPlG7WvnQGayeCRuQ1Oy8VlK7Ri4TYlFHiKmDm6Rfkbpz4Zw1O4iJdHfdA5hXOviv7PfoxiUTYYWtzxJe8W36NrMqAtUKfQoa42jFKHR34oAk7wN+74tzaHetOXIB3kdZWF00eZi9J37053aXeWZgEWx3M2x7yvM74JSCRWs93KzKhxC9GHTpEisa9NTPTu4UqqDhST6iY8hms8ThWPDkiyG0A9/7UoaYxI+kMY+utPjZvyT/gfMTB3VmaSjgR9HZjdboaD69wWcaZJ27ZmvoghNbhSquPBKEp/5Imk/XvtV5/H91Y66zhUDj8poVAhcIcfxFwYU71edFD502VDwimD5GgCUmaQ0+ltnuLHF6Ez36280kgiRrbvqmjOZFnwDUnM37tftS5XmTj3phSExKdaK7WeNMx18aPLvy0/hmVPjnnEgfV/PdFkols8CrE4VFyjHrekEC2JMIpaNwYpX9IqCpoD0XsJMAFcXUP6eeHrkcK8jGK/ew3hnyraa3PoqgTxfTFVUuvaqjdi2JPGn0qz5vCUaUkv9MEId+PTiqQA5uEKmyCanwhb3QfWgz7/qtIVQJKVKxNYJH1a9+WRYP9vgBEBpvsHeP5wmVy9clak/7MpTkpR3TnhJqDKUzPNcwnqz0gKK5I46yfImK6ZvyVcxLDJc0IhGbtUQ2hb8v6eq4dr7+/GIvBIGphtVtxClYetZRn1rw825Gm68+LrKFUOG2/KMpTtmVpBP9bnZL19kA08e2Izbx1hfkr/uB+P7sx25RYOWN2DFSfVfiVL2I9GhV+YyX6sZqyRAHafCEaXgZQhHmTjrjaP2gEU0PwW9mza6K/kB9QYKAQ38auyuZL7HVyEz1jMbOQXX39joEq010k6uJ1yYuqc/8YpPk1jt5tqMNh+NxRQNdMhRoz0XujM3d9/f4Ud9tQ8o4odEvsrRuonLAeA+7Qya4VHiQy/Vj7xxeTVWYRRJaGd0u85pS36bZlWULLMCRXpMhTF0GJ3brolUgC0u9gJXQWgnmFkkNsqb0Tqri5lQUNLb6Te4FyTx8bRpXnDttDp9/1NqYhLq3napxqOBnhemFKPKNcJ5PLPrtMCCoF7LSRywvUJlXE7InOuCwO7dWAiiXaMeXqaBxu0W6klfaY1KVRER7Ag+VBueKGBe0Bz6NxK5fQWn3npslZnYr/Fa7zAdiIxiDU/6qRZvXa26us+9Tr3bn6bIwi5d5xZMK5teNJ3KX9bV7O2Qn1mDKLV2whemydNNufkfxuVhYfVNZBFutYB9/zoX9pl4jF7TZvjkrL1R97TIua2vlO9/TeFSB3URdL67Ia4wn9t01uSl9e8FKDfTVSvh2/+MOfhitrVpS0aq2OccCT1Ur02JKV+5OBekf7voFiQ7fy9JDyF6j6bb2vTESOioBgchQkeWNzD9omSJ2KodGRTfBtnU/xOR2ImYDO/6MHA2WoPHR4ERo/NmTtXty8YiI8+sn5eYhyTq9lcP5SiX3UMGIuJuRlJqizkO1o3EyYyK7blv6ON+j5VYC3owOGvuv8RLLY6ZtxxkSsohTdd/LgBq/s1sg6Fa8gQc73Sk809k42hY0fmy7r6H+XTwym2iueY8vpk/sV5mSZDMsw9hCpljZ2k6KW/0DH4Tn7S0vTfRYd4AIdL2fomPjNfNO6AQn1/AmNiMDPrvT6ymxGVV+jmrvl1KjFO1PCS8Y8dG5rzKyjTC1QqD/tUgfuBT6KnpzvCxvUcFxYm92kDR7STDsPZ1wTtr0ZmjQ9nyfvWsq0rNjz3//61gji3ckt84Q49gTBgIjf1ux9HmH+QtUcE5wKDhmsAcWcnIpw1vHf+p4HAKPu6s1xIw1MrzbU4ySrpQF/CsjJHOjCrMVJHuvKz9V9bAD2dkRzasWHssiq/sgGnnlBDPFxd/O71OMYHo0iZ+YFmT07E+/kUfGaLgQVVdeDuMIfGqFpymoq9wL9eBECB99IP4Zwfnfi5Xy+LAxQYOd247YAJ5vpAb0J23NEFNCKU2LrMLFCGXHodRCaXOUQlKprwW3c2LsLHtT4nhT0ZkgGu0QhD2QMm6MBqnAvVzA9H6sgD1p3Dw1DT3R5lv90MZ2OMOZc0EVYMDps8Sx8fLgFrZRJf7ayu7fMUcesbvUBuZ9dFo02l4MZevi1+esbty+WC/pVBAsUPXJeLzNGzauT+rIOlPaBX8DCURTRX/nCMKtqDTqjHHT9MGfKh3KIGh0nu2SMydbKHBEV2sUaKKpuubxyqn0qBHQsRB0X/cU9SKeaDIliV8apNebv2XnbhlxorJhW7gZExyknrnR91Ex0sbNbIHNCGiL2WMl6OjBia68riPf/W3m4LAjjJzHAA4nAcjKD+cpN3JOTgtmvd/15H8vRqwLRTqn1WIZzSijfQNlSMZduXweEPIxbFoakScIYt99HrsxvF1sSs+ISCgTcnIm4oNyciGdl8wqc0datNK4qHhf7OvJ6v+jUYjDx3Bsg6TcosP1GyI5bEprSVcL93XsNmxdVxqN/8/jyIE5BRZ15LV7GoIeD5VMi1kq10vMuP1zOt+OKuuaUlbp4M+dTL/U1V2oLKQCWVSvsf8JYJ57bkYJReL18QtvwOxTEl6Mnsx251SDKzZEAvv6pECNyjwj4e/z59Dgjfn2GRazHBjloQLAllKZAmowDpOQxdME6yMOT/CUjgPSjyI/Eoc4rlVi5u2u3vau+Mze6dFiFtTUogcqfdqeKo5hkwMSkjIc1rEU8pmZIQJOHEWkkz0nPjc6ky63ngrXh9fxq9PrvxMNW6viOnezcHmtNUZp+Tqh8yRBpA6Bk+IiaIUZVEN8w74xLjsUN91l3tKvKVUldZxwpSPFt0/NGMhXlx2Vsq4LBsqvePQwl93wKd3LPntFWanW5V+dGSiZmYI3pF6q25s0di9sSRu/PHkyjlePgbfob+IKnuMWx1/i8gNO9vo0XJw7DcacXmBwv7a+BaBPNEPab0ETyOglr6a81Q8eRThymvqsEKmeWVunf3AICR8dXfbDmaffKR1gvQ9sanQvMTUPT9bjdrMzPk6K8o55dFMcKv0UIrliKTCYc/nYgeI+4ejhmVt8qtpiFpPrvVsH0/d6hV4/NRkciDkJ706c9PoBPnPC+4wiLBH+rIIEBAo9FFDC/GrZWRNGcpl5+RQ9qDZL1XS+8a1mdlBJLs00Ih9Jfko6bmbZYS1GlGvnAGQoF4wQChdPGebePTFgsGmF0s2/4aYSB8Z7R6Ld4cJ9Kz7bllRkrH7pDJVK+7W7MkKgm6Ma5mpoJGliaPv/AXH6Y8xz7eVjJH+sur2+n6xXwzOjcFM0LTra71fxIR/amuVPRcnbkLoXqjP5OdVtYP5BcODbzH/lTuca9Dr/J/NaQKSIB41MzbjFIpbssnDhcjTgCAhJpuuW/yvmd15WOzr68rum5r3Ajwa57bmL4utQv3mOVDTTejszDGA+CU/SAgYDuigkD5zuoYGz8AwSDSADaZLXC70WbB66+2hcej6b65O0ToBVF+vmarIdZa3BBmHa/ik+WzdFvyk89heeEpswmI8q3JiKdg3GAkCJLsKR6neECkjKLwgaK8EqY8THC9KpiJ0tfuyMRhJPtylPdu+VwrrEH8Kvling79Wye42zh1uN50SghipFsVEaMwiP8fNlkkarSTXQqivwikf5ZBTeN8IxUsOltunPKw3hNVJZ4wmW6f8eoEY28vTTfGVYKUQYiG1m1T79CBxsbQaTz9eYIad59tb38Z5mvk5vHRE55n1ca36WpdXMqi25Af6V94npccOh3xFjO1rwotAKRNn4KtPmTbF/Z4uVlHXEK/bewuEdtFzVbvQ/7hIEfvPHmVFHZB4EaGS3+vPGpu0tnTTSrwnujaMJcckufWVSkrsOEtb385sNLHWC6mN+4gcchmBJoL4ELnVAvQUwhAvyRTKKyKDc4bmcVZdTT+ubm9wdcDPNszQSTpjaECidBwU+EFNgVlSLvf3Cosppr62Z+Oak2zKl0kd+djrTiiHOxecgEQpbswepsYEfNfZHP30qkHZ/qMjhBz4M6PWM6U+opui0Ter9ibavEztKydrJxA09aOQkKYN17aIoXnTF3K2/9GJGfgnDqRXOj85tVxB/27pSKGq8xXNM0F2ldzI3HJRUiXU4bsO34bIv6rv/PIwu4/z9N+N9fYsw+bF74vb19A0MDA0ODA+MTvb093e3dXUMdkC7it/bMdUxieYstlWXgBFYofsgFigQgfDYlBQGQsf/J3I2U7U0rbVmiWzyuxe9rN5+QwctxR2fXtTtAw1PtRA22vdY2KBgjNzpiOW58RSpJ/jI56HEfJT2MgtRSsI0UZJLb/1TYQPJ8MemqXokSooRX3p7/MLalBPwbNo1O/chbeirV1aUnT0Ue8j3pHfjBsa/UduC83Er53NQ6jwsWY1fMIqgqd4vcfVwVuYf0NdjPdcaulaa639wtPZehdnkUI5kQv4n+h1mihMF9XAkNCo3jUfxnGCsAoZO9MOoED+fVkekzvuyMVLcHumVlkc3JyWEa17aW3hbwbf529voIwEKvsVErtiufLNEc8dNjrOnEXPJ3AHWtskOD9A+lC9FRe1khg083fwcVAmxbrpTt+Gk6JKzq19jYPxnZNmALBbh2QYP2jTA5TckgSrIcFA2DP3rgr3dWzG3uI5R+BmLkFa6T+Hf6Ly+MrPnHX/egg598hAUFyI8e6pJuPoFkk+QUaNDFmN94/UhQ4Hue3/X0YBvSsfikMCQAgOhi2trTurJwhwhF+wrj7Kkrhrd9dbopjy29PLtWbSHcO58E9gXWbgDPZWybrqAAw6V8ii0GTnzuInx/BToW9VD8iPAvkBlSIZ0an+A6VlG9KZMC+u5ciBf+tO36z+cLnTIu/033E/DERZXBIlPbs6sImNThfnbaB2IdNAJGokeREiMRDQzoYomwdSAorFN6KSyfXzjbV071ysMimboKjEM7XoufPOid+RdA9n78qh37LRLu74VlahIxkCZ6ErQqPSodAnxdHW2IyDnNcOrAcIawB72ZNnTK+YUwmCOmg53rTc9KY/ENcFlMegcC0Y2eFX/k/sGn7RGREsklWsS4wukTpPkFNFO/85X7EsP1ladg/Ch1IfPQQyKrX95SoPhAtBttdCD/nn60StZGyOnrLyYVz4yxC2Hpt06Sa4PNmlWsNINGr6jBOopQ9TXdjFl0fMIPTNj10m88ZVw2l90o7qB2jwgHyA8bt067uFPqPDiT5/UAznN0+J735tbMUZUq3YYk/EQg8A/BGGrlTvJ7Pv/0fTD97Z/R7Uty0sU2yVJl60YLklmrxryx9V+/o/3nncKbUhHsavSxB39TpYW2DTeOpDhJa3t+R7NgfcnVlLXhyYtJW/aOJjzB+9POyaZjWc7VfCpKaZVumImLdXE3KDSt1j9OkjTPqb8PD80eqZR3jDo0pSoS7LsLnV9HcxH2o9k4mbBpCF6XjP27FoHX2dTgL1TTlrt1sCBj62sS0flgUa2fG4RI3vbKDVTGxCn8T0OaQ1hQKw8AIHN2sFDdbK5ZH7vdFLRG7NYUZPfgad8A9dSDXFCuqzi68Y5ZJbg0n8FJqFTGxu84phrN/bV75pGLH/qmNV18Av+AFqH9WTX3omns74WZf1gcw5TEediaX37kxgPQ6PQBinziclLytOJvKj/eJ1bmg4GLzGFeJiUlxP69MnSR4XAyN1cquEtLKJ6mfiwmW0Kh/y1NEWI2KyBZi8nihwIkDfdcMbZlMHVRb9Y24qz4jY2xCXxtP/oammmWCfHGZcJkQeNKKbb1wGb8YK+eLsniaa/jpZ6s+vfAvB/y3Hhdfrj3ZFSu4fgJCr2NYaXpYnH78fcovgdHaHhGLmfEkCIfqN9JAZDz+NjRTxVb7DJe0rh5b25L/NRvvJNOtTEjaqk0Q+EsIV3A/8WJ92n6Tod7v5sTA0puPX6Lx5X3WSr7bjOW0Asbm+NZcUdSWkuwiiH692sv0bnKVDzhY1PwXEZda0nU3cC6gVALq72u9t2yCLCVvXYGgXzttf3xAAeOkvUUEluPpH848mMFBoGroYQAnNSz5JnVWHNPfvpmrZcuraXGr499SkeRtQlRdUwMgwf/FpO0P+dKtlH4wjDV72EJVtBypzM+gcPimPI7NaPw/otXQArS3rulurA7uxK/HMH0GJFea7HwTyrE2ZXeRGdWEMA9kBr5g1SxrNXZbHX2lWWO++vbhVwDvlAxc3S6h+t5Nejgcs+hHGdKy6HbFrEP7WjtVr0WHXrab6gywd+qNjs1ZTPr59N7qDLJQe77WubnFwLzb/NmxlMuQczvwghop0DpX5xERhfiewJa4ea35JSL9q+YbZa3yMTrzyVvHXUbXzXCzApFy2X9cZaTluze8bx7ZuRKx0m1mHRzqeAI2hGbi61mbcEfz7o66xBirhcgeIuOoZP+9Lwrt/JDV9kOdD/ZkBo21RTe2bHlvPWQzXtauoEw1XVLmdm2uhAKyNKlEjBWDdMsbcIva/cEJ9Awz1JnceyNrLs/viHNLohoGw2anZwZQUHQIUF4/UOKGeL/JJG3sScLY9Y1H1vLN5wpw5erAqNYrGBfSlubdcrhApoP+DCnaz1cC0UCZwNKgXhVt9sS/oddfkce5OIlwg90Bpyl2hi2OhMC39ieLaUjxVyuWoj9Vcn4XvifZisPognc28U/zWd9Wh4IESCMD5UxBcN549tOX0gZs9J3PP/dkA+VlHNyCpJTkG/4Hv6AMSCjJftdOaxkY7jk+s9oL0N15OVU1aljO1yjPRvB8SWdvUqzM+ihfohOkjgO+DBCZJNU/4gMan315m8gQUpMf5ri78u3VrH9BjOSDFSkYai9yXIONJ5r7v7wOrbTh9ylBxFn2TK7T+ZmVS4Q5+j5r99fPwdM7tvq87gFrgP6V4AM4N8821f/Yqye8Io3qmqyZC2vkIHZa2OyYMtyeNWlN3v2xRX6dN5BLlO6Gox5VthgfQ8BymWZIhmb/oexAPHWLtGKuBuxfqthbYnmjaGxCQO1ihHvsNO09TI5zj2znFvRn27Rl0Z6Hzc9LzGf3eK/E9iYYWwnkzXgkPTRqjLqwG76vOpPBHxrhEte2ZrxrzcclkUiaeb9mXzsK5ukEeKGajeK9Xq+yPby4v4csxLUEnsWn+vgM82qLlcA/TS7bG+RX2+8eBeDm36oucyxgZjjqN4gNVcfSCO8SJw1xtG6WYD4jecNfT9XL0LrOqJoxYGqxowMb+e4ySlJg7RhmMXg41RZmDEoHN7Ss2QuXnajWjkvW41ZkPz6sFmLRU0h/W3DyaS6/OX6+aDEX7+p+HsENKhWFJC1sKdmYEGqoJc9Mz1rP5fRrd9Z9hgyDBDzfe28m4f/A3PWLaA9zXQUmQWCJbYAFDeI0oQgovtd/LiseFZKufFSIziODqbr5U4pcxJTIzeFuT//8xq77FJs7fF5zrelh6SeeDbKipRk1wiaGtr/WuPkRnBszdFqQ2vTUG5KFN8ec2xraFkVNXt4xOVASfyz0/eJts8x4fnIEwzKTq/FuPN+FmXi8rPsxrdmFV6KC7XkKwvNxDtISn1F+hKK5g5H7xB/psltHYTn6zlbTCPsf4cRIsmgXO6X3Qz/nvnakHUgMysdm/mRU5J2lnRgrlqlIAGQlWk9IjwTvSF2Y5tXkUuXio19LzrIyD2mmxZ5EOIOEjYvSNHWJ/0L9RXZ7PF5jbnAASOKS8KvNs9pZJJ0sgj0m++EPzkP7JBE6lXBLTCF+nRIIzUt3RCryop9RvoIkTPmTEtlwZrNSYQAx877P2enKLbNJte7txqHvF921a6EOR2UzUHN27nBux8l71IbbNTipU/q1mmbg9D75Ll5YRWwCPuQncqocwLMf2zyfO7ggKn0f6C3bbYjAailcEaTEW6QB0VIZ5PGJzzRuUFto7FymrRe8FCSGu4UudNdN8ZJds3fKEUJPYI/r6anyPyL5D1NAqwodM3AGDmowbEUZryIYAf3iCjGeU/E3mwC/d4GQIjdnWmWW7R3l2Tl25MDPhx1dOT5N7IMd/+KhQHdZKqqCfcu9w9tx9PMxF+hA+gUf328ANm/u9kIfH39R6UgIWX7YWUNlRAkDch5fq4he5bbgpMBY3N2J/ymd0BNdas6TObD8rN+PZZ+ySy35pAC9grnRtBWXMsUVPnvI6vzUUuAKPfXnk1G6jxz+sKUNvLxO6YWnfASPyX7aj6a31UMnwwnxYmTaqmfUD+dSJUkTTqaCcque/DlnJtzY6mmluP4Vol1+KsYqyUE99N3Fr50ybfh1GPQYK02IZ99r7j8Np4prdayFjhtJDI6NMIYql+dGIHXMNdYoXKwoH3sdTlkFOQ3Xqw/0a06dRfdyF1V3qDkyiIHQcoQozCxfRU0diaEKZ6WmZijFGpTSEY8oucuJsULJbu6sApjxyo+pzG2uL1CfGAx4QoUBg6AQbSkvsnyDa603uDuNU8l14FwopPz5CaoXr0ja9mtwK5d22DSVqr2r59zzy8vlouLbEaArwl6BfcM38T7MmoECvbzFYulySiNojD9lB6SwTxc0Sa94b4w/clx2v/oXxjj241vaDg33i+i0+vJDaYXLSXYF9q4HioXsaaDzlLkqrLdl9bfCx7ijb4G2QRciGGgwQQIlOEscctFGLESU1oO2ZIQoZ5trSVLn5geYD8YHqCPqsRDVWMOEYp0vdwyGFmMJniYd8YSWmv3HX+4DZheHUEcH2WX5uR45MRNGHgvzGwUZWcXRg1oCgwj3lQhp9tqRHVQJzI6Tn1CuljSQxPbZLnvtoujwo4J0lUZfp7ErhF/FbJmT1nEK82NY3MkkTXdFJPKymfCIwa/w/xL8jIZKGbFb7qCtgWHpbbeVjU7G8LRlzBRTiKsoAZFBJxbP3PA/OXMcIQPiRXLhO3LNPFTp8LTE1VoGt9atkt4SvriH9ic2aN1fIJPYNyR23j2vkY6m59b+YBLb3+5fPZ8U69hmpVTVsKGTeYxayBZjIVOyIzTgreBxJA6Sr627ZY+P6OIWYeVEO1X9PMCR1jAf/sB0LX3ZNUILnS/Rr9zogd4Gk41bjXZa71XJh84TW82jWlZ7+fYdALphGO5gvSr5dmjyK4qjnxOuEg85P6mxJ5bMrloBmLXw9CKZQTU1AVa/4yEPRNrW153W3BdkAUACguwV6r1HQQu0n4cLJIPB/uLx/N4D5+du4uI1QntvrDEaBmkLbIop5EtxzyvCBoMOi38eiDRz1G8D+37crB31u/a75xJk3+E3C0TC+NSvVWsKud+p2fD5Q6Iii8qED4Y/hVmCD2hqRzN2EwWbtBIhYQKQ02GL7o6mlk9D0W5INFB6VzCSs3ZMjXnhJ5LWqyxo/XkTlmnrJMWawN9EN5Zx4auBi7ZS5qroYagXhMGBJiu9ADlukBXGDPTLwt/+KmtAUO3GqpwStNi75kJj1W09PQMiu7sk91CW8G0i9BvvHoxXjQxcurCG708pgd6iceCmswn6srt5j8RDmQILzczXP/M6C6KGkl3MOBfernO2kiUBDuwjGSU9o1aqSPaCmvV/8UDVhKfdfEkt/shOHVyP2bIF7LH7lrThip2eKPF2At6QEZ6Cy7ehpRNLn/YEq8+xstnTZyck9h53mvaScX8W8lZ8J3mnHcdAX8bRjDJeBUYO6OC+dlpqZpUhxaBC8gEpSb3XBB8mHe7830yfLd7xSeZ7N+IYfh+eYwMQInZfexdy3eXn6vTtwKUKCGIbleV/6MQEsHgHEY81ii0X+d9oCTaM1cWxQRQ9SF0FVVmwru5ZcRDv5Ykr12+iBFOPxkvNll55pTg4sAzg6fSBobeR6mmFBRcQTmPnwdIVjiXDRUPNcYPPdYSWz93a5BAuVItX2/kPZoh52XowBESPXs/poIQpP833kAgdP6/8Qbqf5WgEE3mU29TY1NVbUWRGCzsf8Asr7wjwNSKAvW9T1Zn6r1TwjXUQ1gD/txdeDqnrJRPnnbLniq7NHqwTdoRpy3FZI7sdrgdl45+jDjxnbRI86aK+7MTBEFE46Fd5BYVtDFtxtLAntz5ozJ+yQyMiLu0cjzD7sHvzEuW5ln96qcs0C/Rj7ETQg5cQkM6+HdoTa8/dPkNd3/WiVulri8331mvSEHZ/HATGqGHnh2eO5FZRld4+GrxpEkV14kR9VUUvzTHBVQhikntHYyYt0+eGORo/6EjpukFB/uzoiG+EdxPLcf2lTJmlJEBtZcZdYhm3Nb43XbaaylLVtS7hvy0XtftkGybdtbteySvI1UfqfKFoacarsoXm0WgEQVss8rcCcFUHpHCMg4WADe1+SKdef3Pb48WBgNWxg24k8iTGTKuoiU08TURXkNVkCFjO2vuOshjXQMDKR2Npt3X+HHpxY1gm+RKdftxbNXBPZ1PhXY7ImMhB/HIKQ/KBNDQNl1zMCDvuvWBIc94zdIgx4bxET0ZrB5Zb7aTh7GYy3Rz+2WmI9uxGEzidb360jennPV6Ei3GoxOIOMDUI6PrJ3D3hn/3utv3+wrzLMawYrbsvPPgDn3DVU/V5K3KN0hnMGUtPHedCkUkeEiMbH0VSQTUjzXd5v0II8hF9bXcAng7oLExetrKLuadoHfeRB3Dre+nxXJLj6oJWqPeiBZpNCGkbXs7Lj/i9Sr5HHhQnXwwmSA12ckY5fAGZwKTuZn+mjPmsQvTc+EXt1EN9peRm7e8HcAOPa+8IzvtkOdefWd5P6hh2HzsD76xtVeFXFq5Z2Jp40R+GAVs4f8CTxCRBGEdSi4FmZZQNMVIxTfbS1K45asCCRJ8FGWBf03zMjIVlAkqkE6/JaSeSFTj749yl3ngPzdPV4msaXIi8Bq/VuRYO0rXLAfP6LKHrnrMQhHAOAbjJqVNCNF3wLIDp2TjmWxpntku4Zhvfkw35oJlu52otF3pr8plT6j/9R2aU6l4392jHH6l/yfZAib9GipRMYN9Y1jS8NmY7WX6ef2WfT/6cdOxF3npR+bppkf3lWTfc21bcmxtQKlwgHw/HGaNi5lEmlgEuzKJBU+2I1+IYolRbOjtzaMWdPUV8qtBWw1OYVSP8OK/ToVBKzqMEn/m6VD1bDEL6TaXwxo0xlW5SSFkfx17wUXltYuFs9IsDJGIRHfKLRpAVnm9MoOQiNhqm2WqcwAkHpf8Gev0kgDAvuSVkq13iezRREcpI4Lh7zNh/kG+GI+zx99+fIuP9JdGNJRVNjNEp12UsOeZmpTP27DNrEjFuSqeAjZ9jMStEPOpsclz+kH7xDNH6NMiv1F1ezPft+nnYrWKYPyOCKP5cSo3OJr67Uk4Jov+HXbGoWfHdB9hHh+D1PHiMgUtLrlxYXXNIx1kfViBO/FMD+XgyvgQcsDcejFnnVHaKVzD/a96bO1NJDx+l/y99EwCANji9kbAnGOIjDFGWxJEwNPPmPxCPt3wxXj041PkrM/3rzHxo6O44uElnJX1VuyOo5aGC0z1lrEyFOjI7lC1GyNVt779DasHzphY+sItkiZJay12EcnEH/qctfWq/DsTBvF+CY/K+paVceuXaOEa2WQnaL9bYfhDRVJTuz9H9fg+3XXL3uUm4ZL4KYJLYO0jXivsjRGKdwY4j2uocHqGPt7yLAA+lnysRwFiggbu3Qk7z4ExMqNkaJQYDMizvvGt+J/EY7zVc/f222+3eq3Hx406/fu2GKqbhYlVNrSwGlZXkbVp+7K6GspefU8IlpaTid9rzWR/JLC8nMw78/IyHx90y8n7I4HS3B/vzrycvJypPYQ6cV93lnRZtwNmjj990h7fLAmgDtXoToC6xjjzsup2aMncPj6Yk9nC15aXIYEZ9seHA4ACeAAelvz3qB+6Ag4QoQQGAAAAAACwdM3ayp5hnd+ZFUDNaE0yfnkOl5fCclY5g3iH/UEyCUvtoel2Ynhnvt3CBw4O9MpkvA==',
    'bsm_panda_orbit': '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',
    'bsm_pingpong_fast': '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',
    'bsm_pingpong_hit': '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',
    'bsm_punch_heavy': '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',
    'bsm_punch_light': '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',
    'bsm_punch_ultra': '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',
    'bsm_shell_fire': 'eNqFWXk81N33/4x9S5MtayGDsWUYMrbsyyAMYxlNsmWXjNEqypA9NCZkz4QsGSEq8pR9DQ0hVLJmK1nKU/0+eJ7n+3xfvz++n9ed+zmf97nn3HvOPecur7H29rYDGIC/HumDeaG7by3+Y3jIEUjY+RB3X8IuADEq328RqQHZe9dDrHclgX9L7nJo2jn3uY1+/+u5wbivBglynXyDfZSsQ7zFA3zdHfZQcXNxFWUVZeUTykhxWYyXJ9HDN8hb3DgozDfkfFCgV1AofK975n0dkgaGDhBADwCkCIJyJlSCAAkqbGAjNC1q0Oe/JGRgeeimqIqlSzeMkCJRlG8Q6yJ743UKFtgVuKV/iY8Ur88mQYLpOKVFyeiAVCwKxHx3MajB35Uxygfk6rOJkaaVNbiiZjS2RUHMCQpi8+Kkgwb1WVHlKLCdlJqZTRQLal6U9FJBNv5mi3K9AIlJTTbx5ifljjdRnAaxWVHmatvCJG/9SwL7fUjpm6VEseh3CJJM9MERsKDq+Ujd+iXCJDkU21GSONKTH0gBgPxC2fhCWQ6ocDUH0AEAUD1bvvYLop2pop00UU62A87MoDMANrCdWXyRWfInszQp5zTYXpmNe6jQXb1XVPbEzQDAxpbL+AIf656cJwCw5WvEU53iqT7xc7HJbKSYcgYgEgCYwG6QhnbapmSjfnvsSF3g+L+KC8VLaE8c9CF00PdcKUusMqMQy948gMOIPBSv3BL5t5MjBdHchewVqKns6Xxn7iw0DSWWbVZ7Oe1efANqLpvQ1zmbjegDqcJsZ64ssN1cdku+M8c+JUO7/DpLbpe60LdwNvtQG0hJV1xOyUqqBSnmCt/kLAsaSJk1XMbcs6jd0/d3tdi6IJrNu0uVNDZQ7r1uBSnrtoXJbGjff7XbczJorx40JsntHZxtcM5H3OSQu7DKgv7WvDK7cFS2weLAvE8RWZMNln4Bg5bZdzgDoMcmEc2HMfu7co+ViBEM6YIX599Ey5WWFCaqdCs87tmrNJfKH3NrcSFaoIbyFS0Yu0C1YSf/FdRcVlSNA86/ohaDhlPJGI49/4mDYzFgEfJMsd1XCi/ODuGQK9l3p/ju1ACA9VfRgUNi/ylfRPsPwWx5wKI4pKI2ZGeMJXqNUIjOT8Jd3kbjt8InwLJNdHOieDn/V9k3HUx0cTDO9w2BtwkSelDzUmTo32aCEwoE85nuxZt5tZTFoFTvoIL1OtKaV8eWz3gIiR3gx9ueCLRV9xpSw9up47EOgY6UQJc64vhdr/Gt8Kl/FTzrnok8AKCZdgyeJglPm9ZIljLX8+mQA/RYdoMl/qNs8rRGmpR5Gsw3zfsypSQzayEzV+7hXhMAuttk94l/cCm+9FJ8yaXk+dg0n0xKSWmWfNeDpaeVn/9X4dwLcCkACJUyDZEyxUgZY0Biz7uRXLveFX2FkDIOUegeRO7bOMCrAzrUMfTGvycAALg6q/i6B0SteGB0jCLWTpGOMabbYf/XYzWEtOIFHcu+m7CvcYSeirvJ+vPldztki/JHTqFmi0Z6ZG9mz0ERHhntGIQhVxtFn0RmBp3GBNiCmYToQLSIhvSZL0oZ96HkxKhtKNPS+29s0bQHOC00tc7efzob/OySpeIsysSo9v4PaaAQwAr+OAtep/BD9PgA4AYXhgMeTXbvg8+lYLpQs6Lu8ajibI8+lGwOuQslk3OHB04FP+Fz2eQ+89nsO4PmsqDZzWBgNhvIIj2NAagM8D5Y1OoO0ooPZsVrbM2HH+E1pqcje5FqtvZYKz4ruj3WWcAKS4FZqVpZ8WHteI2x/Fg7ihW21qsfGThqj50QwNLrvFw2wx0pxAlVq9HdT5BLBD/xdYETd/9RhR2xx46rg1w121C8LdbLGdQchncewToOh4Ncup3VKD8WS8GO0r2wFKJrKHbCAT86gnUeDh8fjnYdDn9Z8vBpUFdlZVl1+U610s7T5c9k8yHL3QHRjWyxVo61gXbEQBde4xF+LJ1ibEcEtYS7Er1GR4wGiMbYdK/dLtO98Be9HJ+AIoHYsPCpUDz+LhHvdM5lK3qISMSne005ejlveeHbh4lTW5ZDdVYjdOIQljg1TJzJDBzfBsWIWEq0K9huJPrD5aCJw7m2WOIEGe8Kih0Ocj0x1hSk/SjQY1y3+tExLtOmKgX8uPrTJqsM4sS8iOGHEzHIoZpAUN9EKN71LnHC5/NTG3ss3tFrdAvruBkODuLDZviUIHZkC3R5DJ2S47YVTl3hTMfWRYMjmMsIxDtdn57/s0kllOgCytJ6miq1n10IjdEFc55FFMxuS1nG6JhyNuAjEyBIyja01I/liwKXAjgpBdMiSOpBwYUIGAN4aTQGkyAYlYKShhFOoWULqDZoiwLSsAGcFo3BBVTQs3AJaqRBnCy11gadUEoVdvFXM0nU78i+k4aSoZL3GD0ouZwocAkFFzqcArzVCSUDi0pGs0pQ09CWMKqgoRwtnewOMt7iAhpaMwiy1NY0dACM6uRiiaoTJCTvdi6z1zm1FoPxTydgQFVe3Gg5UBUajQAZoCpuAzSoyg4NjspdHk53QvvRQFUWiGEbTALIsEAjQFVBtJlhfR/FIh4PWVibgEdlRa2wIXy/c7qAR0XjbuewtjR00m7nSQ3gcniKNpOFK29ofesf2LCRRXhdWouzs2zYHVUDszNhpTHqNWhgqw06saIW55KIuvVX5/G1oCp/2ibIAFVZoNXqBP2T1TazcGUgw9+PNptFWEXMvrXzV3si6A/2gQNVzQ57gOclRm5weZAm3wDznmE375kk0AiWAv1YxFwRkg0xm02OR8yJF2EQs6IkjMqcODkNs0thOKhFaRj/AjIG41cB5j3Dbt6LIGECrGDawoAUDuBssGj3V21bJHY0TKFz3WgACWaW2B4CZl9g9z5CJE7stcES8fgtI1s1EAEDXGcfcd4MH7LfQ+qiXZFYRxCheE054fcQoougA30XCXQ5EeMyQpzYinZDaT4J+vx0deflF612AFhjYgXyGUQcTDXgwpwKe6MCD27g3OqbSURBwV2UCsWgwbVRMBg8ligXcPEJV/MAsWCssqWCW2QSeXefTN3bLHkM/uuA9v8rZmDbWgPYPvk2H07T0CuQkIdEgkqbBakZIVya7HC1RBRLAZkMesotEcFGLXqDs0gnQNHmpbVv3cuzo2ww6IpWYQ8wpoZx5bThLC0wbgX8y1FvRdG+im1OhL7GrRSMP2IYR1htvDvsXq429y4K+rKGz6OyYfP91VV4Hc6/V2dbnGRDo+MIa7sHvQTE1ruoNfCAeToRNXeEtPYHqxsAXIxiBIxuJqmWS+XwJ7Mc3rWWjR0Qh7qDE5wN5iFoNthaFLRHFobZw7gN2GCef2NUcuJ+O3YqOe0fDAyJ/H0Mg97D2HaphX8w+K5/9inYPxSVBEXL7lNkqAH8L4rH4G8s7R8Mg/kbA6fqL4qMMQePCqIaYKgK6ssIYQXc7rMfPhK5F7/gjs3X4mAXl6Pfg/AulWBDlJQaoOExCMMu8QdwOw6JaAlCvARDQauDRSu4rUKZADbQBcp6NsqMABc3VJdVX0YvuAY8Vhp4xpghFZhusaYDhxD8gJS07CcGvehW47FW5lCh9zeVVjShBtCb0JaPAIdZ8x/sJ7S/xMi8e8+UU4hh3bucgLN/EADamaGHBkRNYtpYTG+1s5qZ7e3lHUAzK9AswWBkhLyVWkD7Y+DDFwgPzz+3GCYmpr03wx69d8NhKrT6zw1nF/eYqf8mrqg41tcNOyYjpXpcZRSmoqr2pq+rt+ePuvpndfU3BYQgnh8+QjTUt0ypxwbW4VUsC4ImLGfirF66lyMzfN94rjyWmMtevVd6I856ymEiItSjjq3Hc0qLjhQpmv7dOOo/gjqSq/UonLj1ZrC++HjW+GQN62JliTIn8QEW+NFlLAjoMTZzAMqJRax65wTPnRNmJy/BqwZYHtSmZ2wuwnqRcvIXL29gWmdeNaEVXFVoct1eqZeaT52/Hfja2A4un9B2eCKn493vbJ0gqftx/QFrqw7fxNdyXUtFNTO+z/B8P1PCxRZf2KGurmw/ry5AuUnI7lzb4uP9tWmX1PZm2sHdQCTE68AS+RVd4rupx0Lx+1+pTmiCdm6/gL+Ol+d5ZTHYq+dqP/rp703cb7zrecZsXqtdcazUb8o/XCbtK7p8SfnwcfWb19LHv6XHjme08e4IpMYNOJv9pDBc36GrQuLPAm9H6Jb6JgePLZdH4yNzMxFDQl35LaHm3nd/T8wofvCrn44gxCDzmrZ7wihZA8E3I5deagqIbfMXWdUqXe0qlmM99b32R86z2isfZL7LEu8fFXKMCGgNfXyULGskwwG/in7Zw9C5zsxLL0dLrJoVyRsFL2ey/Mo3CbXDHCgY/RQ205UgYbgcqpGCEusOmQ1bU4aEdj715liVK/DpRZ6wujRlqL6S3C3EAbxT2xJDmt15UtGC7Au2fBuFbJKXM8HJ31i3bdJYWYKE+XndikfwMAMOQCSKS1x/dcHYW4qdXDnphDGYVBTflr6mNXyxst9UvX4l66rp0SlH55XjvmWcK27qO58Dn4Zo1+5MtfvmeUkePqHMfFoa25+38tS4yYGN1394uLVZu6kzfJCrled5PlaO99gf7zeUC5A7Bw+3DtQyb9FS/lwmvWXbeo/77X6Rw93x4+0qwnSdlJJEu4BqYoyam2SUis7P4dFAu6baToSkcFal8KiuYRBiyXPhcY3Kq5NTaiKmLBO3yr2J23cijsZsmmZpaI8HxwytMSqznT3IO4+/nc5oqB9xQKTAO8/qyaCVoN29h8smVmbaLq3qx64BfAzbkCqiqYgQT+n9Y18msUrtIlcYKeWS9YwmUkb4KyeMtAH9lCvc+bRffWZS5l8cf55P5mUOf2XS53GqeA0jr7XpB9F2zIAyXga0GbYZBItKKt/LTGrNXfLOWFlv+qV2QbT1O3uaGMTIEX3i7HvWEgZOTViVGwvf0+8eIwuX1vVRz7Dy1tEyKuQWC62Qrdy+6t6HwiKFid4+URAknvNixtijEL3KObsUcap05siqjFaBTE47xRi+NcW5HTt+JHObHLdT+fJ4oXIRg5RH+0f3IcF8oK3V8yXDoHgOc5W+Hk06IuFWQBI7jT9rsyusobVQ01nzNLbxBSr7thjwtYFozeNvdzbuMJfQkUkOQLzVHcIPNG9iCuP6qppPh0MPHTJr2qr47WF9YmYu6BR4GRzG+S9nlh7h/b0z7JGMCmokZiUt6EwkdpX2LSpf2YBAeiEA/tgG6skj6cbp538mx3IuV4w4207YD5+5YYwmhCyHbf14eOarBEppI76myKFfPP8JJ+ezAQ2awJN3JwKokkFCJtbxD1TPMSihcVX34sqgM4UFLeaY1o7lrtPn4l1Se5Jkeh9H9d2Z0X0l0HLWbEVG5ur5PMZXjalDr3QPum5hdBd85iiNn9T47GqNqo7qQYumAHWZHxVQo9RyDhOMzIO6O3fkDEo2AkWaJKMZpGzHkDWxEIYUDgUfqWC7kSO1/ep20tRudtPU6XnaGZ1Fpjn/2Vzeo+vXjoq/Ij52I43zOZaEtrQAS5+5b17OVgeUk+0iQ0XW6syH7O99T3tkL3b+vJFEjvOI0L3a8hmGGY/nj1EWfC5BctyMVSwAcDmXqfl9Aw9QxgnQm6+NSR66vdL2TKM3HkstO7c+KvJ7I+sljuwq4yJv4nsFruZKUnZOYSBFKPtN7dw9fyHk9yK9zPHRmUbN1McBNRD4VebII4wPikruSMr2H+rbiLV/tSKWjOtseLK2YOnEO601G95SfzviAcfVq88Xrx7t54NH0tmq1m7d9GO1LeM3hQeqF1h+fb5Zn8Ze3ft17ueiCGLd1GROr8I8+IhKhW/+S56yUnrM8ILzvSGX0p6KgM6T7VWbCgH0wKMEDRPFg5SAjrVIknc7zx/jbV/mas74awdI0jwuaWoFNZ38ZMdH5YCd7F/OC6Id4J4n76Q2MNur+dGYJ82QJznUj6ZUpb1K6OIAoKo5JHLHh86EtgxZGwwAlJU2GQ1988m4m/OtTB6iJTsyUZnx7FXtcq+utEZ9taZayYdTA3d+pg5xdcjdnY9uUE7ES7sm3zuqM/etJ8v2qHd17dL7FFqN1uZQVkdwd8JTk+7qMIl2B4lSWNHbnTWC3rAtBrb+0/vlztKvE84Kc0T6jZa6hELH298xrlVP6idluNm5/TTpdZvVGNIZJg7V736biXR7DpfH1ZO0qc9xrdWTRUrJM64DP4UbubQ2KNKQXxrlEZct1YVdffxokyOjDJjPyX06kjxC7NT6NMR9KRuHK07NX7b6L06rrtdMW0w+dJ3/EfTi6uPsywXd3EJiUld4+R+enum9NWFmLZnhZk793RQieH3bpuV0/o3T+A7+sKVTx66fe5H5slZ90SqA6efZmEs+O04L/e5Q3I/g02y2kumdHc9CRdgSSPObTQl17hYyHhWH8gbBs73kwFdoQvHM+qBQBNM0qnJtMLdc2/9tyBHYkkJWq/MC/+Ax9MfDTjJph76NBBfxhV88fUBX8FuERgB3UL7AVWagakCk0cyIkutr0acsqwMBzvj93nhxD2vlo+OoTucDfHrD0nPH4Fm+ZAdb+S0H5dGQX5zu589dvzij990p78Lxnpjq1uC1lae4z9LfBWqubFbFXex1uzX7WdJN3Tv9O/7eK4qW83MBC6+3NTNXrue0CWr18GVadLH7jMq91RGD38vIOWb55ydm19q5+ouPInxb1iXO6//Y2ah9fbL8wpk7Dnk6w96T/sfZq/K+SUAPZnY4ta9n/GwSn82BHlU0vn+GKTCQ/foJ5At2zKltCNN78JYRwHXWeDFTSE6ORYh8BHgvshGxE8bb9SIgjFp8UlJv2HAabaXls3Gl1HnBknaVmfJia6JvNtBY2lC18sBgwsG4vF9wv1Z5V22L4ucjl3LpZT3vP1iWLXDR6MxaWakf+wqHRaxxh6t8PxfweTHGB43PFb61Ro3FDY8TCt0nZ311RZiWn6YQPKIvsUuPH3dQ+q25vqX363iAyxPiWNSBrATR8kajAufyz1zfoj409a5clUenxB76cr5i/cKwuyfHohmnrmPiCwmV4qsP819ejCADqi6vRAFyjzK5SNZmuEdM/I2vR8oQF8pQ7kur5WFs9IPH963OOW6OkVEoSGjw8P0tSGi1EGf1cpFLgQSmh+2XreijQ/4R8RNNrbz04zrRsbzxbTvuYnFqBUVv75d2lBs+eCRqd398NMWdsdhCITNIlWp4OenSdRef6/1jm2RdTPxc/SPUs6tcqqjjGU/FPpfKEK94tg9SeHN61LGiKqeFik6cZ2uIRZWNovkRr8/8OVM1+gzyK0xhis96KReoGT/N34xboNIMhWE30hoV62+tLLlZ9mtETFsQLhWzyhf75HGsX3a++vlazXJ2R/jML79Pnbjyx48T5VpzvW+UGytcuRHlPKBq1CRi6y6mm/ZOaOBqMukuPO1KktQtFtWJ46nVmG8juUAFi1Ueb/zsybbirNXVpnzKvVrr+sia3unMT32i2xVTJX1rBqwqU72bfPD+w96dcDjnOQvzTyK4gbxpqSGLg9c0EPZx3+NZrodZHo+zWb9inQL8xqcDzbGRLJ4xblmvY5lnz8sB9p2/0wIGtT88T3g99uXsfdYI7aWvSbol8OHEOr53Nin89z4tKt5paTzl0h6B8GYUT9Z+uMhTFWfN5t0hAITnHuqmd6435PrRsmPXAiHIMU33O+PJn4IuW1FU/3DIfVvxRPaotJLK2lBxNipFvnRlDJ8rmOivk3RJR7z0MbHmtkCXG+Pq4f5QlcSeM6jHt2annyn0NVwOIJS040NYfnkFOMad0rUGJjfPMEQu+br7BNiyrH/m4JgRh9Qu4BU/vihfF8MFeXYnfc2h4vH4TdVAEZsG/YfJ+EpkTnN0vk2Fg6IjvRTX5XHc7EvoBCQlnPIiNe6CbLy7IqExbmNbX/cP3Jy93KJtjcZ3pSnXi+mymWNnRUvPzXTdUj559rmr/+y1DgVNn+MP53vvMQw/V7ZjiNHCZirmeTVVm3JWdCs+I4xVrY7f/GrxcJRHN+NJXrcwKRHGb0KST2eYxGZXhqh1sJydUALyvRXedAgiMtrLAftaFf1blFmOXELWdAid3xdehgtPS0uwV1J000v5OVB1Scwus1Kl9sFgjWvqQIPJ6+1Pkj6eAY8yw42lZnyE7zzUnZ8TPsDcz0LgRxBObkQoPenF5Vpy3x4icK9y384Ovhs+H3p4JrByXHFlPbMHM3AiqenrK4p5vt6idbvPi1mJ3poj91DRRSqza2XL3zQkP8ScqU4nTpRlhkxEUxdsixl/YZ8HbDR6McgpjwkD85mI+y/JzVWrI7COqbmxwdCVioaL2pv92AjEabkcqNOGaGmfRSqfQ3sXZanLLfXyGMRs3XigzEpoOHjmxXrw2gddpUWvw3mNSd8KFo5wF35ObUkuhcWgaibN2qZxy2YwfXlfY+Hq8/bFk0MidyZfUXVzkzc+fxVoVcrH/Va8cTtRSXz0DLORlVmepsJdcEs4YD9fVeMn0J+ouOwW1q3p9BHl3Ne9ndGm6/4OOEL5c7XkvLge5FFipw3UmY3Fpm09LG3K+46XeG4t7HEPa7azkfSYYW3bNYXGrQrjN/eN76ceP3GTyiwQ9sbix6jFcn7d7LHls1sYR4WUsu7TblPAqWzP2bswIFPv5VfpkNCjX75l9pKGIGtfelbX2yyDVZmeH29UaGTLyOwXFmQEOOcB3d0RuD5lUP/rD7rdnznrLlr+L/Qs+DuYBhwAuP8P96ZvCQ==',
    'bsm_shell_hit': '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',
    'bsm_shells_load': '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',
    'bsm_shield_break': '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',
    'bsm_shield_charge': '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',
    'bsm_shield_parry': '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',
    'bsm_shield_up': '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',
    'bsm_slime_grab': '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',
    'bsm_slime_nova': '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',
    'bsm_slime_whip': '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',
    'bsm_supermine_arm': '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',
    'bsm_supermine_boom': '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',
    'bsm_supermine_lock': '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',
}


def _ensure_audio_files() -> None:
    """Write embedded .ogg audio files into <mods>/audio if missing/stale."""
    if not _EMBEDDED_AUDIO:
        return
    try:
        user_dir = getattr(babase.app.env, 'python_directory_user', None)
        if not user_dir:
            return
        audio_dir = os.path.join(user_dir, 'audio')
        os.makedirs(audio_dir, exist_ok=True)
    except OSError:
        babase.print_exception('BSM: cannot prepare audio directory')
        return
    except Exception:
        babase.print_exception('BSM: unexpected audio init error')
        return

    stamp_path = os.path.join(audio_dir, '.bsm_audio_ver')
    stamp_ok = False
    try:
        if os.path.isfile(stamp_path):
            with open(stamp_path, 'r', encoding='utf-8') as sf:
                stamp_ok = sf.read().strip() == AUDIO_VERSION
    except OSError:
        stamp_ok = False

    all_ok = True
    wrote_any = False
    for name, blob in _EMBEDDED_AUDIO.items():
        path = os.path.join(audio_dir, f'{name}.ogg')
        tmp_path = f'{path}.tmp'
        try:
            # Skip base64/zlib decoding on normal startups when stamp matches
            # and a valid Ogg file is already present on disk.
            if (
                stamp_ok
                and os.path.isfile(path)
                and os.path.getsize(path) >= 27
            ):
                with open(path, 'rb') as existing:
                    if existing.read(4) == b'OggS':
                        continue
            raw = zlib.decompress(base64.b64decode(blob))
            if len(raw) < 4 or raw[:4] != b'OggS':
                print(f'BSM: embedded audio {name}.ogg has invalid header')
                all_ok = False
                continue
            if os.path.isfile(path) and os.path.getsize(path) == len(raw):
                with open(path, 'rb') as existing:
                    if existing.read() == raw:
                        continue
            with open(tmp_path, 'wb') as out:
                out.write(raw)
            os.replace(tmp_path, path)
            wrote_any = True
        except OSError:
            try:
                if os.path.isfile(tmp_path):
                    os.remove(tmp_path)
            except OSError:
                pass
            babase.print_exception(f'BSM: cannot write audio {name}.ogg')
            return
        except Exception:
            all_ok = False
            try:
                if os.path.isfile(tmp_path):
                    os.remove(tmp_path)
            except OSError:
                pass
            babase.print_exception(f'BSM: failed to extract audio {name}.ogg')

    if all_ok and (not stamp_ok or wrote_any):
        stamp_tmp = f'{stamp_path}.tmp'
        try:
            with open(stamp_tmp, 'w', encoding='utf-8') as sf:
                sf.write(AUDIO_VERSION)
            os.replace(stamp_tmp, stamp_path)
        except OSError:
            try:
                if os.path.isfile(stamp_tmp):
                    os.remove(stamp_tmp)
            except OSError:
                pass


def _safe_del(node: bs.Node | None) -> None:
    if node:
        try:
            node.delete()
        except Exception:
            pass

def _wcall(func: Any, spaz: Spaz) -> Any:
    """Timer callback that holds the spaz weakly (no ref cycles)."""
    ref = weakref.ref(spaz)

    def _call() -> None:
        obj = ref()
        if obj is not None:
            func(obj)

    return _call


def _get_sound(name: str) -> bs.Sound | None:
    """Load custom BSM .ogg sound (cached per activity) with classic fallback."""
    activity = bs.getactivity(doraise=False)
    if activity is not None:
        cache = activity.customdata.get('bsm_sounds')
        if cache is None:
            cache = {}
            activity.customdata['bsm_sounds'] = cache
        if name in cache:
            return cache[name]
    else:
        cache = None

    sound: bs.Sound | None = None
    if name.startswith('bsm_'):
        try:
            sound = bs.getsound(name)
        except Exception:
            sound = None
    if sound is None:
        fb = _CLASSIC_FALLBACK.get(name, name)
        try:
            sound = getattr(_classicassets.audio, fb).get()
        except Exception:
            sound = None
    if cache is not None and sound is not None:
        cache[name] = sound
    return sound


def _snd(name: str, volume: float = 1.0, pos: Sequence[float] | None = None):
    """Play a custom BSM sound or classic game sound."""
    sound = _get_sound(name)
    if sound is None:
        return
    if pos is None:
        sound.play(volume)
    else:
        sound.play(volume, position=pos)


def _seq(pos: Sequence[float] | None, *steps: tuple) -> None:
    """A layered sound cue: (delay, sound name, volume) steps."""
    for delay, name, volume in steps:
        if delay <= 0:
            _snd(name, volume, pos)
        else:
            bs.timer(delay, bs.CallStrict(_snd, name, volume, pos))


def _bright(color: Sequence[float], scale: float = 1.0) -> tuple:
    """Normalize a skin color so even dark skins glow visibly."""
    rgb = [max(0.0, float(c)) for c in color[:3]]
    peak = max(rgb)
    if peak < 0.05:
        return (scale, scale, scale)
    return tuple(c / peak * scale for c in rgb)


def _clamp_hdr(color: Sequence[float], max_peak: float = 1.0) -> tuple:
    """Keep caller color intact, scaling down only if peak exceeds max_peak."""
    rgb = [max(0.0, float(c)) for c in color[:3]]
    peak = max(rgb)
    if peak > max_peak and peak > 0.0:
        return tuple(c / peak * max_peak for c in rgb)
    return tuple(rgb)


def _heat_color(speed: float, peak: float = 0.96) -> tuple[float, float, float]:
    """Blackbody speed ramp for impact ping-pong: pale -> gold -> orange -> crimson."""
    frac = max(0.0, min(1.0, (speed - IMPACT_SPEED) / max(DEFLECT_MAX_SPEED - IMPACT_SPEED, 1.0)))
    if frac < 0.35:
        t = frac / 0.35
        rgb = (0.95, 0.92 - 0.16 * t, 0.82 - 0.54 * t)
    elif frac < 0.72:
        t = (frac - 0.35) / 0.37
        rgb = (1.0, 0.76 - 0.36 * t, 0.28 - 0.18 * t)
    else:
        t = (frac - 0.72) / 0.28
        rgb = (1.0, 0.40 - 0.24 * t, 0.10 + 0.04 * t)
    return _clamp_hdr((rgb[0] * peak, rgb[1] * peak, rgb[2] * peak), peak)


def _tint_nudge(tint_mult: Sequence[float], duration: float = 0.14) -> None:
    """Subtle non-destructive world-tint nudge (clamped 0.78..1.12)."""
    activity = bs.getactivity(doraise=False)
    if activity is None:
        return
    gs = _gstate(activity)
    if gs.get('nuke_active') or _IMPACT_FRAME_STATE['on']:
        return
    try:
        gnode = activity.globalsnode
        if gs.get('chroma_orig') is None:
            gs['chroma_orig'] = tuple(gnode.tint)
        orig = gs['chroma_orig']
        token = object()
        gs['chroma_token'] = token
        gnode.tint = tuple(
            orig[k] * max(0.78, min(1.12, float(tint_mult[k])))
            for k in range(3)
        )
        act_ref = weakref.ref(activity)

        def _restore() -> None:
            act = act_ref()
            if act is None:
                return
            gs2 = _gstate(act)
            if gs2.get('chroma_token') is not token:
                return
            saved_tint = gs2.get('chroma_orig')
            gs2['chroma_orig'] = None
            gs2['chroma_token'] = None
            if (saved_tint is not None and gnode
                    and not gs2.get('nuke_active')
                    and not _IMPACT_FRAME_STATE['on']):
                try:
                    gnode.tint = saved_tint
                except Exception:
                    pass

        bs.timer(duration, _restore)
    except Exception:
        pass


def _flash(
    pos: Sequence[float],
    color: Sequence[float],
    size: float,
    light_radius: float,
    intensity: float,
    duration: float = 0.22,
) -> None:
    """Crisp saturated flash + tight volumetric tint light (no white glare)."""
    size *= 0.72
    light_radius *= 0.78
    intensity = min(0.78, intensity * FLASH_STRENGTH)
    color = _clamp_hdr(color, 1.0)
    flash = bs.newnode(
        'flash', attrs={'position': pos, 'size': size, 'color': color}
    )
    bs.timer(0.07, bs.CallStrict(_safe_del, flash))
    light = bs.newnode(
        'light',
        attrs={
            'position': pos,
            'color': color,
            'radius': light_radius,
            'height_attenuated': False,
            'lights_volumes': True,
            'volume_intensity_scale': 0.34,
        },
    )
    bs.animate(light, 'intensity', {0: intensity, duration: 0.0})
    bs.timer(duration + 0.05, bs.CallStrict(_safe_del, light))


def _ring(
    pos: Sequence[float],
    color: Sequence[float],
    size: float,
    duration: float,
    owner: bs.Node | None = None,
    peak_opacity: float = 0.46,
    delay: float = 0.0,
    start_size: float = 0.22,
    beauty: bool = False,
    additive: bool = True,
) -> None:
    """A crisp expanding ring with controlled opacity (never washes out)."""
    vcol = _clamp_hdr(color, 1.0)
    ring = bs.newnode(
        'locator',
        owner=owner,
        attrs={
            'shape': 'circleOutline',
            'position': pos,
            'color': vcol,
            'opacity': 0.0 if delay > 0.0 else peak_opacity,
            'draw_beauty': beauty,
            'additive': additive,
        },
    )
    if delay > 0.0:
        bs.animate_array(
            ring, 'size', 1,
            {0.0: [start_size], delay: [start_size], delay + duration: [size]},
        )
        bs.animate(
            ring, 'opacity',
            {0.0: 0.0, delay: peak_opacity, delay + duration: 0.0},
        )
    else:
        bs.animate_array(ring, 'size', 1, {0.0: [start_size], duration: [size]})
        bs.animate(
            ring, 'opacity',
            {0.0: peak_opacity, duration * 0.6: peak_opacity * 0.65,
             duration: 0.0},
        )
    bs.timer(delay + duration + 0.05, bs.CallStrict(_safe_del, ring))


def _dark_ring(
    pos: Sequence[float],
    color: Sequence[float],
    size: float,
    duration: float,
    owner: bs.Node | None = None,
    peak_opacity: float = 0.66,
    delay: float = 0.0,
    start_size: float = 0.22,
) -> None:
    """Opaque graphic contrast ring (additive=False) — sharp silhouette, zero glare."""
    _ring(
        pos, color, size, duration, owner=owner,
        peak_opacity=peak_opacity, delay=delay, start_size=start_size,
        beauty=True, additive=False,
    )


def _popup_text(
    text: str, pos: Sequence[float], color: Sequence[float], big: bool = False
) -> None:
    """Floating text that pops up and rises, like damage counters."""
    txt = bs.newnode(
        'text',
        attrs={
            'text': text,
            'in_world': True,
            'h_align': 'center',
            'flatness': 1.0,
            'shadow': 1.0,
            'color': (color[0], color[1], color[2], 1.0),
            'scale': 0.0,
        },
    )
    comb = bs.newnode('combine', owner=txt, attrs={'size': 3})
    comb.connectattr('output', txt, 'position')
    bs.animate(comb, 'input0', {0: pos[0], 1.0: pos[0]})
    bs.animate(comb, 'input1', {0: pos[1] + 1.2, 1.0: pos[1] + 2.2})
    bs.animate(comb, 'input2', {0: pos[2], 1.0: pos[2]})
    peak = 0.022 if big else 0.016
    bs.animate(txt, 'scale', {0: 0.0, 0.1: peak * 1.4, 0.2: peak, 1.0: 0.0})
    bs.timer(1.05, bs.CallStrict(_safe_del, txt))


def _shake(intensity: float) -> None:
    bs.camerashake(intensity * FX_STRENGTH)


def _sparks(
    pos: Sequence[float],
    count: int,
    vel: Sequence[float] = (0.0, 4.0, 0.0),
    spread: float = 0.6,
    scale: float = 1.0,
) -> None:
    bs.emitfx(
        position=pos,
        velocity=vel,
        count=count,
        scale=scale,
        spread=spread,
        chunk_type='spark',
    )

# ---------------------------- State on the Spaz ---------------------------


_hinted_activities: weakref.WeakSet = weakref.WeakSet()


def _show_hint_once() -> None:
    """Tell players how to use the shield, once per game."""
    activity = bs.getactivity(doraise=False)
    if activity is None or activity in _hinted_activities:
        return
    if getattr(activity, '_bst_no_shield', False):
        return
    _hinted_activities.add(activity)
    bs.broadcastmessage(
        'ЩИТ: дважды нажми «Схватить» (или «Удержание») прямо перед ударом',
        color=(0.5, 0.9, 1.0),
    )


def _color(spaz: Spaz) -> tuple:
    try:
        return _bright(spaz.node.color, 1.0)
    except Exception:
        return (1.0, 1.0, 1.0)


def _can_shield(spaz: Spaz) -> bool:
    if PLAYERS_ONLY and not isinstance(spaz, PlayerSpaz):
        return False
    activity = bs.getactivity(doraise=False)
    if activity is not None and getattr(activity, '_bst_no_shield', False):
        return False
    if getattr(spaz, '_bst_qte', None) is not None:
        return False
    node = spaz.node
    return bool(
        node
        and not spaz._dead  # pylint: disable=protected-access
        and not spaz.frozen
        and node.knockout <= 0.0
        and not getattr(spaz, '_ab_active', True)
        and bs.time() >= spaz._ab_ready_time
    )


# --------------------------------- Shield ---------------------------------


def _activate_shield(spaz: Spaz) -> None:
    node = spaz.node
    col = _color(spaz)
    hot = _bright(col, 1.2)
    pos = node.position_center

    spaz._ab_active = True
    spaz._ab_absorbed = 0.0
    spaz._ab_last_absorb_time = -1.0
    spaz._ab_shield_start = bs.time()
    spaz._ab_shield_end = bs.time() + SHIELD_TIME

    # Crisp saturated shield bubble in fighter's skin color.
    scol = _clamp_hdr(_bright(col, 0.96), 1.0)
    shield = bs.newnode(
        'shield', owner=node, attrs={'color': scol, 'radius': 0.2, 'hurt': 0.15}
    )
    node.connectattr('position_center', shield, 'position')
    bs.animate(
        shield,
        'radius',
        {0: 0.2, 0.05: 1.62, 0.1: 1.36, SHIELD_TIME: 1.4},
    )
    spaz._ab_shield_node = shield

    _flash(pos, scol, 0.65, 0.85, 0.95, duration=SHIELD_TIME)
    _dark_ring(node.position, tuple(c * 0.45 for c in scol), 3.1, 0.28, owner=node, peak_opacity=0.58)
    _ring(node.position, scol, 2.8, 0.26, owner=node, peak_opacity=0.45)
    _sparks(pos, 12, spread=0.42, scale=0.58)
    _snd('bsm_shield_up', 0.95, pos)

    spaz._ab_shield_timer = bs.Timer(
        SHIELD_TIME, _wcall(_end_shield, spaz)
    )


def _extend_shield(spaz: Spaz) -> None:
    """Keep the shield up briefly after each parry so chains soak cleanly."""
    now = bs.time()
    new_end = min(
        spaz._ab_shield_start + SHIELD_MAX_TIME,
        max(spaz._ab_shield_end, now + ABSORB_GRACE),
    )
    if new_end > spaz._ab_shield_end:
        spaz._ab_shield_end = new_end
        spaz._ab_shield_timer = bs.Timer(
            new_end - now, _wcall(_end_shield, spaz)
        )


def _end_shield(spaz: Spaz) -> None:
    spaz._ab_shield_timer = None
    if not spaz._ab_active:
        return
    spaz._ab_active = False
    spaz._ab_ready_time = bs.time() + COOLDOWN
    shield = spaz._ab_shield_node
    spaz._ab_shield_node = None
    if shield:
        bs.animate(shield, 'radius', {0: shield.radius, 0.1: 0.0})
        bs.timer(0.11, bs.CallStrict(_safe_del, shield))
    node = spaz.node
    if not node or spaz._dead:  # pylint: disable=protected-access
        return

    if spaz._ab_absorbed > 0:
        # One total for the whole shield (per-hit numbers overlapped).
        pos = node.position
        _popup_text(
            f'+{int(spaz._ab_absorbed / 10)}%',
            (pos[0], pos[1] + 0.5, pos[2]),
            _color(spaz),
            big=True,
        )
        _add_charge(spaz, spaz._ab_absorbed)
    else:
        # Miss: shield fizzles quietly.
        _snd('shield_down', 0.35, node.position)


def _break_shield(spaz: Spaz) -> None:
    """Unparriable attack (homing impact bomb) shatters an active shield."""
    spaz._ab_active = False
    spaz._ab_absorbed = 0.0
    spaz._ab_shield_timer = None
    spaz._ab_ready_time = bs.time() + COOLDOWN
    shield = spaz._ab_shield_node
    spaz._ab_shield_node = None
    if shield:
        bs.animate(shield, 'radius', {0: shield.radius, 0.06: 1.9, 0.12: 0.0})
        bs.timer(0.13, bs.CallStrict(_safe_del, shield))
    node = spaz.node
    if not node:
        return
    col = _color(spaz)
    shard_col = (0.95, 0.24, 0.16)
    dark_col = (0.48, 0.10, 0.08)
    pos = node.position_center
    _flash(pos, shard_col, 0.72, 1.0, 1.1, 0.22)
    _dark_ring(node.position, dark_col, 3.8, 0.30, owner=node, peak_opacity=0.72)
    _ring(node.position, shard_col, 3.2, 0.24, owner=node, peak_opacity=0.50)
    _tint_nudge((1.10, 0.88, 0.88), 0.14)
    # Jagged cracked ring splitting apart around the shattered shield.
    crack = bs.newnode(
        'locator',
        owner=node,
        attrs={
            'shape': 'circleOutline',
            'position': node.position,
            'color': shard_col,
            'opacity': 0.82,
            'draw_beauty': True,
            'additive': False,
        },
    )
    node.connectattr('position', crack, 'position')
    bs.animate_array(
        crack,
        'size',
        1,
        {0: [1.2], 0.05: [1.75], 0.10: [1.45], 0.16: [2.2], 0.24: [2.6]},
    )
    bs.animate(crack, 'opacity', {0: 0.82, 0.16: 0.50, 0.24: 0.0})
    bs.timer(0.27, bs.CallStrict(_safe_del, crack))
    # Sharp armor shards exploding radially outward (glass + metal + sparks).
    for i in range(16):
        ang = 2.0 * math.pi * i / 16.0 + random.uniform(-0.1, 0.1)
        spd = 6.8 + (1.4 if i % 2 == 0 else -0.7)
        bs.emitfx(
            position=pos,
            velocity=(math.cos(ang) * spd, 2.4 + (0.8 if i % 2 else 0.0),
                      math.sin(ang) * spd),
            count=2,
            scale=0.72,
            spread=0.14,
            chunk_type=('ice', 'metal', 'spark')[i % 3],
        )
    _sparks(pos, 16, spread=0.7, scale=0.78)
    _snd('bsm_shield_break', 1.0, pos)
    _popup_text('НЕ СПАРИРОВАТЬ!', node.position, (1.0, 0.30, 0.20))


def _calc_damage(spaz: Spaz, msg: bs.HitMessage) -> float:
    """How much a hit would hurt, without applying it (as Spaz shields do)."""
    if msg.flat_damage is not None:
        return float(msg.flat_damage * spaz.impact_scale)
    fdir = msg.force_direction
    if fdir is None:
        fdir = (0.0, 0.0, 0.0)
    spaz.node.handlemessage(
        'impulse',
        msg.pos[0],
        msg.pos[1],
        msg.pos[2],
        msg.velocity[0],
        msg.velocity[1],
        msg.velocity[2],
        msg.magnitude * spaz.impact_scale,
        msg.velocity_magnitude * spaz.impact_scale,
        msg.radius,
        1,
        fdir[0],
        fdir[1],
        fdir[2],
    )
    return max(0.0, float(_DAMAGE_SCALE * spaz.node.damage))


def _apply_impulse(spaz: Spaz, msg: bs.HitMessage,
                   scale: float = 1.0) -> None:
    """Apply a hit's physical push (used when its damage goes in flat)."""
    fdir = msg.force_direction
    if fdir is None:
        fdir = (0.0, 0.0, 0.0)
    spaz.node.handlemessage(
        'impulse',
        msg.pos[0],
        msg.pos[1],
        msg.pos[2],
        msg.velocity[0],
        msg.velocity[1],
        msg.velocity[2],
        msg.magnitude * spaz.impact_scale * scale,
        msg.velocity_magnitude * spaz.impact_scale * scale,
        msg.radius,
        0,
        fdir[0],
        fdir[1],
        fdir[2],
    )


def _absorb_hit(spaz: Spaz, msg: bs.HitMessage) -> None:
    """Eat a hit completely and remember how much it would have hurt."""
    node = spaz.node
    damage = _calc_damage(spaz, msg)
    if damage <= 0.0:
        return
    if msg.hit_type == 'explosion':
        damage *= EXPLOSION_ABSORB_MULT
    first = spaz._ab_absorbed <= 0
    spaz._ab_absorbed += damage

    # Keep the shield up a bit after every hit so a chain of blasts from
    # several bombs is soaked up completely.
    now = bs.time()
    _extend_shield(spaz)

    # Hits landing in the same moment (one blast touching several body
    # parts, several bombs at once) count as one hit: effects play once.
    if now - spaz._ab_last_absorb_time < 0.05:
        return
    spaz._ab_last_absorb_time = now

    col = _color(spaz)
    hot = _bright(col, 1.2)
    hitpos = msg.pos if msg.hit_type == 'punch' else node.position_center

    shield = spaz._ab_shield_node
    if shield:
        bs.animate(shield, 'radius', {0: 1.78, 0.08: 1.38})
        try:
            bs.animate(shield, 'hurt', {0: 0.82, 0.16: 0.12})
        except Exception:
            pass

    scol = _clamp_hdr(_bright(col, 0.98), 1.0)
    _flash(hitpos, scol, 0.50 + min(0.55, damage / 1100.0), 1.05, 1.15, 0.22)
    _dark_ring(node.position, tuple(c * 0.42 for c in scol), 3.7, 0.30, owner=node, peak_opacity=0.62)
    _ring(node.position, scol, 3.3, 0.26, owner=node, peak_opacity=0.46)
    # Rebound sparks directed back along the incoming hit normal.
    if msg.force_direction is not None:
        rdir = (-msg.force_direction[0], max(0.25, -msg.force_direction[1]),
                -msg.force_direction[2])
        bs.emitfx(position=hitpos, velocity=tuple(c * 6.5 for c in rdir),
                  count=min(30, 12 + int(damage * 0.025)), scale=0.78,
                  spread=0.45, chunk_type='spark')
    else:
        _sparks(hitpos, min(32, 12 + int(damage * 0.025)), spread=0.75, scale=0.82)
    bs.emitfx(position=hitpos, emit_type='distortion', spread=0.75 * FX_STRENGTH)
    _shake(0.65)
    _snd('bsm_shield_parry', 1.0 if first else 0.72, hitpos)
    if first:
        _popup_text('БЛОК!', node.position, scol, big=True)


# --------------------------------- Charge ---------------------------------


def _add_charge(spaz: Spaz, amount: float) -> None:
    spaz._ab_stored = min(MAX_STORED, spaz._ab_stored + amount)
    node = spaz.node
    col = _color(spaz)
    _snd('bsm_shield_charge', 0.9, node.position)
    _flash(node.position_center, _clamp_hdr(_bright(col, 0.95), 1.0), 0.72, 0.95, 0.95, 0.28)
    _dark_ring(node.position, tuple(c * 0.42 for c in _clamp_hdr(col, 1.0)), 3.2, 0.30, peak_opacity=0.60)
    _ring(node.position, _clamp_hdr(col, 1.0), 2.8, 0.26, peak_opacity=0.42)
    _start_glow(spaz)
    spaz._ab_charge_timer = bs.Timer(
        CHARGE_TIME, _wcall(_charge_expired, spaz)
    )


def _start_glow(spaz: Spaz) -> None:
    """Clean, readable fighter-color charge aura (tier-encoded satellites)."""
    node = spaz.node
    col = _clamp_hdr(_bright(_color(spaz), 0.95), 1.0)
    dark_col = tuple(c * 0.40 for c in col)
    stored = float(spaz._ab_stored)
    level = min(3.0, stored / 1000.0)
    is_300 = stored >= MAX_CHARGE_TRIGGER
    _stop_glow(spaz)

    light = bs.newnode(
        'light',
        owner=node,
        attrs={
            'color': col,
            'radius': 0.22 + 0.06 * min(level, 2.0),
            'height_attenuated': False,
            'lights_volumes': True,
            'volume_intensity_scale': 0.35,
        },
    )
    node.connectattr('position_center', light, 'position')
    lo = 0.14 + 0.04 * min(level, 2.0)
    hi = 0.26 + 0.06 * min(level, 2.0)
    bs.animate(light, 'intensity', {0: lo, 0.32: hi, 0.64: lo}, loop=True)

    # Crisp dark-inked floor ring + subtle gold rim at 300%.
    halo = bs.newnode(
        'locator',
        owner=node,
        attrs={
            'shape': 'circleOutline',
            'color': (0.98, 0.78, 0.24) if is_300 else col,
            'opacity': 0.56 if is_300 else 0.40,
            'draw_beauty': True,
            'additive': False,
        },
    )
    node.connectattr('position', halo, 'position')
    bs.animate_array(
        halo, 'size', 1,
        {0: [0.95 + 0.12 * min(level, 2.0)], 0.35: [1.22 + 0.15 * min(level, 2.0)],
         0.70: [0.95 + 0.12 * min(level, 2.0)]},
        loop=True,
    )
    halo_fill = bs.newnode(
        'locator',
        owner=node,
        attrs={
            'shape': 'circle',
            'color': dark_col,
            'opacity': 0.24 if is_300 else 0.15,
            'draw_beauty': False,
            'additive': False,
        },
    )
    node.connectattr('position', halo_fill, 'position')
    bs.animate_array(
        halo_fill, 'size', 1, {0: [0.85], 0.35: [1.05], 0.70: [0.85]}, loop=True
    )

    # Belt satellites: dim dot (<100%), 1 (100%), 2 (200%), 3 gold-rimmed (300%).
    if is_300:
        sat_count, sat_size, sat_op = 3, 0.28, 0.85
    elif stored >= 2000.0:
        sat_count, sat_size, sat_op = 2, 0.25, 0.78
    elif stored >= 1000.0:
        sat_count, sat_size, sat_op = 1, 0.24, 0.75
    else:
        sat_count, sat_size, sat_op = 1, 0.16, 0.48
    cpos = node.position_center
    sats: list[bs.Node] = []
    phase0 = float(getattr(spaz, '_ab_sat_phase', 0.0))
    for i in range(sat_count):
        ang = phase0 + 2.0 * math.pi * i / sat_count
        sat_col = (0.98, 0.78, 0.24) if (is_300 and i == 0) else col
        sat = bs.newnode(
            'locator',
            owner=node,
            attrs={
                'shape': 'circle',
                'position': (cpos[0] + math.cos(ang) * 0.88, cpos[1],
                             cpos[2] + math.sin(ang) * 0.88),
                'color': sat_col,
                'opacity': sat_op,
                'size': [sat_size],
                'draw_beauty': True,
                'additive': False,
            },
        )
        sats.append(sat)
    spaz._ab_satellites = sats
    spaz._ab_glow_tick_i = 0

    mnode = bs.newnode(
        'math',
        owner=node,
        attrs={'input1': (0, 1.48, 0), 'operation': 'add'},
    )
    node.connectattr('torso_position', mnode, 'input2')
    text = bs.newnode(
        'text',
        owner=node,
        attrs={
            'text': f'+{int(stored / 10)}%',
            'in_world': True,
            'h_align': 'center',
            'shadow': 1.0,
            'flatness': 1.0,
            'color': ((0.98, 0.80, 0.28, 1.0) if is_300
                      else (col[0], col[1], col[2], 1.0)),
            'scale': 0.0,
        },
    )
    mnode.connectattr('output', text, 'position')
    bs.animate(text, 'scale', {0: 0.0, 0.12: 0.017, 0.25: 0.012})

    spaz._ab_glow_nodes = [light, halo, halo_fill, mnode, text]
    spaz._ab_glow_timer = bs.Timer(
        0.05, _wcall(_glow_tick, spaz), repeat=True
    )


def _glow_tick(spaz: Spaz) -> None:
    node = spaz.node
    if not node:
        return
    pos = node.position_center
    is_300 = float(getattr(spaz, '_ab_stored', 0.0)) >= MAX_CHARGE_TRIGGER
    sats = getattr(spaz, '_ab_satellites', ())
    if sats:
        phase = float(getattr(spaz, '_ab_sat_phase', 0.0)) + (0.22 if is_300 else 0.18)
        spaz._ab_sat_phase = phase
        n_sats = len(sats)
        for i, sat in enumerate(sats):
            if sat:
                ang = phase + 2.0 * math.pi * i / n_sats
                sat.position = (
                    pos[0] + math.cos(ang) * 0.88,
                    pos[1] + 0.08 * math.sin(phase * 1.6 + i),
                    pos[2] + math.sin(ang) * 0.88,
                )
    tick_i = int(getattr(spaz, '_ab_glow_tick_i', 0)) + 1
    spaz._ab_glow_tick_i = tick_i
    if tick_i % 2 == 0:
        _sparks(
            (
                pos[0] + random.uniform(-0.32, 0.32),
                pos[1] + random.uniform(-0.3, 0.4),
                pos[2] + random.uniform(-0.32, 0.32),
            ),
            3 if is_300 else 2,
            vel=(0.0, 2.5 if is_300 else 2.0, 0.0),
            spread=0.16,
            scale=0.58 if is_300 else 0.5,
        )
    if is_300 and tick_i % 8 == 0:
        bs.emitfx(position=pos, count=1, emit_type='tendrils',
                  tendril_type='thin_smoke')


def _stop_glow(spaz: Spaz) -> None:
    for gnode in spaz._ab_glow_nodes:
        _safe_del(gnode)
    spaz._ab_glow_nodes = []
    for sat in getattr(spaz, '_ab_satellites', ()):
        _safe_del(sat)
    spaz._ab_satellites = []
    spaz._ab_glow_timer = None


def _take_charge(spaz: Spaz) -> float:
    amount = spaz._ab_stored * RELEASE_MULT
    spaz._ab_stored = 0.0
    spaz._ab_charge_timer = None
    _stop_glow(spaz)
    return amount


def _charge_expired(spaz: Spaz) -> None:
    if spaz._ab_stored <= 0:
        return
    _take_charge(spaz)
    node = spaz.node
    if node:
        _snd('shield_down', 0.8, node.position)
        _sparks(node.position_center, 20, spread=0.5, scale=0.7)


def _clear_all(spaz: Spaz) -> None:
    spaz._ab_stored = 0.0
    spaz._ab_absorbed = 0.0
    spaz._ab_charge_timer = None
    spaz._ab_shield_timer = None
    spaz._ab_active = False
    shield = spaz._ab_shield_node
    spaz._ab_shield_node = None
    _safe_del(shield)
    _stop_glow(spaz)
    if spaz.node:
        _blast_bonus.pop(spaz.node, None)
    for k in list(_blast_bonus):
        if not k:
            _blast_bonus.pop(k, None)


# --------------------------- Releasing the charge -------------------------


def _knock(target: bs.Node, pos: Sequence[float], fdir: Sequence[float],
           power: float) -> None:
    """Shove a node; power ~ amount of damage released."""
    if target.getnodetype() not in ('spaz', 'prop', 'bomb'):
        return
    k = max(0.4, min(2.5, power / 600.0))
    target.handlemessage(
        'impulse',
        pos[0],
        pos[1],
        pos[2],
        0.0,
        0.0,
        0.0,
        700.0 * k,
        60.0 * k,
        0.0,
        0,
        fdir[0],
        fdir[1] + 0.3,
        fdir[2],
    )


def _merge_bonus(victim: Spaz, msg: bs.HitMessage, bonus: float,
                 pos: Sequence[float], fdir: Sequence[float],
                 bypass_parry: bool = False) -> bool:
    """Fold released charge into an incoming hit so it lands as one hit."""
    if not victim.node or getattr(victim.node, 'invincible', False):
        return False
    parried = not bypass_parry and getattr(victim, '_ab_active', False)
    shielded = victim.shield is not None or parried
    total = _calc_damage(victim, msg) + bonus
    if not shielded:
        # Flat damage skips the hit's own push, so apply it ourselves.
        if msg.hit_type == 'punch':
            # A charged punch shoves a bit harder than a normal one.
            _apply_impulse(victim, msg, PUNCH_KNOCKBACK)
        else:
            _apply_impulse(victim, msg)
            _knock(victim.node, pos, fdir, bonus)
    msg.flat_damage = total / max(victim.impact_scale, 0.01)
    return True


# Short-lived effect timers (nothing else in the game holds on to them).
_FX_TIMERS: set = set()


def _victim_trail(victim: bs.Node, duration: float, many: float,
                  color: Sequence[float] = (0.95, 0.72, 0.32)) -> None:
    """Clean kinetic comet tail colored by the attacker (no strobe)."""
    state = {'time': 0.0}
    holder: list = []
    act = bs.getactivity(doraise=False)
    act_ref = weakref.ref(act) if act is not None else None
    tlight = None
    try:
        tlight = bs.newnode(
            'light',
            owner=victim,
            attrs={
                'color': _clamp_hdr(color, 1.0),
                'radius': 0.42,
                'intensity': 0.36,
                'height_attenuated': False,
                'lights_volumes': True,
                'volume_intensity_scale': 0.45,
            },
        )
        victim.connectattr('position_center', tlight, 'position')
    except Exception:
        tlight = None

    def _tick() -> None:
        stopping = False
        try:
            state['time'] += 0.03
            cur = bs.getactivity(doraise=False)
            if (
                not victim
                or state['time'] > duration
                or (act_ref is not None and cur is not act_ref())
            ):
                stopping = True
                return
            pos = victim.position_center
            bs.emitfx(position=pos, velocity=(0.0, 0.5, 0.0),
                      count=max(2, int(4 * many)), scale=0.68, spread=0.16,
                      chunk_type='spark')
            bs.emitfx(position=pos, velocity=(0.0, 0.3, 0.0), count=1,
                      scale=0.75, spread=0.12, chunk_type='sweat')
            if int(state['time'] / 0.03) % 2 == 0:
                bs.emitfx(position=pos, count=1, emit_type='tendrils',
                          tendril_type='thin_smoke')
        except Exception:
            stopping = True
        finally:
            if stopping:
                _safe_del(tlight)
                if holder:
                    _FX_TIMERS.discard(holder[0])

    holder.append(bs.Timer(0.03, _tick, repeat=True))
    _FX_TIMERS.add(holder[0])


_IMPACT_FRAME_STATE: dict[str, Any] = {
    'on': False,
    'act_ref': None,
    'token': None,
}


def _gstate(activity: Any = None) -> dict[str, Any]:
    """Per-activity globals state (never store custom attrs on bs.Node)."""
    if activity is None:
        activity = bs.getactivity(doraise=False)
    if activity is None:
        return {
            'nuke_count': 0, 'nuke_active': False, 'nuke_saved': None,
            'if_orig': None, 'panda_v_count': 0, 'panda_orig_v': None,
        }
    return activity.customdata.setdefault(
        'bsm_globals_state',
        {
            'nuke_count': 0, 'nuke_active': False, 'nuke_saved': None,
            'if_orig': None, 'panda_v_count': 0, 'panda_orig_v': None,
        },
    )


def _attach_fly_pass_mat(bomb: Bomb) -> None:
    """Let small homing bombs pass right through BSM Mega Sky obstacles."""
    try:
        activity = bs.getactivity(doraise=False)
        pass_mat = (activity.customdata.get('bsm_fly_pass_mat')
                    if activity is not None else None)
        if pass_mat is not None and bomb.node:
            bomb._add_material(pass_mat)  # pylint: disable=protected-access
    except Exception:
        pass


def _impact_frame(duration: float) -> None:
    """Anime-style impact frame: cool-desaturated tint + tightened vignette."""
    activity = bs.getactivity(doraise=False)
    if activity is None:
        return
    prev_ref = _IMPACT_FRAME_STATE['act_ref']
    if (
        _IMPACT_FRAME_STATE['on']
        and prev_ref is not None
        and prev_ref() is activity
    ):
        return  # One at a time, so the original tint & vignette are restored.
    try:
        gnode = activity.globalsnode
        gs = _gstate(activity)
        if gs['nuke_active']:
            return
        ch_orig = gs.get('chroma_orig')
        if ch_orig is not None:
            gnode.tint = ch_orig
            gs['chroma_orig'] = None
            gs['chroma_token'] = None
        orig_tint = tuple(gnode.tint)
        panda_v = gs['panda_orig_v']
        if panda_v is not None:
            orig_vo, orig_vi = panda_v
        else:
            orig_vo = tuple(gnode.vignette_outer)
            orig_vi = tuple(gnode.vignette_inner)
        original = (orig_tint, orig_vo, orig_vi)
        gs['if_orig'] = original
        gnode.tint = (
            orig_tint[0] * 0.52,
            orig_tint[1] * 0.56,
            orig_tint[2] * 0.66,
        )
        gnode.vignette_outer = (
            orig_vo[0] * 0.62,
            orig_vo[1] * 0.68,
            orig_vo[2] * 0.80,
        )
        gnode.vignette_inner = (
            orig_vi[0] * 0.82,
            orig_vi[1] * 0.84,
            orig_vi[2] * 0.90,
        )
    except Exception:
        return
    token = object()
    act_ref = weakref.ref(activity)
    _IMPACT_FRAME_STATE['on'] = True
    _IMPACT_FRAME_STATE['act_ref'] = act_ref
    _IMPACT_FRAME_STATE['token'] = token

    def _restore() -> None:
        if _IMPACT_FRAME_STATE.get('token') is not token:
            return
        _IMPACT_FRAME_STATE['on'] = False
        _IMPACT_FRAME_STATE['act_ref'] = None
        _IMPACT_FRAME_STATE['token'] = None
        act = act_ref()
        if act is None:
            return
        try:
            gs2 = _gstate(act)
            if gs2['if_orig'] == original:
                gs2['if_orig'] = None
            if gnode and not gs2['nuke_active']:
                gnode.tint = original[0]
                if gs2['panda_v_count'] <= 0:
                    gnode.vignette_outer = original[1]
                    gnode.vignette_inner = original[2]
        except Exception:
            pass

    bs.timer(duration, _restore)


def _release_punch_fx(spaz: Spaz, amount: float,
                      victim: bs.Node | None) -> None:
    """Charged punch: sparks shot clean through the target and a shock wave
    around the punch line. Everything grows with the charge (1000 = 100%):
    more and farther sparks, more rings, a scorch mark and flying rocks
    from 100%, a second giant wave from 200%."""
    node = spaz.node
    if not node:
        return
    col = _color(spaz)
    ppos = node.punch_position
    pdir = node.punch_velocity
    dlen = math.sqrt(sum(c * c for c in pdir))
    fwd = tuple(c / dlen for c in pdir) if dlen > 0.01 else (1.0, 0.0, 0.0)
    level = max(0.15, min(3.0, amount / 1000.0))  # 1.0 = 100% charge.
    power = 0.5 + 0.5 * level
    many = 0.5 + 0.5 * level  # Particle counts.
    center = victim.position_center if victim else ppos
    fx, fy, fz = fwd
    fast = PUNCH_SPARK_SPEED * (0.7 + 0.3 * min(level, 2.0))

    # Tight colored glint right at impact (never blinds the screen).
    scol = _clamp_hdr(_bright(col, 0.96), 1.0)
    dark_scol = tuple(c * 0.42 for c in scol)
    _flash(center, scol, 0.42 + 0.24 * level, 0.85 + 0.35 * level,
           0.95 + 0.25 * level, 0.18)

    # Shock bubbles chasing the fist forward: the "barrier" breaking.
    bubbles = 2 + int(min(level, 2.0))
    for i in range(bubbles):
        step = 0.3 + 0.3 * i
        bs.timer(
            0.025 * i,
            bs.CallStrict(
                bs.emitfx,
                position=(ppos[0] + fx * step, ppos[1] + fy * step,
                          ppos[2] + fz * step),
                emit_type='distortion',
                spread=(0.6 + 0.4 * i) * FX_STRENGTH * power,
            ),
        )
    # Vapor cone thrown far forward.
    bs.emitfx(position=ppos,
              velocity=(fx * 9.0 * fast, fy * 9.0 * fast + 1.0,
                        fz * 9.0 * fast),
              count=int(60 * many), scale=0.7, spread=0.3,
              chunk_type='sweat')
    bs.emitfx(position=ppos, velocity=(fx * 4.0, fy * 4.0, fz * 4.0),
              count=1 + int(2 * level), emit_type='tendrils',
              tendril_type='thin_smoke')
    # Long streaks of sparks ahead of the punch.
    bs.emitfx(position=ppos,
              velocity=(fx * 14.0 * fast, fy * 14.0 * fast + 1.0,
                        fz * 14.0 * fast),
              count=int(75 * many), scale=0.9, spread=0.1,
              chunk_type='spark')
    _sparks(ppos, int(40 * many),
            vel=(fx * 4.0 * fast, 3.0, fz * 4.0 * fast), spread=0.4,
            scale=0.8)
    # Burst at the fist...
    _sparks(ppos, min(200, int((50 + amount * 0.075) * many)),
            vel=(fx * 3.0 * fast, fy * 3.0 * fast + 2.0, fz * 3.0 * fast),
            spread=0.4, scale=1.2)
    # ...and far out of the target's back.
    exit_pos = (center[0] + fx * 0.5, center[1] + fy * 0.5,
                center[2] + fz * 0.5)
    bs.emitfx(position=exit_pos,
              velocity=(fx * 12.0 * fast, fy * 12.0 * fast + 1.5,
                        fz * 12.0 * fast),
              count=min(180, int((40 + amount * 0.05) * many)), scale=1.0,
              spread=0.12, chunk_type='spark')
    bs.emitfx(position=exit_pos,
              velocity=(fx * 6.0 * fast, fy * 6.0 * fast + 2.0,
                        fz * 6.0 * fast),
              count=min(110, int((20 + amount * 0.04) * many)), scale=0.8,
              spread=0.2, chunk_type='sweat')

    # Shock wave around the punch line (perpendicular to it).
    up = (0.0, 1.0, 0.0)
    side = (fwd[1] * up[2] - fwd[2] * up[1], fwd[2] * up[0] - fwd[0] * up[2],
            fwd[0] * up[1] - fwd[1] * up[0])
    slen = math.sqrt(sum(c * c for c in side))
    side = tuple(c / slen for c in side) if slen > 0.01 else (1.0, 0.0, 0.0)
    ring_up = (side[1] * fwd[2] - side[2] * fwd[1],
               side[2] * fwd[0] - side[0] * fwd[2],
               side[0] * fwd[1] - side[1] * fwd[0])

    def _ring_dir(ang: float) -> tuple:
        ca, sa = math.cos(ang), math.sin(ang)
        return tuple(side[k] * ca + ring_up[k] * sa for k in range(3))

    def _shock_ring(speed: float, chunk: str, scale: float) -> None:
        points = 40
        for i in range(points):
            out = _ring_dir(2.0 * math.pi * i / points)
            bs.emitfx(
                position=tuple(center[k] + out[k] * 0.25 for k in range(3)),
                velocity=tuple(out[k] * speed for k in range(3)),
                count=2, scale=scale, spread=0.02, chunk_type=chunk,
            )

    wave = power ** 0.5
    rings = 1 if level < 0.5 else 2 if level < 1.0 else 3
    _shock_ring(22.0 * wave, 'spark', 1.0)
    if rings >= 2:
        _shock_ring(14.0 * wave, 'sweat', 1.2)
    if rings >= 3:
        bs.timer(0.06, bs.CallStrict(_shock_ring, 28.0 * wave, 'sweat', 1.0))
    if level >= 2.0:  # A second, giant wave.
        bs.timer(0.14, bs.CallStrict(_shock_ring, 38.0 * wave, 'spark', 1.2))
        bs.timer(0.14, bs.CallStrict(
            bs.emitfx, position=center, emit_type='distortion',
            spread=3.0 * FX_STRENGTH))
    # Shimmering air along the ring, and a pulse at its heart.
    bs.emitfx(position=center, emit_type='distortion',
              spread=1.6 * FX_STRENGTH * power)
    for i in range(8):
        out = _ring_dir(2.0 * math.pi * i / 8)
        for dist, delay in ((0.8, 0.03), (1.6, 0.07))[:rings]:
            bs.timer(delay, bs.CallStrict(
                bs.emitfx,
                position=tuple(center[k] + out[k] * dist * power
                               for k in range(3)),
                emit_type='distortion', spread=0.5 * FX_STRENGTH,
            ))
    # Graphic shockwave rolling out across the floor (dark ink rim + color core).
    floor_pos = victim.position if victim else center
    shock_radius = SHOCKWAVE_RADIUS * (0.55 + 0.5 * min(level, 2.0))
    for idx, (delay, opacity) in enumerate(((0.0, 0.62), (0.06, 0.46), (0.12, 0.36))[:rings]):
        _dark_ring(
            floor_pos,
            dark_scol if idx % 2 == 0 else scol,
            shock_radius * (2.05 + 0.12 * idx),
            0.34,
            peak_opacity=opacity,
            delay=delay,
            start_size=0.35,
        )
    if level >= 1.0:
        # A scorched crater and rocks thrown out of it.
        scorch = bs.newnode(
            'scorch',
            attrs={'position': floor_pos, 'size': 0.4 + 0.3 * level,
                   'big': level >= 2.0},
        )
        bs.animate(scorch, 'presence', {3.0: 1.0, 10.0: 0.0})
        bs.timer(10.0, bs.CallStrict(_safe_del, scorch))
        bs.emitfx(position=floor_pos, velocity=(fx * 4.0, 6.0, fz * 4.0),
                  count=int(8 * level), scale=0.6, spread=0.8,
                  chunk_type='rock')

    # And it physically shoves everything around the impact (no damage).
    held = node.hold_node
    for other in bs.getnodes():
        if (not other or other == node or other == victim or other == held
                or other.getnodetype() not in ('spaz', 'prop', 'bomb')):
            continue
        if other.getnodetype() == 'spaz':
            other_spaz = other.getdelegate(Spaz)
            if (other_spaz is None or not other_spaz.is_alive()
                    or getattr(other_spaz, '_ab_active', False)
                    or other_spaz.shield is not None
                    or getattr(other, 'invincible', False)):
                continue
            opos = other.position_center
        else:
            opos = other.position
        away = [opos[k] - center[k] for k in range(3)]
        dist = math.sqrt(sum(c * c for c in away))
        if dist > shock_radius or dist < 0.01:
            continue
        away = [c / dist for c in away]
        falloff = 1.0 - dist / shock_radius
        _knock(other, center, away, SHOCKWAVE_PUSH * power * (0.4 + falloff))

    # Bubbles of force bursting out of the impact (restrained skin color).
    for delay, bright, max_r in ((0.0, 0.92, 1.25), (0.05, 0.68, 2.05),
                                 (0.1, 0.45, 2.85))[:rings]:
        sphere = bs.newnode(
            'shield',
            attrs={'position': center, 'radius': 0.1,
                   'color': tuple(c * bright for c in scol), 'hurt': 0.45},
        )
        radius = max_r * (0.6 + 0.4 * min(level, 2.0))
        rad_keys = {0.0: 0.1, delay + 0.22: radius}
        if delay > 0.0:
            rad_keys[delay] = 0.1
        bs.animate(sphere, 'radius', rad_keys)
        bs.timer(delay + 0.24, bs.CallStrict(_safe_del, sphere))

    # Motion streak along the punch, like a speed blur.
    for i in range(8):
        back = 0.2 * i * (0.6 + 0.4 * min(level, 2.0))
        bs.emitfx(position=(ppos[0] - fx * back, ppos[1] - fy * back,
                            ppos[2] - fz * back),
                  velocity=(fx * 2.0, fy * 2.0, fz * 2.0), count=1,
                  scale=0.5, spread=0.03, chunk_type='sweat')

    # Dust kicked up off the ground.
    if level >= 0.5:
        bs.emitfx(position=floor_pos, count=int(1 + 2 * level),
                  emit_type='tendrils', tendril_type='smoke')

    # The victim leaves a skin-colored kinetic trail as they fly off.
    if victim:
        _victim_trail(victim, 0.30 + 0.16 * level, many, color=scol)

    # Impact frame: the whole screen dips dark for an instant.
    if IMPACT_FRAME and level >= 1.0:
        _impact_frame(0.08 + 0.03 * min(level, 2.0))

    _shake(0.5 + 1.2 * level)

    if level >= 2.0:
        _snd('bsm_punch_ultra', 1.0, center)
    elif level >= 1.0:
        _snd('bsm_punch_heavy', 1.0, center)
    else:
        _snd('bsm_punch_light', 0.95, center)


def _freeze_node(target: bs.Node) -> None:
    if not target:
        return
    victim = target.getdelegate(Spaz)
    if (
        victim is None
        or not victim.is_alive()
        or getattr(victim, '_ab_active', False)
        or getattr(target, 'invincible', False)
        or getattr(victim, 'shield', None) is not None
        or getattr(victim, 'frozen', False)
    ):
        return
    tpos = target.position_center
    target.handlemessage(bs.FreezeMessage(time=FROST_TIME))
    bs.emitfx(position=tpos, velocity=(0, 3.2, 0), count=16, scale=0.68,
              spread=0.48, chunk_type='ice')
    try:
        bs.emitfx(position=tpos, velocity=(0, 1.4, 0), count=2,
                  emit_type='tendrils', tendril_type='ice')
    except Exception:
        pass
    _flash(tpos, (0.28, 0.72, 1.0), 0.45, 0.75, 0.85, 0.25)
    _dark_ring(target.position, (0.14, 0.36, 0.88), 2.5, 0.28, peak_opacity=0.58)
    _snd('bsm_frost_wave', 0.55, tpos)
    # Gentle downward-drifting cold mist over 0.8 s above the frozen fighter.
    mist_state = {'step': 0}
    holder: list = []
    act = bs.getactivity(doraise=False)
    act_ref = weakref.ref(act) if act is not None else None

    def _mist_tick() -> None:
        stopping = False
        try:
            mist_state['step'] += 1
            cur = bs.getactivity(doraise=False)
            if (
                not target
                or mist_state['step'] > 8
                or (act_ref is not None and cur is not act_ref())
            ):
                stopping = True
                return
            mp = target.position_center
            bs.emitfx(
                position=(
                    mp[0] + random.uniform(-0.4, 0.4),
                    mp[1] + 1.0 + random.uniform(0.0, 0.45),
                    mp[2] + random.uniform(-0.4, 0.4),
                ),
                velocity=(
                    random.uniform(-0.3, 0.3),
                    -1.4,
                    random.uniform(-0.3, 0.3),
                ),
                count=2,
                scale=0.45,
                spread=0.18,
                chunk_type='sweat',
            )
            bs.emitfx(
                position=(
                    mp[0] + random.uniform(-0.35, 0.35),
                    mp[1] + 1.1,
                    mp[2] + random.uniform(-0.35, 0.35),
                ),
                velocity=(0.0, -1.6, 0.0),
                count=1,
                scale=0.42,
                spread=0.12,
                chunk_type='ice',
            )
        except Exception:
            stopping = True
        finally:
            if stopping and holder:
                _FX_TIMERS.discard(holder[0])

    holder.append(bs.Timer(0.10, _mist_tick, repeat=True))
    _FX_TIMERS.add(holder[0])


def _frost_wave(pos: Sequence[float], owner: bs.Node | None,
                radius: float, src_player: bs.Player | None = None) -> None:
    """Arctic frost wave hugging the ground with real cryo ice tendrils."""
    ice = (0.28, 0.72, 1.0)
    cobalt = (0.14, 0.36, 0.88)
    frost = (0.72, 0.88, 1.0)
    duration = radius / FROST_WAVE_SPEED

    # Double grounded frost edge: deep cobalt ink rim + crisp cyan front.
    _dark_ring(pos, cobalt, radius * 2.05, duration, peak_opacity=0.64)
    _ring(pos, frost, radius * 1.92, duration * 0.94, peak_opacity=0.44, delay=0.03)
    _tint_nudge((0.90, 0.96, 1.08), 0.16)

    # Frosty patch on the ground that grows with the wave, then melts.
    patch = bs.newnode(
        'locator',
        attrs={
            'shape': 'circle',
            'position': pos,
            'color': ice,
            'opacity': 0.24,
            'draw_beauty': False,
            'additive': False,
        },
    )
    bs.animate_array(
        patch, 'size', 1, {0: [0.5], duration: [radius * 2.0]}
    )
    bs.animate(patch, 'opacity', {0: 0.24, duration: 0.18, duration + 1.4: 0})
    bs.timer(duration + 1.5, bs.CallStrict(_safe_del, patch))

    # Single tight volumetric cyan light tinting the real ice tendrils.
    light = bs.newnode(
        'light',
        attrs={
            'position': pos,
            'color': ice,
            'radius': max(1.6, radius * 0.48),
            'height_attenuated': False,
            'lights_volumes': True,
            'volume_intensity_scale': 0.42,
        },
    )
    bs.animate(
        light,
        'intensity',
        {0: 0.56, duration: 0.24, duration + 0.6: 0.0},
    )
    bs.timer(duration + 0.7, bs.CallStrict(_safe_del, light))

    bs.emitfx(position=pos, emit_type='distortion', spread=radius * 0.52)
    bs.emitfx(position=pos, velocity=(0, 6, 0), count=46, scale=0.82,
              spread=1.55, chunk_type='ice')
    try:
        bs.emitfx(position=pos, velocity=(0, 1.6, 0), count=5,
                  emit_type='tendrils', tendril_type='ice')
    except Exception:
        pass
    _snd('bsm_frost_wave', 1.0, pos)

    # Uneven radial grounded ice decals along the wave front.
    sticker_y = pos[1] - 0.55

    def _emit_front(rad: float) -> None:
        points = max(6, int(rad * 2.5))
        for i in range(points):
            ang = 2.0 * math.pi * i / points + random.uniform(-0.22, 0.22)
            jrad = rad * random.uniform(0.84, 1.12)
            try:
                bs.emitfx(
                    position=(
                        pos[0] + jrad * math.cos(ang),
                        sticker_y,
                        pos[2] + jrad * math.sin(ang),
                    ),
                    velocity=(0, 1.5, 0),
                    count=2,
                    scale=random.uniform(0.38, 0.72),
                    spread=0.22,
                    chunk_type='ice',
                    emit_type='stickers',
                )
            except Exception:
                pass

    steps = 8
    for step in range(1, steps + 1):
        bs.timer(
            duration * step / steps,
            bs.CallStrict(_emit_front, radius * step / steps),
        )

    # Match Ballistica friendly-fire: skip teammates sharing owner's team.
    owner_player = bs.existing(src_player)
    if owner_player is None and owner:
        owner_spaz = owner.getdelegate(Spaz)
        if owner_spaz is not None:
            owner_player = bs.existing(
                getattr(owner_spaz, 'source_player', None)
            )
    owner_team = (
        getattr(owner_player, 'team', None)
        if owner_player is not None
        else None
    )

    # Periodic wave-front sweep so fighters walking in get frozen and
    # fighters running ahead escape (starts after fallback dmg at 0.06s).
    act = bs.getactivity(doraise=False)
    act_ref = weakref.ref(act) if act is not None else None
    frozen_nodes: set[bs.Node] = set()
    sweep_state: dict[str, Any] = {'elapsed': 0.0, 'timer': None}
    max_time = max(duration, 0.09) + 0.06

    def _sweep() -> None:
        stopping = False
        try:
            sweep_state['elapsed'] += 0.06
            elapsed = sweep_state['elapsed']
            cur_act = bs.getactivity(doraise=False)
            if (
                elapsed > max_time
                or (act_ref is not None and cur_act is not act_ref())
            ):
                stopping = True
                return
            if elapsed < 0.09:
                return
            front = min(radius + 0.35, elapsed * FROST_WAVE_SPEED)
            for target in bs.getnodes():
                if (
                    not target
                    or target == owner
                    or target in frozen_nodes
                    or target.getnodetype() != 'spaz'
                ):
                    continue
                tpos = target.position_center
                dist = math.sqrt(
                    (tpos[0] - pos[0]) ** 2
                    + (tpos[1] - pos[1]) ** 2
                    + (tpos[2] - pos[2]) ** 2
                )
                if dist > front:
                    continue
                victim = target.getdelegate(Spaz)
                if victim is None or not victim.is_alive():
                    continue
                if owner_team is not None:
                    vplayer = bs.existing(
                        getattr(victim, 'source_player', None)
                    )
                    vteam = (
                        getattr(vplayer, 'team', None)
                        if vplayer is not None
                        else None
                    )
                    if vteam is owner_team:
                        frozen_nodes.add(target)
                        continue
                frozen_nodes.add(target)
                _freeze_node(target)
        except Exception:
            stopping = True
        finally:
            if stopping:
                if sweep_state['timer'] is not None:
                    _FX_TIMERS.discard(sweep_state['timer'])
                    sweep_state['timer'] = None
                frozen_nodes.clear()

    sweep_timer = bs.Timer(0.06, _sweep, repeat=True)
    sweep_state['timer'] = sweep_timer
    _FX_TIMERS.add(sweep_timer)


def _blast_bonus_fallback(target: bs.Node, entry: dict,
                          source: bs.Player | None) -> None:
    entries = _blast_bonus.get(target)
    if not entries or entry not in entries:
        return  # Already merged into the blast hit.
    entries.remove(entry)
    if not entries:
        _blast_bonus.pop(target, None)
    if not target or getattr(target, 'invincible', False):
        return
    victim = target.getdelegate(Spaz)
    if victim is None or not victim.is_alive():
        return
    unparriable = bool(entry.get('unparriable', False))
    if unparriable and getattr(victim, '_ab_active', False):
        _break_shield(victim)
    shielded = victim.shield is not None or (
        not unparriable and getattr(victim, '_ab_active', False)
    )
    if not shielded:
        _knock(target, entry['pos'], entry['fdir'], entry['amount'])
    target.handlemessage(
        bs.HitMessage(
            pos=target.position_center,
            source_player=bs.existing(source),
            force_direction=entry['fdir'],
            flat_damage=entry['amount'] / max(victim.impact_scale, 0.01),
            hit_type='explosion',
            hit_subtype='bsm_unparriable' if unparriable else 'normal',
        )
    )


def _power_up_bomb(spaz: Spaz, bomb: Bomb,
                   amount: float | None = None) -> None:
    """Put charge into a bomb: the spaz's whole charge, or a given amount
    (then the spaz keeps theirs)."""
    if amount is None:
        amount = _take_charge(spaz)
    if amount <= 0 or not bomb.node:
        return
    # Other BSM plugins can tell (and spend) a charged bomb by this.
    bomb._ab_charge = amount  # type: ignore[attr-defined]
    col = _color(spaz)
    hot = _bright(col, 1.2)
    bnode = bomb.node
    bomb_ref = weakref.ref(bomb)

    bcol = _clamp_hdr(col, 1.0)
    dark_bcol = tuple(c * 0.42 for c in bcol)
    light = bs.newnode(
        'light',
        owner=bomb.node,
        attrs={
            'color': bcol,
            'radius': 0.22,
            'height_attenuated': False,
            'lights_volumes': True,
            'volume_intensity_scale': 0.36,
        },
    )
    bnode.connectattr('position', light, 'position')

    chunk = 'ice' if bomb.bomb_type == 'ice' else 'spark'

    def _trail() -> None:
        bmb = bomb_ref()
        cur_node = bmb.node if bmb is not None else None
        if cur_node and not getattr(bmb, '_exploded', False):
            bs.emitfx(position=cur_node.position, velocity=(0, 1.6, 0),
                      count=2, scale=0.55, spread=0.12, chunk_type=chunk)
        else:
            trail.clear()

    # Kept in a list so the explode callback can stop it.
    trail: list[bs.Timer] = []
    if bomb.bomb_type == 'land_mine':
        bs.animate(light, 'intensity',
                   {0: 0.12, 0.55: 0.28, 1.1: 0.12}, loop=True)
    else:
        bs.animate(light, 'intensity',
                   {0: 0.18, 0.15: 0.38, 0.3: 0.18}, loop=True)
        trail.append(bs.Timer(0.08, _trail, repeat=True))

    _flash(bnode.position, bcol, 0.48, 0.85, 0.9, 0.22)
    _dark_ring(bnode.position, dark_bcol, 2.0, 0.24, peak_opacity=0.55)
    _snd('bsm_bomb_infuse', 0.9, bnode.position)

    def _on_explode(bmb: Bomb, blast: Blast) -> None:
        trail.clear()
        if not blast.node:
            return
        pos = blast.node.position
        radius = blast.radius * BOMB_RADIUS_MULT
        cur_owner = bmb.owner
        unparriable = bool(
            getattr(bmb, '_bst_unparriable', False)
            or getattr(bmb, 'hit_subtype', 'normal') == 'bsm_unparriable'
        )
        src_player = bmb.get_source_player(bs.Player)

        expl = bs.newnode(
            'explosion',
            attrs={'position': pos, 'radius': radius * 0.95,
                   'color': bcol, 'big': False},
        )
        bs.timer(1.0, bs.CallStrict(_safe_del, expl))
        _flash(pos, bcol, radius * 0.55, radius * 0.95, 1.15, 0.34)
        _dark_ring(pos, dark_bcol, radius * 2.05, 0.42, peak_opacity=0.66)
        _ring(pos, bcol, radius * 1.85, 0.36, peak_opacity=0.45, delay=0.04)
        bs.emitfx(position=pos, velocity=(0, 2.0, 0), count=3,
                  emit_type='tendrils', tendril_type='thin_smoke')
        _sparks(pos, 55, vel=(0, 8, 0), spread=radius * 0.6, scale=1.05)
        bs.emitfx(position=pos, emit_type='distortion',
                  spread=radius * 0.85)
        _shake(1.8 + min(2.2, amount / 750.0))
        _snd('bsm_charged_blast', 1.0, pos)

        # Prune stale keys from earlier matches.
        for k in list(_blast_bonus):
            if not k:
                _blast_bonus.pop(k, None)

        for target in bs.getnodes():
            if not target or target == cur_owner:
                continue
            if target.getnodetype() != 'spaz':
                continue
            victim = target.getdelegate(Spaz)
            if victim is None or not victim.is_alive():
                continue
            tpos = target.position_center
            dx, dy, dz = tpos[0] - pos[0], tpos[1] - pos[1], tpos[2] - pos[2]
            dist = math.sqrt(dx * dx + dy * dy + dz * dz)
            if dist > radius:
                continue
            # Direct hits get the full charge; it fades further out.
            falloff = (
                1.0 if dist <= 1.2
                else max(0.35, 1.0 - (dist - 1.2) / max(radius - 1.2, 0.1))
            )
            dmg = amount * falloff
            norm = max(dist, 0.01)
            fdir = (dx / norm, dy / norm + 0.5, dz / norm)
            entry = {
                'amount': dmg,
                'pos': pos,
                'fdir': fdir,
                'source': src_player,
                'owner': cur_owner,
                'radius': radius,
                'blast_node': blast.node,
                'bomb_id': id(bmb),
                'unparriable': unparriable,
            }
            _blast_bonus.setdefault(target, []).append(entry)
            bs.timer(
                0.06,
                bs.CallStrict(
                    _blast_bonus_fallback, target, entry, src_player,
                ),
            )

        # Charged ice bomb: frost wave on top of the bonus damage.
        if bmb.bomb_type == 'ice':
            _frost_wave(
                pos, cur_owner, radius * FROST_RADIUS_MULT, src_player
            )

    bomb.add_explode_callback(_on_explode)

# --------------------- Spaz patches: the shield half ----------------------

def _absorb_handlemessage(self: Spaz, msg: Any) -> Any:
    if not hasattr(self, '_ab_active'):
        return _orig_handlemessage(self, msg)

    # Released charge rides inside the punch/blast hit: one hit, not two.
    if isinstance(msg, bs.HitMessage) and self.node and self.is_alive():
        if msg.hit_type == 'punch':
            pend = _punch_bonus[0]
            if (
                pend is not None
                and not pend['used']
                and msg.srcnode == pend['src']
                and self.node != pend['src']
                and not getattr(self.node, 'invincible', False)
            ):
                if _merge_bonus(
                    self, msg, pend['amount'], msg.pos,
                    msg.force_direction or (0.0, 0.0, 0.0),
                ):
                    pend['used'] = True
                    pend['victim'] = self.node
                    msg.hit_subtype = 'super_punch'
        elif msg.hit_type == 'explosion' and self.node in _blast_bonus:
            entries = _blast_bonus[self.node]
            msg_source = msg.get_source_player(bs.Player)
            matched = None
            for entry in entries:
                blast_node = entry.get('blast_node')
                src_match = bool(
                    msg.srcnode and blast_node and msg.srcnode == blast_node
                )
                if not src_match:
                    if msg.pos is None:
                        continue
                    bpos = entry['pos']
                    dx = msg.pos[0] - bpos[0]
                    dy = msg.pos[1] - bpos[1]
                    dz = msg.pos[2] - bpos[2]
                    dist = math.sqrt(dx * dx + dy * dy + dz * dz)
                    entry_source = entry['source']
                    same_source = (
                        entry_source is not None
                        and msg_source is not None
                        and msg_source == entry_source
                    )
                    unknown_source = entry_source is None or msg_source is None
                    if not (
                        (same_source and dist <= 1.2)
                        or (unknown_source and dist <= 0.9)
                    ):
                        continue
                matched = entry
                break
            if matched is not None:
                entries.remove(matched)
                if not entries:
                    del _blast_bonus[self.node]
                is_unparriable = (
                    getattr(msg, 'hit_subtype', 'normal') == 'bsm_unparriable'
                    or bool(matched.get('unparriable', False))
                )
                if is_unparriable:
                    msg.hit_subtype = 'bsm_unparriable'
                _merge_bonus(
                    self, msg, matched['amount'], matched['pos'],
                    matched['fdir'],
                    bypass_parry=is_unparriable,
                )

    if self._ab_active and self.node:
        if isinstance(msg, bs.HitMessage):
            if getattr(self.node, 'invincible', False):
                return _orig_handlemessage(self, msg)
            if getattr(msg, 'hit_subtype', 'normal') == 'bsm_unparriable':
                _break_shield(self)
                return _orig_handlemessage(self, msg)
            if bs.time() < getattr(self, '_ab_pierce_until', 0.0):
                return _orig_handlemessage(self, msg)
            _absorb_hit(self, msg)
            return True
        if isinstance(msg, bs.FreezeMessage):
            if not getattr(self.node, 'invincible', False):
                _extend_shield(self)
                pos = self.node.position_center
                col = _color(self)
                _flash(pos, _bright(col, 1.15), 0.45, 0.7, 0.85, 0.2)
                _ring(self.node.position, col, 2.8, 0.25, owner=self.node)
                _snd('bsm_shield_parry', 0.85, pos)
            return None

    if isinstance(msg, PunchHitMessage) and self._ab_stored > 0 and self.node:
        pend = {
            'src': self.node,
            'amount': self._ab_stored * RELEASE_MULT,
            'used': False,
        }
        prev_pend = _punch_bonus[0]
        _punch_bonus[0] = pend
        try:
            result = _orig_handlemessage(self, msg)
        finally:
            _punch_bonus[0] = prev_pend
        if pend['used']:
            _take_charge(self)
            _release_punch_fx(self, pend['amount'], pend.get('victim'))
        return result

    if isinstance(msg, bs.DieMessage):
        _clear_all(self)

    return _orig_handlemessage(self, msg)



def _patched_pickup_press(self: Spaz) -> None:
    if getattr(self, '_bst_qte', None) is not None:
        _orig_pickup_press(self)
        return
    held = self.node.hold_node if self.node else None
    if USE_DOUBLE_TAP_GRAB and hasattr(self, '_ab_active') and self.node:
        now = bs.time()
        double = now - self._ab_last_grab_tap <= DOUBLE_TAP_WINDOW
        self._ab_last_grab_tap = now
        if double and _can_shield(self):
            # The 2nd tap still grabs/throws as usual, plus the shield.
            self._ab_last_grab_tap = -999.0
            _orig_pickup_press(self)
            _schedule_super_throw(self, held)
            if self.node and _can_shield(self):
                _activate_shield(self)
            return
    _orig_pickup_press(self)
    _schedule_super_throw(self, held)



def _patched_hold_position_press(self: Spaz) -> None:
    if getattr(self, '_bst_qte', None) is not None:
        _orig_hold_position_press(self)
        return
    if USE_HOLD_POSITION and hasattr(self, '_ab_active') and _can_shield(self):
        _activate_shield(self)
    _orig_hold_position_press(self)

# Hooks other mods may use to spend the shield charge.

def _hook_take_charge(spaz: Spaz) -> float:
    """Spend the whole charge (with its glow); returns the damage."""
    if getattr(spaz, '_ab_stored', 0) <= 0:
        return 0.0
    return _take_charge(spaz)


def _hook_charge_projectile(spaz: Spaz, projectile: Any) -> bool:
    """Put the charge into a bomb-like projectile; True if it had one."""
    if getattr(spaz, '_ab_stored', 0) <= 0 or not spaz.node:
        return False
    _power_up_bomb(spaz, projectile)
    return True


def _hook_charge_projectile_amount(spaz: Spaz, projectile: Any,
                                   amount: float) -> None:
    """Put a given amount of charge into a projectile (not the spaz's)."""
    if amount > 0 and spaz.node:
        _power_up_bomb(spaz, projectile, amount)


def _hook_pierce_shield(spaz: Spaz, duration: float = 0.3) -> None:
    """Let hits through this shield for a moment instead of eating them
    (a ping-pong ball from BSM Boosters blows up right through a parry)."""
    if getattr(spaz, '_ab_active', False) and spaz.node:
        spaz._ab_pierce_until = bs.time() + duration

# --------------------- Boosters: helpers and features ---------------------

def _norm(vec: Sequence[float]) -> tuple[tuple[float, float, float], float]:
    length = math.sqrt(vec[0] ** 2 + vec[1] ** 2 + vec[2] ** 2)
    if length < 1e-4:
        return (0.0, 0.0, 0.0), 0.0
    return (vec[0] / length, vec[1] / length, vec[2] / length), length


# Slow motion is shared by the panda deflect and the nuke close-up: it's on
# while anyone holds it and goes back to what it was once all let go.
_SLOWMO: dict[str, Any] = {'count': 0, 'orig': False, 'gnode': None, 'act_ref': None}


def _slowmo_reset() -> None:
    _SLOWMO.update(count=0, orig=False, gnode=None, act_ref=None)


def _slowmo_on(gnode: bs.Node) -> None:
    activity = bs.getactivity(doraise=False)
    prev_act = _SLOWMO['act_ref']() if _SLOWMO.get('act_ref') is not None else None
    if (_SLOWMO['count'] <= 0 or _SLOWMO['gnode'] is not gnode
            or prev_act is not activity):
        _SLOWMO.update(
            count=0,
            orig=bool(gnode.slow_motion),
            gnode=gnode,
            act_ref=weakref.ref(activity) if activity is not None else None,
        )
    _SLOWMO['count'] += 1
    gnode.slow_motion = True


def _slowmo_off(gnode: bs.Node) -> None:
    if _SLOWMO['gnode'] is not gnode or _SLOWMO['count'] <= 0:
        return
    _SLOWMO['count'] -= 1
    if _SLOWMO['count'] == 0:
        try:
            gnode.slow_motion = _SLOWMO['orig']
        except Exception:
            pass
        _slowmo_reset()


def _team(spaz: Spaz) -> Any:
    own = getattr(spaz, 'bsm_team', None)  # Ball-game bots: each on its own.
    if own is not None:
        return own
    if isinstance(spaz, PlayerSpaz):
        player = spaz.getplayer(bs.Player)
        return player.team if player else spaz
    return 'bots'


def _aim_dir(
    spaz: Spaz, allow_pitch: bool = False
) -> tuple[float, float, float]:
    """Joystick arrow under the fighter's feet (falls back to flat look dir;
    set allow_pitch=True to include vertical flight pitch on Happy Thoughts)."""
    node = spaz.node
    lr = float(getattr(spaz, '_bst_stick_lr', 0.0))
    ud = float(getattr(spaz, '_bst_stick_ud', 0.0))
    try:
        nlr = float(node.move_left_right)
        nud = float(node.move_up_down)
        if abs(nlr) > 0.01 or abs(nud) > 0.01:
            lr, ud = nlr, nud
    except Exception:
        pass
    flat, flen = _norm((lr, 0.0, -ud))
    if flen < 0.05:
        look = _look_dir(spaz)
        if allow_pitch:
            return look
        flat_look, fllen = _norm((look[0], 0.0, look[2]))
        return flat_look if fllen >= 1e-4 else (1.0, 0.0, 0.0)
    if not allow_pitch or not getattr(spaz, 'fly', False):
        return flat
    vel = node.velocity
    _, speed = _norm(vel)
    if speed < 1.0:
        return flat
    pitch = max(-0.9, min(0.9, vel[1] / speed))
    level = math.sqrt(1.0 - pitch * pitch)
    return (flat[0] * level, pitch, flat[2] * level)


def _look_dir(spaz: Spaz) -> tuple[float, float, float]:
    """Where the fighter is looking. Level on normal maps; on Happy Thoughts
    it also tilts up/down with the way they fly."""
    node = spaz.node
    # The game's position_forward point sits behind the body, so 'forward'
    # is from it toward the body.
    flat, flen = _norm((node.position[0] - node.position_forward[0], 0.0,
                        node.position[2] - node.position_forward[2]))
    if flen < 1e-4:
        flat = (1.0, 0.0, 0.0)
    if not getattr(spaz, 'fly', False):
        return flat
    vel = node.velocity
    _, speed = _norm(vel)
    if speed < 1.0:
        return flat
    pitch = max(-0.9, min(0.9, vel[1] / speed))
    level = math.sqrt(1.0 - pitch * pitch)
    return (flat[0] * level, pitch, flat[2] * level)


def _is_enemy(spaz: Spaz, other: Spaz) -> bool:
    if other is spaz:
        return False
    mine, theirs = _team(spaz), _team(other)
    if mine is None or theirs is None:
        return True
    return mine is not theirs


def _charged(spaz: Spaz) -> bool:
    """Has an Absorb Shield charge (and that plugin is on)."""
    return (
        getattr(spaz, '_ab_stored', 0) > 0
        and getattr(Spaz, 'bsm_take_charge', None) is not None
    )


def _bomb_charge(bomb: Bomb) -> float:
    """Charge Absorb Shield already put into this bomb."""
    return float(getattr(bomb, '_ab_charge', 0.0))


def _is_own_bomb(spaz: Spaz, bomb: Bomb) -> bool:
    """A live bomb this fighter threw."""
    if getattr(bomb, '_exploded', False) or not bomb.node:
        return False
    if bomb.owner is not None and bomb.owner == spaz.node:
        return True
    source = bomb.get_source_player(bs.Player)
    return source is not None and source == spaz.source_player


# ------------------------- Impact bomb + charge ---------------------------


def _find_target(spaz: Spaz, origin: Sequence[float],
                 direction: Sequence[float]) -> bs.Node | None:
    """Closest enemy within the cone of the punch. The cone is horizontal
    and any height counts, so it works the same on Happy Thoughts (flying)
    as on the ground - the ball just flies in another plane."""
    min_cos = math.cos(math.radians(IMPACT_ANGLE))
    direction, dlen = _norm((direction[0], 0.0, direction[2]))
    if dlen < 1e-4:
        return None
    best: bs.Node | None = None
    best_score = 0.0
    for node in bs.getnodes():
        if not node or node.getnodetype() != 'spaz':
            continue
        other = node.getdelegate(Spaz)
        if other is None or not other.is_alive() or not _is_enemy(spaz, other):
            continue
        tpos = node.position_center
        _, dist = _norm([a - b for a, b in zip(tpos, origin)])
        flat, flen = _norm((tpos[0] - origin[0], 0.0, tpos[2] - origin[2]))
        if dist < 0.01 or dist > IMPACT_RANGE or flen < 0.01:
            continue
        cos = flat[0] * direction[0] + flat[2] * direction[2]
        if cos < min_cos:
            continue
        score = dist / cos  # Close and straight ahead wins.
        if best is None or score < best_score:
            best, best_score = node, score
    return best


def _enemy_route(spaz: Spaz, origin: Sequence[float],
                 forward: Sequence[float] | None = None) -> list[bs.Node]:
    """All living enemies, preferring the forward cone first when given,
    then continuing in a readable nearest-neighbour route."""
    left = []
    for node in _live_fighters():
        other = node.getdelegate(Spaz)
        if other is not None and _is_enemy(spaz, other):
            left.append(node)
    route: list[bs.Node] = []
    pos = tuple(origin)
    if left and forward is not None:
        fdir, flen = _norm((forward[0], 0.0, forward[2]))
        if flen >= 1e-4:
            min_cos = math.cos(math.radians(IMPACT_ANGLE))
            front: list[tuple[float, bs.Node]] = []
            for n in left:
                tpos = n.position_center
                _, dist = _norm([a - b for a, b in zip(tpos, pos)])
                flat, nlen = _norm((tpos[0] - pos[0], 0.0, tpos[2] - pos[2]))
                if dist < 0.01 or nlen < 0.01:
                    continue
                cos = flat[0] * fdir[0] + flat[2] * fdir[2]
                if cos >= min_cos:
                    front.append((dist / cos, n))
            if front:
                first = min(front, key=lambda item: item[0])[1]
                left.remove(first)
                route.append(first)
                pos = first.position_center
    while left:
        node = min(left, key=lambda n: math.dist(pos, n.position_center))
        left.remove(node)
        route.append(node)
        pos = node.position_center
    return route


def _avoid_dirs(want: Sequence[float]) -> list[tuple[float, float, float]]:
    """Ways around an obstacle: over, under or past it on either side."""
    side, slen = _norm((-want[2], 0.0, want[0]))  # Horizontal perpendicular.
    if slen < 1e-4:
        side = (1.0, 0.0, 0.0)
    out = []
    for vert, horiz in ((1, 1), (1, -1), (0, 1), (0, -1), (-1, 1), (-1, -1)):
        vec = [want[i] * 0.5 + side[i] * 0.7 * horiz for i in range(3)]
        vec[1] += 0.5 * vert  # A gentle climb/dive, not a straight jump.
        out.append(_norm(vec)[0])
    return out


def _launch_impact_bomb(spaz: Spaz, bomb: Bomb) -> None:
    """Charged punch on our impact bomb: it streaks into the enemy."""
    node = spaz.node
    bnode = bomb.node
    col = _color(spaz)
    hot = _bright(col, 1.2)

    bomb._bst_impact_skip = None  # type: ignore[attr-defined]
    bomb._bst_skip_timer = None  # type: ignore[attr-defined]
    direction, dlen = _norm(node.punch_velocity)
    if dlen < 0.1:
        direction, _ = _norm([a - b for a, b in zip(bnode.position,
                                                    node.position)])
    charge = _bomb_charge(bomb) or float(getattr(spaz, '_ab_stored', 0.0))
    tour = (_enemy_route(spaz, bnode.position, forward=direction)
            if charge >= MAX_CHARGE_TRIGGER else None)
    target = (tour.pop(0) if tour
              else _find_target(spaz, bnode.position, direction))
    if target is None:
        # Nobody ahead: a plain shot, goes off on whatever it hits.
        direction, _ = _norm((direction[0], max(direction[1], 0.08),
                              direction[2]))
        bomb._bst_levitate = False  # type: ignore[attr-defined]
        bomb._bst_unparriable = False  # type: ignore[attr-defined]
        bomb.hit_subtype = 'normal'
    else:
        # Homing: walls and floors don't set it off on the way.
        bomb._bst_levitate = True  # type: ignore[attr-defined]
        bomb._bst_unparriable = True  # type: ignore[attr-defined]
        bomb.hit_subtype = 'bsm_unparriable'

    # Ours: no blowing up on our own fist; make sure it goes off on contact.
    bomb.owner = node
    if BombFactory.get().land_mine_blast_material not in bnode.materials:
        bomb.arm()

    # The shield charge rides in its explosion (unless it already does).
    if _bomb_charge(bomb) <= 0:
        Spaz.bsm_charge_projectile(spaz, bomb)

    ppos = node.punch_position
    lcol = _clamp_hdr(col, 1.0)
    _flash(ppos, lcol, 0.62, 0.95, 1.0, 0.18)
    _dark_ring(ppos, tuple(c * 0.42 for c in lcol), 2.5, 0.24, peak_opacity=0.60)
    bs.emitfx(position=ppos,
              velocity=(direction[0] * 11.0, direction[1] * 11.0 + 0.8,
                        direction[2] * 11.0),
              count=22, scale=0.82, spread=0.14, chunk_type='spark')
    # Small recoil dust kick behind the punch line.
    bs.emitfx(position=ppos,
              velocity=(-direction[0] * 3.0, 0.8, -direction[2] * 3.0),
              count=1, emit_type='tendrils', tendril_type='thin_smoke')
    _shake(0.9)
    _snd('bsm_impact_launch', 1.0, ppos)
    if target is not None:  # Lock-on chirp at the target.
        _snd('activate_beep', 0.7, target.position)
    _start_homing(bomb, node, target, direction, tour=tour)


def _start_homing(bomb: Bomb, sender: bs.Node | None,
                  target: bs.Node | None,
                  direction: Sequence[float],
                  tour: list[bs.Node] | None = None) -> None:
    """Send the bomb flying at the target (straight on if there's none)."""
    bnode = bomb.node
    _unleash(bnode)
    # Kept on the bomb so a punch from its target can turn it around. A
    # ball punched again keeps what it had: its speed, how many times it
    # was returned and whether it already did the panda move.
    prev = getattr(bomb, '_bst_homing', None) or {}
    if prev.get('panda') is not None:
        _end_panda(prev)
    speed0 = max(IMPACT_SPEED, prev.get('speed', IMPACT_SPEED))
    is_ice_orb = getattr(bomb, '_bst_ice_orb', False)
    if target is None:
        # Nobody ahead: still fly straight forward without falling, and
        # explode on whatever wall or fighter it meets (still parriable).
        bomb._bst_levitate = False  # type: ignore[attr-defined]
        bomb._bst_unparriable = False  # type: ignore[attr-defined]
        bomb.hit_subtype = 'normal'
    if not is_ice_orb:
        try:
            bnode.gravity_scale = 0.0
        except Exception:
            pass
    elif target is None:
        try:
            bnode.gravity_scale = 0.0
        except Exception:
            pass

    if target is not None and not getattr(bomb, '_bst_ball_game', None):
        _attach_fly_pass_mat(bomb)
    state: dict[str, Any] = {
        'time': 0.0,
        'target': target,
        'straight': target is None,
        'sender': sender,
        # Who it goes round: sender, target, then the rest (see
        # _next_in_round).
        'order': [n for n in (sender, target) if n],
        'speed': ICE_ORB_SPEED if (is_ice_orb and target is None) else speed0,
        'deflects': prev.get('deflects', 0),
        'panda_done': prev.get('panda_done', False),
        # The ball game's ball glides low and curves (see _low_fly).
        'low': getattr(bomb, '_bst_ball_game', None) is not None,
        'pingpong': (prev.get('pingpong', False)
                     or getattr(bomb, '_bst_ball_game', None) is not None),
        'dir': direction,
        'vel': tuple(c * (ICE_ORB_SPEED if (is_ice_orb and target is None) else speed0)
                     for c in direction),
        'last': bnode.position,
        'slow': 0,
        'avoid_until': 0.0,
        'avoid_dir': direction,
        'attempt': 0,
        'tour': list(tour or []),
        'touring': tour is not None,
        'tour_owner': sender if tour is not None else None,
        'ignore_node': None,
        'ignore_until': 0.0,
        'timed_out': False,
        'ride_until': 0.0,
        'ice_owner': getattr(bomb, '_bst_ice_owner', None),
        'ice_route': list(getattr(bomb, '_bst_ice_route', [])),
    }
    bomb._bst_homing = state  # type: ignore[attr-defined]
    bnode.velocity = state['vel']
    if not is_ice_orb and target is not None:
        _speed_label(bomb, speed0)

    def _stop() -> None:
        bomb._bst_flight = None  # type: ignore[attr-defined]
        for cr in getattr(bomb, '_bst_ice_crystals', ()):
            _safe_del(cr)
        bomb._bst_ice_crystals = []  # type: ignore[attr-defined]
        if bnode:
            try:
                bnode.gravity_scale = 1.0
            except Exception:
                pass

    def _step() -> None:
        state['time'] += _TICK
        if not bnode or getattr(bomb, '_exploded', False):
            if state.get('panda') is not None:
                _end_panda(state)
            _stop()
            return
        tnow = state['time']
        bpos = bnode.position
        if is_ice_orb:
            _update_ice_crystals(bomb, bpos, tnow)
        if state.get('panda') is not None:
            _panda_step(bomb, state)
            return
        target = state['target']
        if target is None or state.get('straight'):
            riding = (state.get('rider') is not None
                      and bs.time() < state.get('ride_until', 0.0))
            if tnow > IMPACT_FLIGHT_TIME and not riding:
                state['timed_out'] = True
                _stop()
                if is_ice_orb:
                    _safe_del(bnode)
                else:
                    bomb.handlemessage(ExplodeMessage())
                return
            speed = float(state['speed'])
            if not is_ice_orb:
                state['speed'] = speed = min(DEFLECT_MAX_SPEED,
                                             speed + IMPACT_ACCEL * _TICK * 0.5)
            fdir = state['dir']
            vel = tuple(c * speed for c in fdir)
            state['vel'] = vel
            state['last'] = bpos
            bnode.velocity = vel
            bs.emitfx(position=bpos, velocity=tuple(-c * 2.0 for c in fdir),
                      count=2, scale=0.5, spread=0.08,
                      chunk_type='ice' if is_ice_orb else 'spark')
            if is_ice_orb and int(state['time'] / _TICK) % 3 == 0:
                try:
                    bs.emitfx(position=bpos, velocity=tuple(-c * 1.2 for c in fdir),
                              count=1, emit_type='tendrils', tendril_type='ice')
                except Exception:
                    pass
            return
        # Speeds up the whole flight (except steady ice orbs).
        if not is_ice_orb:
            state['speed'] = speed = min(DEFLECT_MAX_SPEED,
                                         state['speed'] + IMPACT_ACCEL * _TICK)
            _speed_label(bomb, speed)
        else:
            speed = state['speed']

        victim = target.getdelegate(Spaz) if target else None
        riding = (
            (state.get('low') and state.get('rider'))
            or (state.get('rider') is not None
                and bs.time() < state.get('ride_until', 0.0))
        )
        timed_out = tnow > IMPACT_FLIGHT_TIME and not riding
        if victim is None or not victim.is_alive() or timed_out:
            if is_ice_orb:
                _ice_orb_advance(bomb, None, freeze=False)
                return
            if state.get('touring'):
                _impact_tour_hit(bomb, None)
                return
            state['timed_out'] = True
            _stop()
            bomb.handlemessage(ExplodeMessage())
            return
        tpos = target.position_center
        want, dist = _norm([a - b for a, b in zip(tpos, bpos)])
        # Ball-game bots see it coming and time their swing.
        ready = getattr(victim, 'bsm_ball_incoming', None)
        if ready is not None:
            ready(bomb, dist, speed)
        if state.get('low'):
            # The ball game counts only what physically happens: a real
            # fist on the ball (Spaz punch message) or a real bump (its
            # impact). This is just a backstop.
            if dist < 0.4:
                _stop()
                bomb.handlemessage(ExplodeMessage())
                return
            _pingpong_fly(bomb, bnode, state, want, speed)
            return
        # It goes off when it physically touches them (see
        # _patched_bomb_handle_impact); this is only a backstop - which
        # checks the whole path since last tick, so a fast bomb can't
        # skip past them.
        # Fist or body - whichever it meets first along its path since
        # the last tick (so it can't skip past them at any speed).
        body_t = _seg_hit_t(state['last'], bpos, tpos, 0.7)
        if (getattr(victim, '_ab_active', False)
                and (dist < 0.55 or body_t is not None)):
            if is_ice_orb:
                _ice_orb_advance(bomb, target, freeze=False)
                return
            if state.get('touring'):
                _impact_tour_hit(bomb, target, damage=False)
                return
        if _try_contact_deflect(bomb, state['last'], bpos, body_t):
            return  # Knocked back.
        if dist < 0.55 or body_t is not None:
            if is_ice_orb:
                _ice_orb_advance(bomb, target, freeze=True)
                return
            if state.get('touring'):
                _impact_tour_hit(bomb, target)
                return
            if getattr(victim, '_ab_active', False):
                # A parry doesn't swallow the ball: it blows up right
                # through the shield (its own blast + all its charge).
                _parry_blast(bomb, target)
                return
            _stop()
            _snd('big_impact', 1.0, bpos)
            bomb.handlemessage(ExplodeMessage())
            return
        # Aim a little above their middle so the line clears slopes
        # (domes like Doom Shroom).
        want, _ = _norm((tpos[0] - bpos[0], tpos[1] + 0.25 - bpos[1],
                         tpos[2] - bpos[2]))
        if state.get('pingpong'):
            _pingpong_fly(bomb, bnode, state, want, speed)
            return

        # Truly stuck (barely moving for a while)? Try going over,
        # under or around it, a different way each time.
        _, moved = _norm([a - b for a, b in zip(bpos, state['last'])])
        _, speed_now = _norm(state['vel'])
        if tnow > 0.15 and moved < speed_now * _TICK * 0.35:
            state['slow'] += 1
        else:
            state['slow'] = 0
        if state['slow'] >= 4 and tnow >= state['avoid_until']:
            dirs = _avoid_dirs(want)
            state['avoid_dir'] = dirs[state['attempt'] % len(dirs)]
            state['attempt'] += 1
            state['avoid_until'] = tnow + 0.15
            state['slow'] = 0
        fdir = state['avoid_dir'] if tnow < state['avoid_until'] else want
        if tnow < state.get('route_turn_until', 0.0):
            fdir = state['route_turn_dir']
        # Scraping the floor: just lift off it a bit and slide along.
        if bs.time() - getattr(bomb, '_bst_bump_time', -9.0) < 0.12:
            fdir, _ = _norm((fdir[0], fdir[1] + 0.35, fdir[2]))
        state['dir'] = fdir

        state['last'] = bpos
        # Turn smoothly instead of snapping to the new heading.
        goal = tuple(c * speed for c in fdir)
        steer = IMPACT_TOUR_STEER if state.get('touring') else IMPACT_STEER
        vel = tuple(v + (g - v) * steer
                    for v, g in zip(state['vel'], goal))
        state['vel'] = vel
        bnode.velocity = vel
        bs.emitfx(position=bpos, velocity=tuple(-c * 2.0 for c in fdir),
                  count=2, scale=0.5, spread=0.1, chunk_type='spark')

    # Kept on the bomb (which the game keeps alive) so it can't be
    # garbage-collected mid-flight.
    bomb._bst_flight = bs.Timer(  # type: ignore[attr-defined]
        _TICK, _step, repeat=True
    )
    _track_ball(bomb)  # Light up who it's after and who's next.
    _step()


def _impact_tour_hit(bomb: Bomb, target: bs.Node | None,
                     damage: bool = True) -> None:
    """Tag one fighter and send a full-charge impact bomb to the next."""
    state = getattr(bomb, '_bst_homing', None)
    if state is None or not bomb.node:
        return
    if target is not None and target and damage:
        direction, _ = _norm(state.get('vel', (0.0, 1.0, 0.0)))
        _route_blast(bomb, target.position_center, direction, ice=False)
        target.handlemessage(bs.HitMessage(
            pos=target.position_center,
            source_player=bs.existing(bomb.get_source_player(bs.Player)),
            force_direction=direction,
            flat_damage=ROUTE_KILL_DAMAGE,
            hit_type='explosion',
            hit_subtype='impact',
        ))
    elif target is not None and target:
        _ring(target.position_center, (1.0, 0.45, 0.15), 2.2, 0.2)
        _snd('shield_hit', 0.8, target.position_center)

    next_target = _next_impact_target(state)
    if next_target is None:
        state['touring'] = False
        bomb._bst_flight = None  # type: ignore[attr-defined]
        bomb.handlemessage(bs.DieMessage())
        return
    state.update({
        'target': next_target,
        'time': 0.0,
        'last': bomb.node.position,
        'slow': 0,
        'avoid_until': 0.0,
        'attempt': 0,
        'ignore_node': target,
        'ignore_until': bs.time() + 0.25 if target is not None else 0.0,
    })
    _start_route_turn(bomb, state, next_target)
    _snd('activate_beep', 0.7, next_target.position_center)


def _next_impact_target(state: dict) -> bs.Node | None:
    """Take the next living enemy left in a full-charge impact tour."""
    target = state.pop('tour_resume', None)
    victim = target.getdelegate(Spaz) if target else None
    if victim is not None and victim.is_alive():
        return target
    route = state.setdefault('tour', [])
    while route:
        target = route.pop(0)
        victim = target.getdelegate(Spaz) if target else None
        if victim is not None and victim.is_alive():
            return target
    return None


def _start_route_turn(bomb: Bomb, state: dict, target: bs.Node) -> None:
    """Make a clearly visible side-step before homing onto the next target."""
    if not bomb.node or not target:
        return
    toward, length = _norm([
        target.position_center[k] - bomb.node.position[k] for k in range(3)
    ])
    if length < 1e-4:
        return
    side, _ = _perp_basis(toward)
    sign = -1.0 if state.get('route_turn_side', 1.0) > 0.0 else 1.0
    turn, _ = _norm((side[0] * sign + toward[0] * 0.15,
                     0.45 + toward[1] * 0.15,
                     side[2] * sign + toward[2] * 0.15))
    speed = state.get('speed', IMPACT_SPEED)
    velocity = tuple(component * speed for component in turn)
    state['dir'] = turn
    state['vel'] = velocity
    state['route_turn_dir'] = turn
    state['route_turn_until'] = ROUTE_TURN_TIME
    state['route_turn_side'] = sign
    bomb.node.velocity = velocity


def _route_blast(bomb: Bomb, position: Sequence[float],
                 direction: Sequence[float], ice: bool) -> None:
    """A real blast at a route stop, offset so it spares its projectile."""
    source = bomb.get_source_player(bs.Player)
    # Leave the blast just behind the projectile. Its diameter remains large
    # enough to cover the fighter it touched without catching the projectile
    # as it immediately banks away.
    center = tuple(position[k] - direction[k] * 0.45 for k in range(3))
    Blast(
        position=center,
        velocity=tuple(direction[k] * 2.0 for k in range(3)),
        blast_radius=ROUTE_BLAST_RADIUS,
        blast_type='ice' if ice else 'impact',
        source_player=source,
        hit_type='explosion',
        hit_subtype='ice' if ice else 'impact',
    ).autoretain()


def _try_contact_deflect(bomb: Bomb, last: Sequence[float],
                         bpos: Sequence[float],
                         body_t: float | None = None) -> bool:
    """Its target returns the ball if they're punching (within
    DEFLECT_WINDOW) and it meets them on its way since the last tick:

    * on normal maps it has to touch their fist (FIST_RADIUS around it);
    * on Happy Thoughts, where fists in mid-air are hard to line up, a
      small zone around the fighter (FLY_DEFLECT_ZONE) is enough.

    Checked along the whole path, so it works at any speed, any number of
    times."""
    state = getattr(bomb, '_bst_homing', None)
    if state is None or getattr(bomb, '_bst_flight', None) is None:
        return False
    target = state.get('target')
    speed = float(state.get('speed', IMPACT_SPEED))
    cooldown = min(0.28, max(0.08, 4.0 / max(speed, 1.0)))
    last_def = getattr(bomb, '_bst_last_deflect', None)
    if (last_def is not None and last_def[0] == target
            and bs.time() - last_def[1] < cooldown):
        return False
    spaz = target.getdelegate(Spaz) if target else None
    if spaz is None or not spaz.is_alive() or not spaz.node:
        return False
    since = bs.time() * 1000.0 - getattr(spaz, 'last_punch_time_ms', -9999)
    if since > DEFLECT_WINDOW * 1000.0:
        return False
    if getattr(spaz, 'bsm_ball_incoming', None) is not None:
        return False  # Ball-game bots decide for themselves.
    if getattr(spaz, 'fly', False):
        hit_t = _seg_hit_t(last, bpos, target.position_center,
                           FLY_DEFLECT_ZONE)
    else:
        # Where the fist is: out in front of them. (The engine's own
        # punch_position is gone - with a warning - once the punch ends.)
        look = _look_dir(spaz)
        center = target.position_center
        fist = tuple(center[k] + look[k] * 0.55 for k in range(3))
        hit_t = _seg_hit_t(last, bpos, fist, FIST_RADIUS)
        if body_t is None:
            body_t = _seg_hit_t(last, bpos, center, 0.7)
        # Coming at them from the front while they punch: the fist is in
        # its way, whatever the height it drops in at.
        come, clen = _norm([a - b for a, b in zip(last, center)])
        if (body_t is not None and clen > 1e-4
                and sum(come[k] * look[k] for k in range(3)) > 0.5
                and (hit_t is None or hit_t > body_t)):
            hit_t = body_t
    # It has to meet the fist (or zone) before it meets the body.
    if hit_t is None or (body_t is not None and hit_t > body_t):
        return False
    _deflect_homing(spaz, bomb)
    return True


def _deflect_homing(spaz: Spaz, bomb: Bomb) -> None:
    """Its target punched the homing bomb: on like a ball to the next one
    round (back at the sender when it's just the two of them)."""
    state = bomb._bst_homing  # type: ignore[attr-defined]
    node = spaz.node
    if getattr(bomb, '_bst_ice_orb', False):
        owner = state.get('ice_owner')
        if node == owner:
            back_to = state.pop('ice_resume', None)
            victim = back_to.getdelegate(Spaz) if back_to else None
            if victim is None or not victim.is_alive():
                back_to = _next_ice_target(state)
        else:
            state['ice_resume'] = _next_ice_target(state)
            back_to = owner
    elif state.get('touring'):
        owner = state.get('tour_owner')
        if node == owner:
            back_to = _next_impact_target(state)
        else:
            state['tour_resume'] = _next_impact_target(state)
            back_to = owner
    else:
        back_to = _next_in_round(state, node)
    bpos = bomb.node.position
    if state.get('low') and back_to is not None:
        heading = _hit_heading(spaz, back_to, bpos, min(
            DEFLECT_MAX_SPEED, state['speed'] * DEFLECT_SPEEDUP))
    elif back_to is not None:
        heading, _ = _norm([a - b for a, b in zip(back_to.position_center,
                                                  bpos)])
    else:
        heading, _ = _norm(node.punch_velocity)
        bomb._bst_levitate = False  # type: ignore[attr-defined]
    speed = min(DEFLECT_MAX_SPEED, state['speed'] * DEFLECT_SPEEDUP)
    state.update({
        'target': back_to,
        'sender': node,
        'speed': speed,
        'time': 0.0,
        'last': bpos,
        'dir': heading,
        'vel': tuple(c * speed for c in heading),  # Bounces right back.
        'slow': 0,
        'avoid_until': 0.0,
        'attempt': 0,
        'pingpong': (not getattr(bomb, '_bst_ice_orb', False)
                     and not state.get('touring')),
        'ignore_node': None,
        'ignore_until': 0.0,
        'timed_out': False,
        'deflects': state.get('deflects', 0) + 1,
    })
    # Prevent a follow-up PunchHitMessage on this same swing from
    # re-triggering _launch_impact_bomb or double-deflecting.
    spaz._punched_nodes.add(bomb.node)
    bomb._bst_last_deflect = (node, bs.time())  # type: ignore[attr-defined]
    # The deflector is now the one it won't go off on, and gets the credit.
    bomb.owner = node
    if spaz.source_player is not None:
        bomb._source_player = spaz.source_player  # type: ignore[attr-defined]
    if back_to is not None:
        bomb._bst_levitate = True  # type: ignore[attr-defined]
        if not state.get('low'):
            _attach_fly_pass_mat(bomb)
    if (not getattr(bomb, '_bst_ice_orb', False)
            and not state.get('touring')
            and not state.get('low')):
        if back_to is not None:
            bomb._bst_unparriable = True  # type: ignore[attr-defined]
            bomb.hit_subtype = 'bsm_unparriable'
        else:
            bomb._bst_unparriable = False  # type: ignore[attr-defined]
            bomb.hit_subtype = 'normal'
    bomb.node.velocity = state['vel']
    _let_go(state, bomb)  # Knocked out of the rider's hands.

    if back_to is None and not getattr(bomb, '_bst_ice_orb', False):
        bomb._bst_flight = None  # type: ignore[attr-defined]
        if state.get('touring'):
            bomb.handlemessage(ExplodeMessage())
            return
    if getattr(bomb, '_bst_ice_orb', False) and back_to is None:
        bomb._bst_flight = None  # type: ignore[attr-defined]
        bomb.handlemessage(bs.DieMessage())
        return

    if (not getattr(bomb, '_bst_ice_orb', False)
            and not state.get('touring')
            and speed >= PANDA_SPEED and back_to is not None
            and not state.get('panda_done')):
        _start_panda(spaz, bomb, state)
        return

    dcol = _heat_color(speed, 1.0)
    _flash(bpos, dcol, 0.58, 0.9, 1.05, 0.15)
    _dark_ring(bpos, tuple(c * 0.45 for c in dcol), 2.8, 0.24, peak_opacity=0.60)
    if speed >= 26.0:
        _tint_nudge((1.07, 0.96, 0.92), 0.10)
    # Clean directional return spray fanned along the new heading.
    bs.emitfx(position=bpos, velocity=tuple(c * 13.0 for c in heading),
              count=30, scale=0.92, spread=0.15, chunk_type='spark')
    side, up = _perp_basis(heading)
    for i in range(16):
        ang = 2.0 * math.pi * i / 16
        out = tuple(side[k] * math.cos(ang) + up[k] * math.sin(ang)
                    for k in range(3))
        bs.emitfx(position=bpos,
                  velocity=tuple(out[k] * 7.2 + heading[k] * 2.2
                                 for k in range(3)),
                  count=1, scale=0.75, spread=0.02, chunk_type='spark')
    bs.emitfx(position=bpos, emit_type='distortion', spread=0.85)
    _shake(0.85)
    _snd('bsm_pingpong_fast' if speed >= PANDA_SPEED else 'bsm_pingpong_hit',
         1.0, bpos)
    if back_to is not None:
        _snd('activate_beep', 0.7, back_to.position)


def _parry_blast(bomb: Bomb, target: bs.Node) -> None:
    """A parry shield can't swallow this one: the ball shatters the shield and
    detonates straight through (its normal blast + all the charge it carries).
    The full-charge tour and ice orbs are unaffected: they still slip past a
    shield."""
    victim = target.getdelegate(Spaz) if target else None
    if (victim is not None
            and not getattr(target, 'invincible', False)
            and getattr(victim, '_ab_active', False)):
        pierce = getattr(Spaz, 'bsm_pierce_shield', None)
        if pierce is not None:
            pierce(victim)
        _break_shield(victim)
    bomb._bst_unparriable = True  # type: ignore[attr-defined]
    bomb.hit_subtype = 'bsm_unparriable'
    bomb._bst_flight = None  # type: ignore[attr-defined]
    if bomb.node:
        _snd('big_impact', 1.0, bomb.node.position)
    bomb.handlemessage(ExplodeMessage())


def _start_thrown_impact_skip(spaz: Spaz, bomb: Bomb, charge: float) -> None:
    """Thrown charged impact bomb (not punched): soft magnetic snap and
    kinetic ricochet bounce(s) off empty ground/walls toward nearby enemies."""
    bnode = bomb.node
    if not bnode:
        return
    bounces = (THROWN_IMPACT_BOUNCES_300 if charge >= MAX_CHARGE_TRIGGER
               else THROWN_IMPACT_BOUNCES)
    skip = {
        'bounces': bounces,
        'owner': spaz.node,
        'charge': charge,
        'last_bounce': -9.0,
    }
    bomb._bst_impact_skip = skip  # type: ignore[attr-defined]
    col = _color(spaz)

    def _on_skip_explode(bmb: Bomb, blast: Blast) -> None:
        if not blast.node or getattr(bmb, '_bst_homing', None) is not None:
            return
        pos = blast.node.position
        _ring(pos, _bright(col, 1.2), 4.6 if charge >= MAX_CHARGE_TRIGGER else 3.4, 0.3)
        _snd('bsm_impact_bounce', 0.85, pos)

    bomb.add_explode_callback(_on_skip_explode)

    def _snap_step() -> None:
        if (not bnode or getattr(bomb, '_exploded', False)
                or getattr(bomb, '_bst_homing', None) is not None
                or getattr(bomb, '_bst_impact_skip', None) is None):
            bomb._bst_skip_timer = None  # type: ignore[attr-defined]
            return
        bpos = bnode.position
        vel = bnode.velocity
        vdir, spd = _norm(vel)
        if spd < 2.0:
            return
        best = None
        best_d = THROWN_IMPACT_SNAP_RANGE
        owner = skip['owner']
        for other in _live_fighters():
            if other == owner:
                continue
            osp = other.getdelegate(Spaz)
            if osp is None or not _is_enemy(spaz, osp):
                continue
            to, d = _norm([other.position_center[k] - bpos[k]
                           for k in range(3)])
            if d < best_d and sum(to[k] * vdir[k] for k in range(3)) > 0.15:
                best_d = d
                best = other
        if best is not None:
            want, _ = _norm([best.position_center[k] - bpos[k]
                             for k in range(3)])
            new_dir = _turn_toward(vdir, want, 0.08)
            bnode.velocity = tuple(c * spd for c in new_dir)

    bomb._bst_skip_timer = bs.Timer(  # type: ignore[attr-defined]
        0.04, _snap_step, repeat=True
    )


def _impact_skip_bounce(bomb: Bomb, bpos: Sequence[float]) -> bool:
    """Ricochet a thrown charged impact bomb off empty surfaces toward foes."""
    skip = getattr(bomb, '_bst_impact_skip', None)
    bnode = bomb.node
    if skip is None or not bnode or skip['bounces'] <= 0:
        return False
    now = bs.time()
    if now - skip['last_bounce'] < 0.08:
        return True
    owner = skip['owner']
    spaz = owner.getdelegate(Spaz) if owner else None
    # If an enemy is already right in blast range, explode immediately!
    best = None
    best_d = THROWN_IMPACT_SEEK_RANGE
    for node in _live_fighters():
        if node == owner:
            continue
        osp = node.getdelegate(Spaz)
        if osp is None or (spaz is not None and not _is_enemy(spaz, osp)):
            continue
        d = math.dist(node.position_center, bpos)
        if d < 1.8:
            return False  # Enemy right here: let it blow up now.
        if d < best_d:
            best_d = d
            best = node

    skip['bounces'] -= 1
    skip['last_bounce'] = now
    _unleash(bnode)
    if best is not None:
        flat, _ = _norm((best.position_center[0] - bpos[0], 0.0,
                         best.position_center[2] - bpos[2]))
        spd = 11.5 if skip['charge'] >= MAX_CHARGE_TRIGGER else 9.5
        vy = max(5.0, min(8.0, 5.0 + (best.position_center[1] - bpos[1]) * 1.2))
        bnode.velocity = (flat[0] * spd, vy, flat[2] * spd)
    else:
        vel = bnode.velocity
        bnode.velocity = (vel[0] * 0.9, max(5.5, abs(vel[1]) * 0.8 + 4.0),
                          vel[2] * 0.9)
    col = _clamp_hdr(_color(spaz) if spaz is not None else (0.98, 0.62, 0.18), 1.0)
    _flash(bpos, col, 0.45, 0.72, 0.9, 0.16)
    _dark_ring(bpos, tuple(c * 0.42 for c in col), 2.7, 0.26, peak_opacity=0.60)
    _ring(bpos, col, 2.5, 0.22, peak_opacity=0.44)
    bs.emitfx(position=bpos, velocity=(0, 3.8, 0), count=18, scale=0.72,
              spread=0.45, chunk_type='spark')
    bs.emitfx(position=bpos, count=1, emit_type='tendrils',
              tendril_type='thin_smoke')
    _snd('bsm_impact_bounce', 0.95, bpos)
    return True


def _implosion_pull(pos: Sequence[float], owner: bs.Node | None,
                    radius: float, force: float, col: Sequence[float]) -> None:
    """Short sharp inward suction tug on a charged normal bomb blast."""
    for node in bs.getnodes():
        if (not node or node == owner
                or node.getnodetype() not in ('spaz', 'prop', 'bomb')):
            continue
        opos = (node.position_center if node.getnodetype() == 'spaz'
                else node.position)
        to_center, dist = _norm([pos[k] - opos[k] for k in range(3)])
        if dist < 0.08 or dist > radius:
            continue
        if node.getnodetype() == 'spaz':
            victim = node.getdelegate(Spaz)
            if (victim is None or not victim.is_alive()
                    or getattr(victim, '_ab_active', False)
                    or getattr(victim, 'shield', None) is not None
                    or getattr(node, 'invincible', False)):
                continue
            scale = 1.0
        else:
            scale = 0.45
        if dist < 0.7:
            tug = force * scale * (dist / 0.7) * 0.45
        else:
            tug = force * scale * (0.45 + 0.55 * min(1.0, dist / radius))
        node.handlemessage(
            'impulse', opos[0], opos[1], opos[2], 0.0, 0.0, 0.0,
            tug, tug * 0.08, 0.0, 0,
            to_center[0], to_center[1] + 0.24, to_center[2],
        )

    # 3 staggered collapsing vacuum rings (opaque dark ink -> steel blue -> slate).
    outer_col = (0.14, 0.22, 0.36)
    mid_col = (0.28, 0.48, 0.78)
    core_col = (0.68, 0.80, 0.96)
    for delay, r_mul, rcol, op in (
        (0.0, 1.55, outer_col, 0.82),
        (0.03, 1.15, mid_col, 0.78),
        (0.06, 0.72, core_col, 0.68),
    ):
        ring = bs.newnode(
            'locator',
            attrs={'shape': 'circleOutline', 'position': pos,
                   'color': rcol, 'opacity': 0.0 if delay else op,
                   'draw_beauty': True, 'additive': False},
        )
        bs.animate_array(
            ring, 'size', 1,
            {0.0: [radius * r_mul], delay: [radius * r_mul], 0.22 + delay: [0.12]},
        )
        bs.animate(
            ring, 'opacity',
            {0.0: 0.0 if delay else op, delay: op, 0.17 + delay: op * 0.75,
             0.22 + delay: 0.0},
        )
        bs.timer(0.26 + delay, bs.CallStrict(_safe_del, ring))

    _tint_nudge((0.86, 0.90, 1.05), 0.16)
    try:
        bs.emitfx(position=pos, count=1, emit_type='distortion', spread=1.6)
        bs.emitfx(position=pos, velocity=(0.0, 0.8, 0.0), count=3,
                  emit_type='tendrils', tendril_type='thin_smoke')
    except Exception:
        pass

    scorch_size = 1.9 if radius > 6.0 else 1.4
    try:
        scorch = bs.newnode(
            'scorch',
            attrs={
                'position': pos,
                'size': scorch_size,
                'big': False,
                'color': (0.08, 0.10, 0.16),
            },
        )
    except Exception:
        scorch = bs.newnode(
            'scorch', attrs={'position': pos, 'size': scorch_size, 'big': False}
        )
    bs.animate(scorch, 'presence', {0.0: 0.95, 2.5: 0.8, 8.0: 0.0})
    bs.timer(8.05, bs.CallStrict(_safe_del, scorch))
    rim = bs.newnode(
        'locator',
        attrs={'shape': 'circleOutline', 'position': pos,
               'color': (0.36, 0.56, 0.84), 'opacity': 0.55,
               'size': [scorch_size * 0.98], 'draw_beauty': True,
               'additive': False},
    )
    bs.animate(rim, 'opacity', {0.0: 0.55, 1.1: 0.0})
    bs.timer(1.15, bs.CallStrict(_safe_del, rim))

    light = bs.newnode(
        'light',
        attrs={'position': pos, 'color': mid_col, 'radius': 2.0,
               'intensity': 0.45, 'lights_volumes': True,
               'volume_intensity_scale': 0.42},
    )
    bs.animate(light, 'radius', {0: 2.0, 0.24: 0.18})
    bs.animate(light, 'intensity', {0: 0.45, 0.24: 0.0})
    bs.timer(0.28, bs.CallStrict(_safe_del, light))

    n_streaks = 24
    for i in range(n_streaks):
        ang = 2.0 * math.pi * i / n_streaks
        sr = radius * 0.78
        sp = (pos[0] + math.cos(ang) * sr, pos[1] + 0.30,
              pos[2] + math.sin(ang) * sr)
        in_v = (-math.cos(ang) * 16.0, -0.7, -math.sin(ang) * 16.0)
        bs.emitfx(position=sp, velocity=in_v, count=2,
                  scale=0.62, spread=0.06,
                  chunk_type='spark' if i % 2 == 0 else 'rock')

    _shake(0.95 if radius > 6.0 else 0.65)
    _snd('bsm_implosion_pull', 1.0, pos)


def _shrapnel_tracer(frag: Bomb) -> None:
    """Brief micro-spark / thin-smoke trail following a shrapnel fragment."""
    fnode = frag.node
    if not fnode:
        return
    tstate = {'step': 0}
    holder: list = []
    act = bs.getactivity(doraise=False)
    act_ref = weakref.ref(act) if act is not None else None

    def _tick() -> None:
        stopping = False
        try:
            tstate['step'] += 1
            cur = bs.getactivity(doraise=False)
            if (
                not fnode
                or getattr(frag, '_exploded', False)
                or tstate['step'] > 12
                or (act_ref is not None and cur is not act_ref())
            ):
                stopping = True
                return
            fpos = fnode.position
            bs.emitfx(position=fpos, velocity=(0.0, 0.3, 0.0), count=1,
                      scale=0.36, spread=0.05, chunk_type='spark')
            if tstate['step'] % 2 == 0:
                bs.emitfx(position=fpos, count=1, emit_type='tendrils',
                          tendril_type='thin_smoke')
        except Exception:
            stopping = True
        finally:
            if stopping and holder:
                _FX_TIMERS.discard(holder[0])

    holder.append(bs.Timer(0.04, _tick, repeat=True))
    _FX_TIMERS.add(holder[0])


def _attach_normal_charged(spaz: Spaz, bomb: Bomb, charge: float) -> None:
    """Thrown charged normal bomb: implosion suction tug + shrapnel burst."""
    bnode = bomb.node
    if not bnode:
        return
    col = _color(spaz)
    hot = _bright(col, 1.2)
    is_300 = charge >= MAX_CHARGE_TRIGGER
    owner = spaz.node
    source = spaz.source_player

    for delay, rad in ((0.7, 1.8), (1.4, 2.2), (2.1, 2.6)):
        def _pulse(r: float = rad) -> None:
            if bnode and not getattr(bomb, '_exploded', False):
                _ring(bnode.position, hot, r, 0.22)
        bs.timer(delay, _pulse)

    def _on_normal_explode(bmb: Bomb, blast: Blast) -> None:
        if not blast.node:
            return
        pos = blast.node.position
        pull_r = (THROWN_NORMAL_PULL_RADIUS_300 if is_300
                  else THROWN_NORMAL_PULL_RADIUS)
        pull_f = (THROWN_NORMAL_PULL_FORCE_300 if is_300
                  else THROWN_NORMAL_PULL_FORCE)
        _implosion_pull(pos, owner, pull_r, pull_f, col)
        bs.timer(0.22, bs.CallStrict(_snd, 'bsm_normal_charged_blast',
                                     0.55, pos))
        count = (THROWN_NORMAL_SHRAPNEL_300 if is_300
                 else THROWN_NORMAL_SHRAPNEL)
        base_ang = random.uniform(0.0, 2.0 * math.pi)
        for i in range(count):
            ang = base_ang + 2.0 * math.pi * i / count
            vx, vz = math.cos(ang) * 7.5, math.sin(ang) * 7.5
            frag = Bomb(
                position=(pos[0] + math.cos(ang) * 0.35, pos[1] + 0.4,
                          pos[2] + math.sin(ang) * 0.35),
                velocity=(vx, 4.2, vz),
                bomb_type='impact',
                blast_radius=1.4,
                bomb_scale=0.45,
                source_player=source,
                owner=owner,
            ).autoretain()
            frag._bst_shrapnel = True  # type: ignore[attr-defined]
            frag.arm()
            _shrapnel_tracer(frag)
            bs.timer(0.32, bs.WeakCallStrict(frag.handlemessage,
                                             ExplodeMessage()))

    bomb.add_explode_callback(_on_normal_explode)


def _shrapnel_pop(frag: Bomb) -> None:
    """Shrapnel fragment from a charged normal bomb: small flat-damage blast."""
    if getattr(frag, '_exploded', False) or not frag.node:
        return
    frag._exploded = True  # pylint: disable=protected-access
    pos = frag.node.position
    source = frag.get_source_player(bs.Player)
    owner = frag.owner
    blast_r = 1.4
    for node in bs.getnodes():
        if not node or node == owner or node.getnodetype() != 'spaz':
            continue
        opos = node.position_center
        away, dist = _norm([opos[k] - pos[k] for k in range(3)])
        if dist > blast_r:
            continue
        victim = node.getdelegate(Spaz)
        if (victim is not None
                and not getattr(victim, '_ab_active', False)
                and victim.shield is None
                and not getattr(node, 'invincible', False)):
            node.handlemessage(
                'impulse', pos[0], pos[1], pos[2], 0.0, 0.0, 0.0,
                220.0, 20.0, 0.0, 0, away[0], away[1] + 0.3, away[2],
            )
        node.handlemessage(
            bs.HitMessage(
                pos=opos,
                source_player=bs.existing(source),
                force_direction=away,
                flat_damage=THROWN_NORMAL_SHRAPNEL_DMG,
                hit_type='explosion',
                hit_subtype='normal',
            )
        )
    expl = bs.newnode('explosion', attrs={
        'position': pos, 'radius': 0.58, 'color': (0.95, 0.48, 0.14)})
    bs.timer(1.0, bs.CallStrict(_safe_del, expl))
    bs.emitfx(position=pos, velocity=(0, 2.8, 0), count=14, scale=0.65,
              spread=0.38, chunk_type='spark')
    bs.emitfx(position=pos, velocity=(0, 2.2, 0), count=6, scale=0.52,
              spread=0.32, chunk_type='metal')
    _snd('explosion01', 0.65, pos)
    frag.handlemessage(bs.DieMessage())


def _unleash(node: bs.Node) -> None:
    """Bombs are capped at about 10 m/s by the engine (prop max_speed):
    lift it for anything we fly ourselves, or it never gets faster."""
    try:
        node.max_speed = 200.0
    except Exception:
        pass


def _speed_label(bomb: Bomb, speed: float) -> None:
    """Its speed over the ball, all the way."""
    text = f'{speed:.0f} м/с'
    label = getattr(bomb, '_bst_speed_text', None)
    try:
        if label is None or not label:
            bnode = bomb.node
            above = bs.newnode('math', owner=bnode, attrs={
                'input1': (0.0, 0.6, 0.0), 'operation': 'add'})
            bnode.connectattr('position', above, 'input2')
            label = bs.newnode('text', owner=bnode, attrs={
                'text': text, 'in_world': True, 'h_align': 'center',
                'flatness': 1.0, 'shadow': 1.0, 'scale': 0.011,
                'color': _speed_color(speed)})
            above.connectattr('output', label, 'position')
            bomb._bst_speed_text = label  # type: ignore[attr-defined]
        elif label.text != text:
            label.text = text
            label.color = _speed_color(speed)
    except Exception:
        pass  # Only a label: never in the way of the ball.


def _speed_color(speed: float) -> tuple[float, float, float]:
    """White when slow, through yellow to red at top speed."""
    frac = max(0.0, min(1.0, (speed - IMPACT_SPEED)
                        / (DEFLECT_MAX_SPEED - IMPACT_SPEED)))
    return (1.0, 1.0 - 0.75 * frac, 1.0 - frac)


def _live_fighters() -> list[bs.Node]:
    out = []
    for node in bs.getnodes():
        if not node or node.getnodetype() != 'spaz':
            continue
        spaz = node.getdelegate(Spaz)
        if spaz is not None and spaz.is_alive():
            out.append(node)
    return out


def _next_in_round(state: dict, after: bs.Node) -> bs.Node | None:
    """Who the ball goes to once `after` returns it: the next one round
    (1 → 2 → 3 → … → 1), skipping the dead and the deflector's own team.
    With two fighters that's simply back and forth."""
    order: list = state.setdefault('order', [])
    if after not in order:
        order.append(after)
    # Newcomers join the round in random order (not just the nearest).
    rest = [n for n in _live_fighters() if n not in order]
    random.shuffle(rest)
    order.extend(rest)
    me = after.getdelegate(Spaz)
    start = order.index(after)
    for step in range(1, len(order)):
        node = order[(start + step) % len(order)]
        other = node.getdelegate(Spaz) if node else None
        if other is None or not other.is_alive():
            continue
        if me is None or _is_enemy(me, other):
            return node
    return None


# The ball's current target's name pulses red, the next one round (who
# should get ready) glows yellow. One keeper per game looks after all balls
# and puts names back once nobody's after them.
_MARK_TARGET = ((1.0, 0.15, 0.1), (1.0, 0.65, 0.55))
_MARK_NEXT = (1.0, 0.85, 0.15)
_MARK_TICK = 0.1


def _track_ball(bomb: Bomb) -> None:
    try:
        activity = bs.getactivity()
        keeper = activity.customdata.get('bsm_ball_marks')
        if keeper is None:
            keeper = {
                'balls': [],
                'orig': {},
                'reticles': {},
                'time': 0.0,
                'timer': None,
            }
            activity.customdata['bsm_ball_marks'] = keeper
        if not any(ref() is bomb for ref in keeper['balls']):
            keeper['balls'].append(weakref.ref(bomb))
        if keeper['timer'] is None:
            keeper['timer'] = bs.Timer(
                _MARK_TICK, bs.CallStrict(_marks_tick, keeper), repeat=True)
        _marks_tick(keeper)
    except Exception:
        pass  # Only cosmetics: never in the way of the ball itself.


def _peek_next_in_round(state: dict, after: bs.Node) -> bs.Node | None:
    """Read-only peek at the next living enemy in round (for HUD name tint)."""
    order: list = state.get('order', [])
    if after not in order:
        return None
    me = after.getdelegate(Spaz)
    start = order.index(after)
    for step in range(1, len(order)):
        node = order[(start + step) % len(order)]
        other = node.getdelegate(Spaz) if node else None
        if other is not None and other.is_alive() and (
            me is None or _is_enemy(me, other)
        ):
            return node
    return None


def _marks_tick(keeper: dict) -> None:
    keeper['time'] += _MARK_TICK
    roles: dict = {}
    balls = []
    for ref in keeper['balls']:
        bomb = ref()
        state = getattr(bomb, '_bst_homing', None)
        if (state is None or not bomb.node
                or getattr(bomb, '_exploded', False)
                or getattr(bomb, '_bst_flight', None) is None):
            continue
        balls.append(ref)
        target = state.get('target')
        if not target:
            continue
        upcoming = _peek_next_in_round(state, target)
        if upcoming and upcoming not in roles:
            roles[upcoming] = 'next'
        roles[target] = 'target'
    keeper['balls'] = balls
    orig = keeper['orig']
    reticles = keeper.setdefault('reticles', {})
    wave = 0.5 + 0.5 * math.sin(keeper['time'] * 14.0)
    hot, soft = _MARK_TARGET
    for node, role in roles.items():
        if not node:
            continue
        if node not in orig:
            orig[node] = (node.name, node.name_color)
            if not node.name:
                node.name = '●'  # Nameless (bots): a dot to light up.
        node.name_color = (tuple(h + (s - h) * wave for h, s in zip(hot, soft))
                           if role == 'target' else _MARK_NEXT)
        if role == 'target':
            ret = reticles.get(node)
            if ret is None or not ret:
                ret = bs.newnode(
                    'locator',
                    owner=node,
                    attrs={
                        'shape': 'circleOutline',
                        'color': (0.95, 0.22, 0.14),
                        'opacity': 0.68,
                        'draw_beauty': True,
                        'additive': False,
                    },
                )
                node.connectattr('position', ret, 'position')
                bs.animate_array(
                    ret,
                    'size',
                    1,
                    {0: [1.45], 0.42: [0.98], 0.84: [1.45]},
                    loop=True,
                )
                reticles[node] = ret
            ret.color = (
                0.96,
                0.18 + 0.34 * wave,
                0.10 + 0.06 * wave,
            )
    for node in list(reticles):
        if roles.get(node) != 'target':
            _safe_del(reticles.pop(node, None))
    for node in list(orig):
        if node in roles:
            continue
        name, color = orig.pop(node)
        if node:
            node.name = name
            node.name_color = color
    if not balls and not orig and not reticles:
        keeper['timer'] = None


def _seg_hit_t(a: Sequence[float], b: Sequence[float], p: Sequence[float],
               radius: float) -> float | None:
    """How far along a-b (0..1) it first comes within radius of p, if at
    all."""
    d = [b[k] - a[k] for k in range(3)]
    f = [a[k] - p[k] for k in range(3)]
    qa = sum(c * c for c in d)
    qc = sum(c * c for c in f) - radius * radius
    if qc <= 0.0:
        return 0.0  # Already inside at the start.
    if qa < 1e-12:
        return None
    qb = 2.0 * sum(d[k] * f[k] for k in range(3))
    disc = qb * qb - 4.0 * qa * qc
    if disc < 0.0:
        return None
    t = (-qb - math.sqrt(disc)) / (2.0 * qa)
    return t if 0.0 <= t <= 1.0 else None


def _turn_toward(cur: Sequence[float], want: Sequence[float],
                 max_angle: float) -> tuple[float, float, float]:
    """Rotate a heading toward another by at most max_angle radians."""
    cos = max(-1.0, min(1.0, sum(a * b for a, b in zip(cur, want))))
    angle = math.acos(cos)
    if angle <= max_angle:
        return tuple(want)
    frac = max_angle / angle
    return _norm([a + (b - a) * frac for a, b in zip(cur, want)])[0]


def _perp_basis(fwd: Sequence[float]) -> tuple[tuple, tuple]:
    side, slen = _norm((-fwd[2], 0.0, fwd[0]))
    if slen < 1e-4:
        side = (1.0, 0.0, 0.0)
    up = (side[1] * fwd[2] - side[2] * fwd[1],
          side[2] * fwd[0] - side[0] * fwd[2],
          side[0] * fwd[1] - side[1] * fwd[0])
    return side, up


def _ball_turn_rate(speed: float) -> float:
    return max(BALL_TURN, speed / BALL_TURN_RADIUS)


def _arc_heading(start: Sequence[float], toward: bs.Node,
                 wish: Sequence[float], speed: float) -> tuple:
    """The way the ball leaves (wish), but never so far off that its soft
    arc can't reach the target."""
    aim, dist = _norm((toward.position[0] - start[0], 0.0,
                       toward.position[2] - start[2]))
    wish, wlen = _norm((wish[0], 0.0, wish[2]))
    if dist < 1e-4:
        return wish if wlen > 1e-4 else (1.0, 0.0, 0.0)
    if wlen < 1e-4:
        return aim
    # An arc of radius R through a target d away leaving at angle a to it
    # needs d >= 2 R sin(a); keep a margin.
    radius = speed / _ball_turn_rate(speed)
    limit = math.asin(min(1.0, 0.45 * dist / radius))
    diff = math.atan2(aim[0] * wish[2] - aim[2] * wish[0],
                      aim[0] * wish[0] + aim[2] * wish[2])
    return _turn_flat(aim, max(-limit, min(limit, diff)))


def _hit_heading(spaz: Spaz, toward: bs.Node, start: Sequence[float],
                 speed: float) -> tuple:
    """Ball game: the ball leaves the way it was hit - where a player was
    facing, a bot's somewhat to one side - and curves round to the next
    one from there."""
    if getattr(spaz, 'bsm_team', None) is None:
        wish = _look_dir(spaz)
    else:
        pos = spaz.node.position
        wish = _turn_flat(
            _norm((toward.position[0] - pos[0], 0.0,
                   toward.position[2] - pos[2]))[0],
            math.radians(random.uniform(-BALL_HIT_SPREAD, BALL_HIT_SPREAD)))
    return _arc_heading(start, toward, wish, speed)


def _catch(spaz: Spaz, bomb: Bomb) -> None:
    """Ball game: someone caught it - it flies on to the next one round
    after them, hauling them along to smash it into them."""
    state = bomb._bst_homing  # type: ignore[attr-defined]
    node = spaz.node
    bnode = bomb.node
    if state.get('rider') == node or state.get('catching'):
        return
    onward = _next_in_round(state, node)
    if onward is None:
        return
    _let_go(state, bomb)  # Snatched from whoever was riding it.
    prev_rider = state.get('rider')
    state['rider'] = node
    state['catching'] = True
    try:
        if node.hold_node != bnode:
            spaz._pick_up(bnode)
    finally:
        state['catching'] = False
    if node.hold_node != bnode:
        state['rider'] = prev_rider
        return
    speed = state['speed']
    heading = _hit_heading(spaz, onward, bnode.position, speed)
    state.update({
        'target': onward,
        'sender': node,
        'rider': node,
        'deflects': state.get('deflects', 0) + 1,
        'time': 0.0,
        'dir': heading,
        'vel': tuple(c * speed for c in heading),
        'last': bnode.position,
    })
    bomb.owner = node
    if spaz.source_player is not None:
        bomb._source_player = spaz.source_player  # type: ignore[attr-defined]
    bnode.velocity = state['vel']
    pos = bnode.position
    bs.emitfx(position=pos, velocity=tuple(c * 6.0 for c in heading),
              count=20, scale=0.8, spread=0.3, chunk_type='spark')
    _popup_text('ПОЙМАЛ!', node.position, _bright(_color(spaz), 1.0))
    _seq(pos, (0, 'swip2', 0.9), (0, 'impact_hard', 0.6),
         (0.05, 'activate_beep', 0.7))


def _let_go(state: dict, bomb: Bomb) -> None:
    """Whoever was riding the ball lets go of it."""
    rider = state.get('rider')
    state['rider'] = None
    if rider and bomb.node and rider.hold_node == bomb.node:
        rider.hold_node = None


def _turn_flat(vec: Sequence[float], angle: float) -> tuple:
    """A level heading turned by angle radians."""
    ca, sa = math.cos(angle), math.sin(angle)
    return (vec[0] * ca - vec[2] * sa, 0.0, vec[0] * sa + vec[2] * ca)


def _low_fly(bomb: Bomb, bnode: bs.Node, state: dict, speed: float) -> None:
    """The ball game's ball: glides at chest height (never up high) and
    swings round to its target in a soft arc."""
    target = state['target']
    bpos = bnode.position
    rider = state.get('rider')
    if rider is not None and (not rider or rider.hold_node != bnode):
        state['rider'] = rider = None  # Thrown or dropped: flies on alone.
    if rider is not None:
        speed *= BALL_RIDE_BOOST  # Hauling someone along.
    tpos = target.position_center
    cur = state['dir']
    cur, clen = _norm((cur[0], 0.0, cur[2]))
    want, wlen = _norm((tpos[0] - bpos[0], 0.0, tpos[2] - bpos[2]))
    if clen < 1e-4:
        cur = want
    if wlen > 1e-4:
        # Signed angle to the target, turned by no more than the soft rate
        # (quicker only if it got past them or is against a wall).
        diff = math.atan2(cur[0] * want[2] - cur[2] * want[0],
                          cur[0] * want[0] + cur[2] * want[2])
        rate = _ball_turn_rate(speed)
        if abs(diff) > math.pi / 2.0 or bs.time() - getattr(
                bomb, '_bst_bump_time', -9.0) < 0.15:
            rate *= 2.0
        step = rate * _TICK
        cur = _turn_flat(cur, max(-step, min(step, diff)))
    state['dir'] = cur
    # Height: eases to the target's chest, gently.
    climb = max(-3.0, min(3.0, (tpos[1] + 0.1 - bpos[1]) * 4.0))
    state['spin'] = state.get('spin', 0.0) + SPIRAL_RATE * _TICK
    wobble = math.sin(state['spin']) * SPIRAL_RADIUS * SPIRAL_RATE * 0.5
    vel = (cur[0] * speed - cur[2] * wobble, climb,
           cur[2] * speed + cur[0] * wobble)
    state['vel'] = vel
    state['last'] = bpos
    bnode.velocity = vel
    low_tick = int(state.get('low_tick', 0)) + 1
    state['low_tick'] = low_tick
    bs.emitfx(position=bpos, velocity=tuple(-c * 3.0 for c in cur),
              count=2 + int(speed / 8.0), scale=1.0, spread=0.12,
              chunk_type='spark')
    if int(state['spin'] * 3) % 2 == 0:
        bs.emitfx(position=bpos, velocity=(0, 0.5, 0), count=1, scale=0.7,
                  spread=0.05, chunk_type='sweat')
    # Ball game dust ribbon under fast rallies (5+ deflects).
    if state.get('deflects', 0) >= 5 and low_tick % 3 == 0:
        bs.emitfx(
            position=(bpos[0], bpos[1] - 0.85, bpos[2]),
            velocity=(-cur[0] * 1.2, 0.65, -cur[2] * 1.2),
            count=1,
            scale=0.46,
            spread=0.18,
            chunk_type='rock' if low_tick % 6 == 0 else 'sweat',
        )


def _pingpong_fly(bomb: Bomb, bnode: bs.Node, state: dict,
                  want: Sequence[float], speed: float) -> None:
    """A knocked-back ball: smooth turns only, a gentle even spiral,
    speed-tiered Mach trail. Bumping into floors/walls eases it upward."""
    if state.get('low') and state.get('target') is not None:
        _low_fly(bomb, bnode, state, speed)
        return
    # Faster ball, tighter turns (so it never sails past at 40+ m/s); on
    # the final approach it simply flies straight in - it's lined up by then.
    turn = max(PINGPONG_TURN, speed / 3.0) * _TICK
    target = state['target']
    near = target is not None and math.dist(
        target.position_center, bnode.position) < speed * 0.3
    heading = tuple(want) if near else _turn_toward(state['dir'], want, turn)
    if bs.time() - getattr(bomb, '_bst_bump_time', -9.0) < 0.15:
        # Against a wall or the floor (even on the final approach): ease up
        # and over it.
        climb, _ = _norm((heading[0], heading[1] + 0.8, heading[2]))
        heading = climb if near else _turn_toward(heading, climb, turn)
    state['dir'] = heading
    state['spin'] = state.get('spin', 0.0) + SPIRAL_RATE * _TICK
    side, up = _perp_basis(heading)
    ca, sa = math.cos(state['spin']), math.sin(state['spin'])
    swirl = SPIRAL_RADIUS * SPIRAL_RATE
    vel = tuple(heading[k] * speed + (side[k] * -sa + up[k] * ca) * swirl
                for k in range(3))
    state['vel'] = vel
    state['last'] = bnode.position
    bnode.velocity = vel
    bpos = bnode.position
    pp_tick = int(state.get('pp_tick', 0)) + 1
    state['pp_tick'] = pp_tick

    # Tight light whose color physically heats up with speed (12 -> 36 m/s).
    sender = state.get('sender')
    sender_spaz = sender.getdelegate(Spaz) if sender else None
    if speed >= 20.0:
        hcol = _heat_color(speed, 0.98)
    elif sender_spaz is not None:
        hcol = _clamp_hdr(_bright(_color(sender_spaz), 0.92), 1.0)
    else:
        hcol = (0.95, 0.82, 0.48)
    tlight = state.get('trail_light')
    if tlight is None or not tlight:
        tlight = bs.newnode(
            'light',
            owner=bnode,
            attrs={
                'color': hcol,
                'radius': 0.24,
                'intensity': 0.34,
                'height_attenuated': False,
                'lights_volumes': True,
                'volume_intensity_scale': 0.38,
            },
        )
        bnode.connectattr('position', tlight, 'position')
        state['trail_light'] = tlight
    else:
        tlight.color = hcol
        tlight.intensity = min(0.58, 0.30 + (speed - 12.0) * 0.012)

    if speed < 20.0:
        # 12-19 m/s: crisp dotted spark trail.
        if pp_tick % 2 == 0:
            bs.emitfx(position=bpos, velocity=tuple(-c * 2.5 for c in heading),
                      count=2, scale=0.75, spread=0.08, chunk_type='spark')
        if pp_tick % 4 == 0:
            bs.emitfx(position=bpos, velocity=(0, 0.4, 0), count=1,
                      scale=0.55, spread=0.04, chunk_type='sweat')
    else:
        # 20-36 m/s: heated corkscrew vapor & spark ribbon.
        hspin = state['spin'] * 2.8
        for phase, chunk in ((0.0, 'spark'), (math.pi, 'sweat')):
            ha, hb = math.cos(hspin + phase), math.sin(hspin + phase)
            off = tuple((side[k] * ha + up[k] * hb) * 0.24 for k in range(3))
            bs.emitfx(position=tuple(bpos[k] + off[k] for k in range(3)),
                      velocity=tuple(-heading[k] * 2.6 + off[k] * 2.5
                                     for k in range(3)),
                      count=2 if chunk == 'spark' else 1,
                      scale=0.76 if chunk == 'spark' else 0.58,
                      spread=0.05, chunk_type=chunk)
        if pp_tick % 3 == 0:
            bs.emitfx(position=bpos, count=1, emit_type='tendrils',
                      tendril_type='thin_smoke')
        # 28-36 m/s: ember-crimson Mach vapor rings trailing directly behind.
        now = bs.time()
        if speed >= 28.0 and now - state.get('last_mach', -9.0) >= 0.16:
            state['last_mach'] = now
            mpos = tuple(bpos[k] - heading[k] * 0.28 for k in range(3))
            _ring(mpos, hcol, 1.55, 0.20, peak_opacity=0.48, start_size=0.25)


def _cone_blast(bomb: Bomb) -> None:
    """A ball that's been knocked back and forth goes off as a powerful
    blast cone in the direction it flew, at whoever failed to return it."""
    bomb._exploded = True  # pylint: disable=protected-access
    bomb._bst_flight = None  # type: ignore[attr-defined]
    bnode = bomb.node
    if not bnode:
        return
    state = bomb._bst_homing  # type: ignore[attr-defined]
    pos = bnode.position
    # Level on the ground: a ball that dives in from above still blasts on
    # past them, not into the floor. (In mid-air on Happy Thoughts it
    # keeps the angle it flew in at.)
    fly = state.get('dir', (1.0, 0.0, 0.0))
    target = state.get('target')
    victim = target.getdelegate(Spaz) if target else None
    tilt = 1.0 if getattr(victim, 'fly', False) else 0.0
    fwd, flen = _norm((fly[0], fly[1] * tilt, fly[2]))
    if flen < 0.2:
        fwd = (1.0, 0.0, 0.0)
    damage = CONE_DAMAGE + _bomb_charge(bomb)
    min_cos = math.cos(math.radians(CONE_ANGLE / 2.0))
    source = bomb.get_source_player(bs.Player)
    sender = state.get('sender')
    for other in bs.getnodes():
        if (not other or other == sender
                or other.getnodetype() not in ('spaz', 'prop', 'bomb')
                or other == bnode):
            continue
        opos = (other.position_center if other.getnodetype() == 'spaz'
                else other.position)
        to, dist = _norm([a - b for a, b in zip(opos, pos)])
        inside = dist < 0.8 or (
            dist <= CONE_LENGTH
            and sum(a * b for a, b in zip(to, fwd)) >= min_cos)
        if not inside:
            continue
        power = 1.0 - 0.5 * min(1.0, dist / CONE_LENGTH)
        push = fwd if dist < 0.8 else to
        other_spaz = (other.getdelegate(Spaz)
                      if other.getnodetype() == 'spaz' else None)
        shielded = other_spaz is not None and (
            other_spaz.shield is not None
            or getattr(other_spaz, '_ab_active', False)
        )
        if not shielded and not getattr(other, 'invincible', False):
            other.handlemessage(
                'impulse', opos[0], opos[1], opos[2], 0.0, 0.0, 0.0,
                1800.0 * power, 120.0 * power, 0.0, 0,
                push[0], push[1] + 0.35, push[2],
            )
        if other.getnodetype() == 'spaz':
            other.handlemessage(
                bs.HitMessage(
                    pos=opos,
                    source_player=bs.existing(source),
                    force_direction=push,
                    flat_damage=damage * power,
                    hit_type='explosion',
                    hit_subtype='bsm_unparriable',
                )
            )
    # Focused forward plasma-fire cone (gold core -> molten orange -> crimson soot).
    cone_cols = ((0.98, 0.84, 0.34), (0.98, 0.52, 0.14), (0.92, 0.24, 0.10))
    _dark_ring(pos, (0.42, 0.12, 0.06), 4.6, 0.32, peak_opacity=0.68)
    _tint_nudge((1.09, 0.96, 0.88), 0.14)
    for i in range(7):
        along = 0.4 + i * CONE_LENGTH / 7.0
        ccol = cone_cols[min(2, i * 3 // 7)]
        bs.timer(0.022 * i, bs.CallStrict(
            _cone_fire, tuple(pos[k] + fwd[k] * along for k in range(3)),
            0.5 + 0.22 * i, ccol))
    side, up = _perp_basis(fwd)
    spread = math.tan(math.radians(CONE_ANGLE / 2.0))
    for _ in range(18):
        ang = random.uniform(0.0, 2.0 * math.pi)
        rad = random.uniform(0.0, spread)
        ray = _norm([fwd[k] + (side[k] * math.cos(ang) + up[k]
                               * math.sin(ang)) * rad for k in range(3)])[0]
        bs.emitfx(position=pos, velocity=tuple(c * 24.0 for c in ray),
                  count=6, scale=1.08, spread=0.05, chunk_type='spark')
    bs.emitfx(position=pos, emit_type='distortion', spread=2.2 * FX_STRENGTH)
    scorch = bs.newnode('scorch', attrs={'position': pos, 'size': 1.5,
                                         'big': False})
    bs.animate(scorch, 'presence', {3.0: 1.0, 10.0: 0.0})
    bs.timer(10.0, bs.CallStrict(_safe_del, scorch))
    _shake(2.9)
    _snd('bsm_cone_blast', 1.0, pos)
    bomb.handlemessage(bs.DieMessage())


def _cone_fire(pos: Sequence[float], radius: float,
               color: Sequence[float] = (0.98, 0.52, 0.14)) -> None:
    expl = bs.newnode('explosion', attrs={
        'position': pos, 'radius': radius, 'color': _clamp_hdr(color, 1.0)})
    bs.timer(1.0, bs.CallStrict(_safe_del, expl))
    lt = bs.newnode('light', attrs={
        'position': pos, 'color': _clamp_hdr(color, 1.0),
        'radius': max(0.8, radius * 0.9), 'intensity': 0.42,
        'height_attenuated': False, 'lights_volumes': True,
        'volume_intensity_scale': 0.36})
    bs.animate(lt, 'intensity', {0.0: 0.42, 0.3: 0.0})
    bs.timer(0.35, bs.CallStrict(_safe_del, lt))


def _panda_vignette_on(gnode: bs.Node) -> bool:
    """Apply a restrained muted-gold vignette during Panda Inner Peace."""
    gs = _gstate()
    if not gnode or gs['nuke_active']:
        return False
    count = int(gs['panda_v_count'])
    if count <= 0:
        if_orig = gs['if_orig']
        if if_orig is not None:
            orig_vo, orig_vi = if_orig[1], if_orig[2]
        else:
            orig_vo = tuple(gnode.vignette_outer)
            orig_vi = tuple(gnode.vignette_inner)
        gs['panda_orig_v'] = (orig_vo, orig_vi)
    gs['panda_v_count'] = count + 1
    if not _IMPACT_FRAME_STATE['on']:
        orig_vo, orig_vi = gs['panda_orig_v']
        gnode.vignette_outer = (
            min(1.0, orig_vo[0] * 0.92 + 0.14),
            min(1.0, orig_vo[1] * 0.88 + 0.08),
            max(0.0, orig_vo[2] * 0.68),
        )
        gnode.vignette_inner = (
            orig_vi[0],
            orig_vi[1] * 0.98,
            orig_vi[2] * 0.92,
        )
    return True


def _panda_vignette_off(gnode: bs.Node) -> None:
    """Restore vignette once all Panda Inner Peace moves finish."""
    if not gnode:
        return
    gs = _gstate()
    count = max(0, int(gs['panda_v_count']) - 1)
    gs['panda_v_count'] = count
    if count == 0:
        orig_v = gs['panda_orig_v']
        gs['panda_orig_v'] = None
        if (orig_v is not None
                and not gs['nuke_active']
                and not _IMPACT_FRAME_STATE['on']):
            try:
                gnode.vignette_outer = orig_v[0]
                gnode.vignette_inner = orig_v[1]
            except Exception:
                pass


def _start_panda(spaz: Spaz, bomb: Bomb, state: dict) -> None:
    """"Inner peace": time slows, the bomb flows around the deflector in a
    wide circle and is sent back (Kung Fu Panda 2's cannonball catch)."""
    node = spaz.node
    gnode = bs.getactivity().globalsnode
    state['panda_done'] = True
    panda: dict[str, Any] = {
        'time': 0.0,
        'spaz': node,
        'ang': math.atan2(bomb.node.position[2] - node.position[2],
                          bomb.node.position[0] - node.position[0]),
        'gnode': gnode,
        'slow': True,
        'vignette': _panda_vignette_on(gnode),
        'yinyang': [],
        'bomb': weakref.ref(bomb),
    }
    state['panda'] = panda
    _slowmo_on(gnode)
    # Never knocks the deflector over while it circles them.
    try:
        ghost = _PandaFactory.get().no_fighters
        bomb.node.materials = bomb.node.materials + (ghost,)
        panda['ghost'] = ghost
    except Exception:
        pass
    # However the bomb ends (even blown up mid-move), time and vignette go
    # back to normal right after the animation (with a base-time backstop).
    bs.timer(PANDA_TIME + 0.15, bs.CallStrict(_end_panda_slowmo, panda))
    bs.basetimer(max(3.0, PANDA_TIME * 5.0),
                 bs.CallStrict(_end_panda_slowmo, panda))
    gold = (0.94, 0.76, 0.30)
    jade = (0.30, 0.72, 0.58)
    # Serene ink-gold & jade ground rings opening calmly during slow-mo.
    _dark_ring(node.position, jade, 3.6, PANDA_TIME, peak_opacity=0.58, start_size=0.5)
    _dark_ring(node.position, gold, 2.7, PANDA_TIME * 0.92, peak_opacity=0.52,
               delay=0.06, start_size=0.7)
    # Two opposing Yin-Yang orbs circling the floor under the fighter.
    yy_dots = []
    for yy_col in (gold, (0.48, 0.64, 0.78)):
        dot = bs.newnode('locator', owner=node, attrs={
            'shape': 'circle', 'position': node.position,
            'color': yy_col, 'opacity': 0.78, 'size': [0.28],
            'draw_beauty': True, 'additive': False})
        yy_dots.append(dot)
    panda['yinyang'] = yy_dots
    _snd('bsm_panda_orbit', 1.0, node.position)


class _PandaFactory:
    """Per-activity material: the circling ball passes through fighters."""

    _STORENAME = 'bsm_panda_factory'

    def __init__(self) -> None:
        shared = SharedObjects.get()
        self.no_fighters = bs.Material()
        self.no_fighters.add_actions(
            conditions=('they_have_material', shared.player_material),
            actions=(
                ('modify_part_collision', 'collide', False),
                ('modify_part_collision', 'physical', False),
            ),
        )

    @classmethod
    def get(cls) -> _PandaFactory:
        activity = bs.getactivity()
        factory = activity.customdata.get(cls._STORENAME)
        if factory is None:
            factory = cls()
            activity.customdata[cls._STORENAME] = factory
        return factory


def _end_panda_slowmo(panda: dict) -> None:
    if panda.get('slow'):
        panda['slow'] = False
        _slowmo_off(panda['gnode'])
    if panda.get('vignette'):
        panda['vignette'] = False
        _panda_vignette_off(panda['gnode'])
    for dot in panda.get('yinyang', ()):
        _safe_del(dot)
    panda['yinyang'] = []


def _end_panda(state: dict) -> None:
    """Finish a panda move: time back to normal, the ball solid again."""
    panda = state.get('panda')
    state['panda'] = None
    if panda is None:
        return
    _end_panda_slowmo(panda)
    bomb = panda['bomb']()
    ghost = panda.get('ghost')
    if bomb is not None and bomb.node and ghost is not None:
        try:
            bomb.node.materials = tuple(m for m in bomb.node.materials
                                        if m is not ghost)
        except Exception:
            pass


def _panda_step(bomb: Bomb, state: dict) -> None:
    panda = state['panda']
    bnode = bomb.node
    node = panda['spaz']
    panda['time'] += _TICK
    tnow = panda['time']
    if not node or tnow >= PANDA_TIME:
        # Release: back at the sender, a bit harder (it keeps its speed).
        _end_panda(state)
        target = state['target']
        bpos = bnode.position
        if target:
            heading, _ = _norm([a - b for a, b in
                                zip(target.position_center, bpos)])
        else:
            heading = state['dir']
        speed = min(DEFLECT_MAX_SPEED, state['speed'])
        state['speed'] = speed
        state['dir'] = heading
        state['vel'] = tuple(c * speed for c in heading)
        state['time'] = 0.0
        state['last'] = bpos
        if node:
            bomb._bst_last_deflect = (node, bs.time())  # type: ignore[attr-defined]
        bnode.velocity = state['vel']
        bs.emitfx(position=bpos, velocity=tuple(c * 10.0 for c in heading),
                  count=36, scale=0.9, spread=0.2, chunk_type='spark')
        bs.emitfx(position=bpos, emit_type='distortion', spread=1.2)
        _shake(1.4)
        _snd('bsm_pingpong_fast', 1.0, bpos)
        return
    # One flowing circle around them, rising and falling like a wave.
    center = node.position_center
    rate = 2.0 * math.pi / PANDA_TIME
    panda['ang'] += rate * _TICK
    ang = panda['ang']
    radius = 1.8
    goal = (center[0] + math.cos(ang) * radius,
            center[1] + 0.3 + 0.4 * math.sin(ang * 2.0),
            center[2] + math.sin(ang) * radius)
    # Ride the circle smoothly: its own tangent speed plus a soft pull
    # back onto it.
    tangent = (-math.sin(ang) * radius * rate,
               0.8 * math.cos(ang * 2.0) * rate,
               math.cos(ang) * radius * rate)
    bpos = bnode.position
    bnode.velocity = tuple(t + (g - p) * 4.0
                           for t, g, p in zip(tangent, goal, bpos))
    # A flowing ribbon behind it.
    bs.emitfx(position=bpos, velocity=(0, 0.3, 0), count=2, scale=0.7,
              spread=0.05, chunk_type='sweat')
    bs.emitfx(position=bpos, velocity=(0, 0.2, 0), count=1, scale=0.5,
              spread=0.05, chunk_type='spark')
    # Opposing Yin-Yang spark dots circling the floor under the fighter.
    yy_dots = panda.get('yinyang', ())
    if yy_dots:
        fpos = node.position
        for k, dot in enumerate(yy_dots):
            yang = ang + k * math.pi
            dpos = (fpos[0] + math.cos(yang) * 1.25, fpos[1] + 0.08,
                    fpos[2] + math.sin(yang) * 1.25)
            if dot:
                dot.position = dpos
            if int(tnow / _TICK) % 2 == 0:
                bs.emitfx(position=dpos, velocity=(0, 0.6, 0), count=1,
                          scale=0.38, spread=0.05,
                          chunk_type='spark' if k == 0 else 'sweat')


def _shell_pop(shell: Bomb, at: Sequence[float] | None = None) -> None:
    """A mini shell hits: half a health bar off whoever it got, with a
    small, tidy blast (no big shock wave)."""
    if getattr(shell, '_exploded', False) or not shell.node:
        return
    shell._exploded = True  # pylint: disable=protected-access
    shell._bst_flight = None  # type: ignore[attr-defined]
    pos = tuple(at) if at is not None else shell.node.position
    source = shell.get_source_player(bs.Player)
    owner = shell.owner
    for node in bs.getnodes():
        if not node or node == owner or node.getnodetype() != 'spaz':
            continue
        away, dist = _norm([a - b for a, b in zip(node.position_center,
                                                  pos)])
        if dist > SHOT_BLAST_RADIUS:
            continue
        victim = node.getdelegate(Spaz)
        if (victim is not None
                and not getattr(victim, '_ab_active', False)
                and victim.shield is None
                and not getattr(node, 'invincible', False)):
            node.handlemessage(
                'impulse', pos[0], pos[1], pos[2], 0.0, 0.0, 0.0,
                250.0, 20.0, 0.0, 0, away[0], away[1] + 0.3, away[2],
            )
        node.handlemessage(
            bs.HitMessage(
                pos=node.position_center,
                source_player=bs.existing(source),
                force_direction=away,
                flat_damage=SHOT_DAMAGE,
                hit_type='explosion',
                hit_subtype='normal',
            )
        )
    shooter_col = getattr(shell, '_bst_shell_col', (0.96, 0.62, 0.18))
    expl = bs.newnode('explosion', attrs={
        'position': pos, 'radius': 0.5, 'color': _clamp_hdr(shooter_col, 1.0)})
    bs.timer(1.0, bs.CallStrict(_safe_del, expl))
    _dark_ring(pos, tuple(c * 0.48 for c in shooter_col), 1.9, 0.20, peak_opacity=0.58)
    bs.emitfx(position=pos, velocity=(0, 2.2, 0), count=16, scale=0.65,
              spread=0.32, chunk_type='spark')
    _snd('bsm_shell_hit', 0.9, pos)
    shell.handlemessage(bs.DieMessage())


def _bomb_to_shots(spaz: Spaz, bomb: Bomb) -> None:
    """Charged punch on our flying bomb: it breaks into mini shells."""
    if spaz._bst_shots >= SHOT_MAX:
        return
    charge = _bomb_charge(bomb) or Spaz.bsm_take_charge(spaz)
    bpos = bomb.node.position
    bomb.handlemessage(bs.DieMessage())  # Consumed, never goes off.
    old_count = spaz._bst_shots
    spaz._bst_shots = min(SHOT_MAX, old_count + SHOT_COUNT)
    added = spaz._bst_shots - old_count
    homing = charge >= MAX_CHARGE_TRIGGER
    spaz._bst_shot_queue.extend([homing] * added)
    _update_counter(spaz)

    bs.emitfx(position=bpos, velocity=(0, 3, 0), count=15, scale=0.7,
              spread=0.4, chunk_type='metal')
    bs.emitfx(position=bpos, velocity=(0, 4, 0), count=25, scale=0.8,
              spread=0.5, chunk_type='spark')
    _flash(bpos, _bright(_color(spaz), 1.2), 0.5, 0.85, 1.15, 0.2)
    _snd('bsm_shells_load', 1.0, bpos)
    label = 'САМОНАВОДКА' if homing else 'СНАРЯДЫ'
    _popup_text(f'{label} x{added}', spaz.node.position,
                _bright(_color(spaz), 1.0))


def _fire_shot(spaz: Spaz) -> None:
    """Fire one mini shell along the joystick arrow under the feet."""
    node = spaz.node
    spaz._bst_shots -= 1
    homing = spaz._bst_shot_queue.pop(0) if spaz._bst_shot_queue else False
    _update_counter(spaz)

    facing = _aim_dir(spaz)
    center = node.position_center
    start = (center[0] + facing[0] * 0.8, center[1] + 0.1,
             center[2] + facing[2] * 0.8)
    vel = tuple(c * SHOT_SPEED for c in facing)
    shot = Bomb(
        position=start,
        velocity=vel,
        bomb_type='impact',
        blast_radius=2.0 / 0.7,  # Impact bombs shrink theirs; keep it full.
        bomb_scale=0.5,
        source_player=spaz.source_player,
        owner=node,
    ).autoretain()
    # Goes off on touching anything right away (not after arming).
    shot._add_material(  # pylint: disable=protected-access
        BombFactory.get().land_mine_blast_material
    )
    shot._bst_shell = True  # type: ignore[attr-defined]
    if homing:
        _attach_fly_pass_mat(shot)

    snode = shot.node
    _unleash(snode)
    try:
        snode.gravity_scale = 0.0
    except Exception:
        pass
    col = _clamp_hdr(_bright(_color(spaz), 0.95), 1.0)
    shot._bst_shell_col = col  # type: ignore[attr-defined]
    # Tight light in shooter color (homing shells use warm amber-gold nose glow).
    glow_col = (0.98, 0.76, 0.22) if homing else col
    glow = bs.newnode('light', owner=snode, attrs={
        'color': glow_col, 'radius': 0.18, 'intensity': 0.36,
        'height_attenuated': False, 'lights_volumes': True,
        'volume_intensity_scale': 0.34})
    snode.connectattr('position', glow, 'position')
    # A double helix of sparks spun around the flight line.
    side, slen = _norm((-facing[2], 0.0, facing[0]))
    if slen < 1e-4:
        side = (1.0, 0.0, 0.0)
    up = (side[1] * facing[2] - side[2] * facing[1],
          side[2] * facing[0] - side[0] * facing[2],
          side[0] * facing[1] - side[1] * facing[0])
    # Flown from the shooter's middle, so someone standing right up close
    # (between them and the muzzle) is hit too.
    state: dict[str, Any] = {
        'time': 0.0,
        'last': center,
        'heading': facing,
        'speed': SHOT_SPEED,
        'owner': node,
        'homing': homing,
        'target': _homing_shot_target(spaz, start, facing) if homing else None,
    }
    shot._bst_shell_state = state  # type: ignore[attr-defined]

    def _step() -> None:
        state['time'] += _TICK
        if not snode or getattr(shot, '_exploded', False):
            shot._bst_flight = None  # type: ignore[attr-defined]
            return
        if state['time'] > SHOT_LIFETIME:
            shot._bst_flight = None  # type: ignore[attr-defined]
            shot.handlemessage(ExplodeMessage())
            return
        pos = snode.position
        heading = state['heading']
        speed = float(state.get('speed', SHOT_SPEED))
        target = state['target']
        victim = target.getdelegate(Spaz) if target else None
        if state.get('homing') and (victim is None or not victim.is_alive()):
            cur_owner = state['owner'].getdelegate(Spaz) if state['owner'] else spaz
            if cur_owner is not None:
                target = _homing_shot_target(cur_owner, pos, heading)
                state['target'] = target
        if target is not None:
            want, _ = _norm([target.position_center[k] - pos[k]
                             for k in range(3)])
            heading = _turn_toward(
                heading, want, HOMING_SHOT_TURN * _TICK
            )
            state['heading'] = heading
        if _try_shell_deflect(shot, state['last'], pos, state):
            return
        # The game only lets a fresh bomb go off on contact after 0.2 s
        # (4 m at this speed), so hits are checked here, along the whole
        # way since last tick, from the very first moment.
        hit = _shell_victim(state['last'], pos, state['owner'])
        if hit is not None:
            _shell_pop(shot, hit)
            return
        _, moved = _norm([a - b for a, b in zip(pos, state['last'])])
        if state['time'] > _TICK * 1.5 and moved < speed * _TICK * 0.3:
            _shell_pop(shot)  # Stopped dead: into a wall right away.
            return
        state['last'] = pos
        snode.velocity = tuple(c * speed for c in heading)
        spin = state['time'] * 30.0
        for phase, chunk in ((0.0, 'spark'), (math.pi, 'sweat')):
            ca, sa = math.cos(spin + phase), math.sin(spin + phase)
            off = tuple((side[k] * ca + up[k] * sa) * 0.18 for k in range(3))
            bs.emitfx(position=tuple(pos[k] + off[k] for k in range(3)),
                      velocity=tuple(off[k] * 4.0 for k in range(3)),
                      count=1, scale=0.45, spread=0.0, chunk_type=chunk)
        if int(state['time'] / _TICK) % 4 == 0:
            bs.emitfx(position=pos, count=1, emit_type='tendrils',
                      tendril_type='thin_smoke')

    shot._bst_flight = bs.Timer(  # type: ignore[attr-defined]
        _TICK, _step, repeat=True
    )
    # Muzzle: a little ring of sparks around the barrel.
    for i in range(10):
        ang = 2.0 * math.pi * i / 10
        out = tuple(side[k] * math.cos(ang) + up[k] * math.sin(ang)
                    for k in range(3))
        bs.emitfx(position=start,
                  velocity=tuple(out[k] * 5.0 + facing[k] * 2.0
                                 for k in range(3)),
                  count=1, scale=0.5, spread=0.0, chunk_type='spark')
    _flash(start, glow_col, 0.38, 0.58, 0.85, 0.12)
    _snd('bsm_shell_fire', 0.9, start)
    _step()  # Point blank: hits whoever is right in front at once.


def _homing_shot_target(spaz: Spaz, origin: Sequence[float],
                        heading: Sequence[float]) -> bs.Node | None:
    """Prefer an enemy in front; fall back to the nearest enemy on the map."""
    candidates = []
    for target in _live_fighters():
        other = target.getdelegate(Spaz)
        if other is None or not _is_enemy(spaz, other):
            continue
        toward, dist = _norm([target.position_center[k] - origin[k]
                              for k in range(3)])
        dot = sum(toward[k] * heading[k] for k in range(3))
        candidates.append((dot < 0.35, dist, -dot, target))
    return min(candidates, default=(True, 0.0, 0.0, None))[-1]


def _deflect_shell(spaz: Spaz, shot: Bomb) -> None:
    """Punch-deflect a flying mini shell back at its shooter / nearest enemy."""
    state = getattr(shot, '_bst_shell_state', None)
    snode = shot.node
    node = spaz.node
    if state is None or not snode or not node:
        return
    last_def = getattr(shot, '_bst_last_deflect', None)
    if (last_def is not None and last_def[0] == node
            and bs.time() - last_def[1] < 0.15):
        return
    prev_owner = state.get('owner')
    spos = snode.position
    back_to: bs.Node | None = None
    prev_spaz = prev_owner.getdelegate(Spaz) if prev_owner else None
    if prev_spaz is not None and prev_spaz.is_alive() and prev_owner != node:
        back_to = prev_owner
    if back_to is not None:
        heading, _ = _norm([back_to.position_center[k] - spos[k]
                            for k in range(3)])
    else:
        heading = _aim_dir(spaz)
    speed = min(24.0, float(state.get('speed', SHOT_SPEED)) * 1.12)
    state['heading'] = heading
    state['speed'] = speed
    state['time'] = 0.0
    state['last'] = spos
    state['owner'] = node
    state['target'] = back_to if state.get('homing') else None
    shot.owner = node
    if spaz.source_player is not None:
        shot._source_player = spaz.source_player  # type: ignore[attr-defined]
    shot._bst_last_deflect = (node, bs.time())  # type: ignore[attr-defined]
    spaz._punched_nodes.add(snode)
    snode.velocity = tuple(c * speed for c in heading)
    col = _bright(_color(spaz), 1.0)
    _ring(spos, col, 1.8, 0.2)
    bs.emitfx(position=spos, velocity=tuple(c * 7.0 for c in heading),
              count=14, scale=0.65, spread=0.35, chunk_type='spark')
    _popup_text('ОТБИТО!', node.position, col)
    _snd('bsm_pingpong_hit', 0.9, spos)


def _try_shell_deflect(shot: Bomb, last: Sequence[float],
                       pos: Sequence[float], state: dict) -> bool:
    """Allow a fighter swinging at an incoming mini shell to bat it back."""
    owner = state.get('owner')
    last_def = getattr(shot, '_bst_last_deflect', None)
    now = bs.time()
    for node in _live_fighters():
        if node == owner:
            continue
        if (last_def is not None and last_def[0] == node
                and now - last_def[1] < 0.15):
            continue
        spaz = node.getdelegate(Spaz)
        if spaz is None or not spaz.is_alive():
            continue
        since = now * 1000.0 - getattr(spaz, 'last_punch_time_ms', -9999)
        if since > DEFLECT_WINDOW * 1000.0:
            continue
        center = node.position_center
        zone = FLY_DEFLECT_ZONE if getattr(spaz, 'fly', False) else 0.95
        hit_t = _seg_hit_t(last, pos, center, zone)
        if hit_t is None:
            continue
        come, clen = _norm([a - b for a, b in zip(last, center)])
        look = _look_dir(spaz)
        if (not getattr(spaz, 'fly', False) and clen > 1e-4
                and sum(come[k] * look[k] for k in range(3)) < 0.25):
            continue
        _deflect_shell(spaz, shot)
        return True
    return False


def _shell_victim(a: Sequence[float], b: Sequence[float],
                  owner: bs.Node) -> tuple | None:
    """Where along a-b the shell first meets a fighter (not its shooter)."""
    best_t: float | None = None
    for node in _live_fighters():
        if node == owner:
            continue
        center = node.position_center
        hit_t = _seg_hit_t(a, b, center, SHOT_HIT_RADIUS)
        if hit_t == 0.0 and sum((center[k] - a[k]) * (b[k] - a[k])
                                for k in range(3)) < 0.0:
            continue  # Hugging the shooter from behind: not in the way.
        if hit_t is not None and (best_t is None or hit_t < best_t):
            best_t = hit_t
    if best_t is None:
        return None
    return tuple(a[k] + (b[k] - a[k]) * best_t for k in range(3))


def _kick_mine(spaz: Spaz, mine: Bomb) -> None:
    """Kicked our charged mine before it armed: mine a much bigger area."""
    if getattr(mine, '_bst_supermine', False):
        _kick_supermine(spaz, mine)
        return
    mine._bst_mine_spread = False  # type: ignore[attr-defined]
    pos = mine.node.position
    mine.node.velocity = (0.0, 3.0, 0.0)  # A little hop.
    bs.emitfx(position=pos, velocity=(0, 4, 0), count=20, scale=0.7,
              spread=0.4, chunk_type='spark')
    _snd('bsm_mine_kick', 1.0, pos)
    _spread_mines(mine, big=True)


def _mine_off_edge(origin: Sequence[float], pos: Sequence[float],
                   max_dist: float) -> bool:
    """True if a mine fell off a ledge or drifted too far horizontally."""
    return (pos[1] < origin[1] - 1.2
            or math.hypot(pos[0] - origin[0], pos[2] - origin[2]) > max_dist)


def _kick_supermine(spaz: Spaz, mine: Bomb) -> None:
    """Kicked 300% Supermine: dashes forward dropping trail mines, then
    deploys its outer ring and arms an overcharged seismic hunter-mine."""
    mine._bst_mine_spread = False  # type: ignore[attr-defined]
    mine._bst_supermine = False  # type: ignore[attr-defined]
    if not mine.node:
        return
    pos = mine.node.position
    facing = _aim_dir(spaz)
    source = mine.get_source_player(bs.Player)
    owner = mine.owner
    _unleash(mine.node)
    mine.node.velocity = (facing[0] * 11.0, 3.6, facing[2] * 11.0)
    bs.emitfx(position=pos, velocity=(facing[0] * 6.0, 3.0, facing[2] * 6.0),
              count=24, scale=0.8, spread=0.35, chunk_type='spark')
    _flash(pos, _SUPERMINE_COL, 0.6, 0.9, 1.15, 0.2)
    _snd('bsm_mine_kick', 1.0, pos)
    _snd('bsm_impact_launch', 0.7, pos)

    def _drop_trail() -> None:
        if not mine.node or getattr(mine, '_exploded', False):
            return
        mpos = mine.node.position
        if _mine_off_edge(pos, mpos, 9.0):
            return
        extra = Bomb(
            position=(mpos[0], mpos[1] + 0.2, mpos[2]),
            velocity=(0.0, 1.0, 0.0),
            bomb_type='land_mine',
            source_player=source,
            owner=owner,
        ).autoretain()
        bs.timer(0.35, bs.WeakCallStrict(extra.arm))
        _snd('bsm_mine_deploy', 0.7, mpos)

    for dt in (0.15, 0.30, 0.45):
        bs.timer(dt, _drop_trail)

    def _land_super() -> None:
        if not mine.node or getattr(mine, '_exploded', False):
            return
        mine.arm()
        _activate_supermine(mine, kicked=True)

    bs.timer(0.58, _land_super)


def _activate_supermine(mine: Bomb, kicked: bool = False) -> None:
    """300% Supermine: deploys outer ring and turns center mine into an
    active seismic proximity lock-and-erupt trap."""
    if (not mine.node or getattr(mine, '_exploded', False)
            or getattr(mine, '_bst_supermine_on', False)):
        return
    mine._bst_supermine_on = True  # type: ignore[attr-defined]
    mine._bst_supermine = False  # type: ignore[attr-defined]
    mine._bst_mine_spread = False  # type: ignore[attr-defined]
    mnode = mine.node
    pos = mnode.position
    rad = SUPERMINE_KICK_RADIUS if kicked else SUPERMINE_RADIUS
    owner_spaz = mine.owner.getdelegate(Spaz) if mine.owner else None
    owner_team = _team(owner_spaz) if owner_spaz is not None else None

    _spread_mines(mine, big=False, ring_dist=2.3)
    _snd('bsm_supermine_arm', 1.0, pos)
    _popup_text('СУПЕРМИНА!', pos, (0.98, 0.36, 0.12), big=True)
    _flash(pos, _SUPERMINE_COL, 0.72, 1.05, 0.95, 0.3)

    # Dark-backed crimson tactical perimeter ring (crisp & readable, zero glare).
    ring = bs.newnode(
        'locator',
        owner=mnode,
        attrs={
            'shape': 'circleOutline',
            'position': pos,
            'color': (0.92, 0.18, 0.10),
            'opacity': 0.50,
            'draw_beauty': True,
            'additive': False,
        },
    )
    mnode.connectattr('position', ring, 'position')
    bs.animate_array(ring, 'size', 1,
                     {0: [0.4], 0.25: [rad * 2.0], 1.1: [rad * 1.9],
                      1.95: [rad * 2.05]}, loop=True)
    bs.animate(ring, 'opacity', {0: 0.36, 0.85: 0.56, 1.7: 0.36}, loop=True)

    # Slowly rotating tactical cross inside the sensor radius.
    inner_ring = bs.newnode(
        'locator',
        owner=mnode,
        attrs={
            'shape': 'circleOutline',
            'position': pos,
            'color': (0.98, 0.56, 0.14),
            'opacity': 0.38,
            'size': [rad * 1.1],
            'draw_beauty': True,
            'additive': False,
        },
    )
    mnode.connectattr('position', inner_ring, 'position')
    cross_dashes: list[tuple[bs.Node, float, float]] = []
    for axis in range(4):
        base_ang = axis * (math.pi / 2.0)
        for frac in (0.45, 0.80):
            dash = bs.newnode(
                'locator',
                owner=mnode,
                attrs={
                    'shape': 'circle',
                    'position': (
                        pos[0] + math.cos(base_ang) * rad * frac,
                        pos[1] + 0.06,
                        pos[2] + math.sin(base_ang) * rad * frac,
                    ),
                    'color': (0.98, 0.56, 0.14) if frac < 0.6 else (0.92, 0.18, 0.10),
                    'opacity': 0.62,
                    'size': [0.22],
                    'draw_beauty': True,
                    'additive': False,
                },
            )
            cross_dashes.append((dash, base_ang, rad * frac))
    mine._bst_supermine_nodes = [inner_ring] + [  # type: ignore[attr-defined]
        d[0] for d in cross_dashes
    ]
    mine._bst_lock_nodes = []  # type: ignore[attr-defined]

    beacon = bs.newnode(
        'light',
        owner=mnode,
        attrs={
            'color': _SUPERMINE_COL,
            'radius': 0.25,
            'intensity': 0.32,
            'height_attenuated': False,
            'lights_volumes': True,
            'volume_intensity_scale': 0.32,
        },
    )
    mnode.connectattr('position', beacon, 'position')
    bs.animate(beacon, 'intensity', {0: 0.22, 0.4: 0.44, 0.8: 0.22}, loop=True)

    state: dict[str, Any] = {'locked': False, 'ring': ring, 't0': bs.time()}

    def _scan() -> None:
        if (not mnode or getattr(mine, '_exploded', False)
                or state['locked']):
            mine._bst_supermine_timer = None  # type: ignore[attr-defined]
            if not state['locked']:
                _clean_supermine_fx(mine)
            return
        mpos = mnode.position
        rot = (bs.time() - state['t0']) * 0.7
        pulse_op = 0.28 + 0.14 * math.sin(rot * 4.5)
        for dash, base_ang, dist in cross_dashes:
            if dash:
                ang = base_ang + rot
                dash.position = (
                    mpos[0] + math.cos(ang) * dist,
                    mpos[1] + 0.06,
                    mpos[2] + math.sin(ang) * dist,
                )
                dash.opacity = pulse_op
        triggered_node: bs.Node | None = None
        for node in _live_fighters():
            if node == mine.owner:
                continue
            other = node.getdelegate(Spaz)
            if other is None:
                continue
            if owner_team is not None and _team(other) is owner_team:
                continue
            if math.dist(node.position_center, mpos) <= rad:
                triggered_node = node
                break
        if triggered_node is not None:
            state['locked'] = True
            mine._bst_supermine_timer = None  # type: ignore[attr-defined]
            _supermine_lock(mine, rad, ring, owner_team, triggered_node)

    mine._bst_supermine_timer = bs.Timer(  # type: ignore[attr-defined]
        0.06, _scan, repeat=True
    )


def _clean_supermine_fx(mine: Bomb) -> None:
    for attr in ('_bst_supermine_nodes', '_bst_lock_nodes'):
        for n in getattr(mine, attr, ()):
            _safe_del(n)
        setattr(mine, attr, [])


def _supermine_lock(mine: Bomb, rad: float, ring: bs.Node,
                    owner_team: Any = None,
                    lock_target: bs.Node | None = None) -> None:
    """Brief seismic lock-on snap + dotted red line before eruption."""
    if not mine.node or getattr(mine, '_exploded', False):
        _clean_supermine_fx(mine)
        return
    mpos = mine.node.position
    _snd('bsm_supermine_lock', 1.0, mpos)
    if ring:
        bs.animate_array(ring, 'size', 1,
                         {0: [rad * 2.0], SUPERMINE_LOCK_TIME: [0.6]})
        bs.animate(ring, 'opacity', {0: 0.55, SUPERMINE_LOCK_TIME: 0.1})

    closest_node = lock_target
    closest_dist = float('inf')
    for node in _live_fighters():
        if node == mine.owner:
            continue
        other = node.getdelegate(Spaz)
        if other is None:
            continue
        if owner_team is not None and _team(other) is owner_team:
            continue
        tpos = node.position_center
        pull, dist = _norm([mpos[k] - tpos[k] for k in range(3)])
        if dist <= rad + 0.4:
            if dist < closest_dist:
                closest_dist = dist
                closest_node = node
            if not getattr(other, '_ab_active', False):
                node.handlemessage(
                    'impulse', tpos[0], tpos[1], tpos[2], 0.0, 0.0, 0.0,
                    220.0, 40.0, 0.0, 0, pull[0], pull[1] + 0.15, pull[2],
                )
                node.handlemessage('knockout', 35.0)

    # Dotted red lock-on line (6 markers) connecting mine -> target.
    if closest_node is not None and closest_node:
        dots: list[bs.Node] = []
        tpos = closest_node.position_center
        for i in range(1, 7):
            frac = i / 7.0
            dot = bs.newnode(
                'locator',
                owner=mine.node,
                attrs={
                    'shape': 'circle',
                    'position': tuple(
                        mpos[k] + (tpos[k] - mpos[k]) * frac for k in range(3)
                    ),
                    'color': (0.94, 0.16, 0.10),
                    'opacity': 0.85,
                    'size': [0.22],
                    'draw_beauty': True,
                    'additive': False,
                },
            )
            bs.animate(
                dot,
                'opacity',
                {0: 0.65, 0.05: 0.18, 0.10: 0.65},
                loop=True,
            )
            dots.append(dot)
        mine._bst_lock_nodes = dots  # type: ignore[attr-defined]
        lstate = {'step': 0}
        holder: list = []
        act = bs.getactivity(doraise=False)
        act_ref = weakref.ref(act) if act is not None else None

        def _track_line() -> None:
            stopping = False
            try:
                lstate['step'] += 1
                cur = bs.getactivity(doraise=False)
                if (
                    not mine.node
                    or getattr(mine, '_exploded', False)
                    or not closest_node
                    or lstate['step'] > 6
                    or (act_ref is not None and cur is not act_ref())
                ):
                    stopping = True
                    return
                mp = mine.node.position
                tp = closest_node.position_center
                for idx, dot in enumerate(dots, 1):
                    if dot:
                        f = idx / 7.0
                        dot.position = tuple(
                            mp[k] + (tp[k] - mp[k]) * f for k in range(3)
                        )
            except Exception:
                stopping = True
            finally:
                if stopping and holder:
                    _FX_TIMERS.discard(holder[0])

        holder.append(bs.Timer(0.05, _track_line, repeat=True))
        _FX_TIMERS.add(holder[0])
        bs.timer(SUPERMINE_LOCK_TIME + 0.04,
                 bs.CallStrict(_clean_supermine_fx, mine))

    bs.timer(SUPERMINE_LOCK_TIME,
             bs.WeakCallStrict(_supermine_detonate, mine))


def _supermine_detonate(mine: Bomb) -> None:
    """3-stage seismic Supermine eruption: core blast -> aftershock -> clusters."""
    if not mine.node or getattr(mine, '_exploded', False):
        _clean_supermine_fx(mine)
        return
    _clean_supermine_fx(mine)
    mine._exploded = True  # pylint: disable=protected-access
    mnode = mine.node
    pos = mnode.position
    source = mine.get_source_player(bs.Player)
    owner = mine.owner

    expl = bs.newnode('explosion', attrs={
        'position': pos, 'radius': 3.6, 'color': _SUPERMINE_COL, 'big': True})
    bs.timer(1.4, bs.CallStrict(_safe_del, expl))
    _flash(pos, _SUPERMINE_COL, 1.05, 1.5, 1.1, 0.38)
    _dark_ring(pos, (0.42, 0.14, 0.06), 8.2, 0.38, peak_opacity=0.72)
    _ring(pos, (0.98, 0.52, 0.14), 7.5, 0.32, peak_opacity=0.46)
    _tint_nudge((1.10, 0.94, 0.86), 0.16)
    bs.emitfx(position=pos, emit_type='distortion', spread=3.2 * FX_STRENGTH)
    bs.emitfx(position=pos, velocity=(0, 9, 0), count=55, scale=1.08,
              spread=2.2, chunk_type='spark')
    bs.emitfx(position=pos, velocity=(0, 7, 0), count=28, scale=0.88,
              spread=1.6, chunk_type='rock')
    bs.emitfx(position=pos, velocity=(0, 2.5, 0), count=4,
              emit_type='tendrils', tendril_type='smoke')
    scorch = bs.newnode('scorch', attrs={'position': pos, 'size': 2.8,
                                         'big': True})
    bs.animate(scorch, 'presence', {4.0: 1.0, 12.0: 0.0})
    bs.timer(12.0, bs.CallStrict(_safe_del, scorch))
    # 4 radial seismic ground fissure cracks crawling outward (90 deg apart).
    crack_base = random.uniform(0.0, 2.0 * math.pi)
    act = bs.getactivity(doraise=False)
    act_ref = weakref.ref(act) if act is not None else None

    def _crack_step(ang: float, step: int) -> None:
        if act_ref is not None and bs.getactivity(doraise=False) is not act_ref():
            return
        cpos = (pos[0] + math.cos(ang) * 1.25 * step,
                pos[1], pos[2] + math.sin(ang) * 1.25 * step)
        sc = bs.newnode(
            'scorch',
            attrs={'position': cpos, 'size': 0.7 + 0.14 * step, 'big': False},
        )
        bs.animate(sc, 'presence', {2.5: 1.0, 7.0: 0.0})
        bs.timer(7.1, bs.CallStrict(_safe_del, sc))
        bs.emitfx(position=cpos, velocity=(0, 4.6, 0), count=8, scale=0.62,
                  spread=0.25, chunk_type='rock')
        if step == 3:
            bs.emitfx(position=cpos, velocity=(0, 3.0, 0), count=6, scale=0.55,
                      spread=0.2, chunk_type='spark')

    for arm in range(4):
        ang = crack_base + arm * (2.0 * math.pi / 4.0)
        for step in (1, 2, 3):
            bs.timer(0.055 * step, bs.CallStrict(_crack_step, ang, step))
    _shake(3.9)
    _snd('bsm_supermine_boom', 1.0, pos)

    for node in bs.getnodes():
        if (not node or node == owner
                or node.getnodetype() not in ('spaz', 'prop', 'bomb')):
            continue
        opos = (node.position_center if node.getnodetype() == 'spaz'
                else node.position)
        away, dist = _norm([opos[k] - pos[k] for k in range(3)])
        if dist > 3.8:
            continue
        if dist < 0.05:
            away = (0.0, 1.0, 0.0)
        falloff = 1.0 - 0.5 * (dist / 3.8)
        spaz = node.getdelegate(Spaz) if node.getnodetype() == 'spaz' else None
        shielded = spaz is not None and (
            spaz.shield is not None or getattr(spaz, '_ab_active', False))
        if not shielded and not getattr(node, 'invincible', False):
            node.handlemessage(
                'impulse', opos[0], opos[1], opos[2], 0.0, 0.0, 0.0,
                1600.0 * falloff, 140.0 * falloff, 0.0, 0,
                away[0], away[1] + 0.55, away[2],
            )
        if node.getnodetype() == 'spaz':
            node.handlemessage(bs.HitMessage(
                pos=opos,
                source_player=bs.existing(source),
                force_direction=away,
                flat_damage=SUPERMINE_CORE_DAMAGE * falloff,
                hit_type='explosion',
                hit_subtype='normal',
            ))

    # Stage 2: Flat seismic amber-dust ground shockwave.
    def _aftershock() -> None:
        _dark_ring(pos, (0.48, 0.28, 0.12), SUPERMINE_AFTERSHOCK_RADIUS * 2.1,
                   0.38, peak_opacity=0.65)
        _ring(pos, (0.98, 0.62, 0.20), SUPERMINE_AFTERSHOCK_RADIUS * 1.95,
              0.32, peak_opacity=0.42)
        bs.emitfx(position=pos, velocity=(0, 5.5, 0), count=22, scale=0.78,
                  spread=2.8, chunk_type='rock')
        _shake(2.2)
        for node in bs.getnodes():
            if not node or node == owner or node.getnodetype() != 'spaz':
                continue
            spaz = node.getdelegate(Spaz)
            if spaz is None or not spaz.is_alive():
                continue
            opos = node.position_center
            away, dist = _norm([opos[k] - pos[k] for k in range(3)])
            if dist > SUPERMINE_AFTERSHOCK_RADIUS:
                continue
            falloff = 1.0 - 0.5 * (dist / SUPERMINE_AFTERSHOCK_RADIUS)
            shielded = (spaz.shield is not None
                        or getattr(spaz, '_ab_active', False))
            if not shielded and not getattr(node, 'invincible', False):
                node.handlemessage(
                    'impulse', opos[0], opos[1], opos[2], 0.0, 0.0, 0.0,
                    950.0 * falloff, 90.0 * falloff, 0.0, 0,
                    away[0], away[1] + 0.7, away[2],
                )
            node.handlemessage(bs.HitMessage(
                pos=opos,
                source_player=bs.existing(source),
                force_direction=away,
                flat_damage=SUPERMINE_AFTERSHOCK_DAMAGE * falloff,
                hit_type='explosion',
                hit_subtype='normal',
            ))

    bs.timer(0.20, _aftershock)

    # Stage 3: Launch cluster charges outward.
    base_ang = random.uniform(0.0, 2.0 * math.pi)
    for i in range(SUPERMINE_CLUSTERS):
        ang = base_ang + 2.0 * math.pi * i / SUPERMINE_CLUSTERS
        cl = Bomb(
            position=(pos[0] + math.cos(ang) * 0.5, pos[1] + 0.5,
                      pos[2] + math.sin(ang) * 0.5),
            velocity=(math.cos(ang) * 6.0, 5.2, math.sin(ang) * 6.0),
            bomb_type='impact',
            blast_radius=1.8,
            bomb_scale=0.6,
            source_player=source,
            owner=owner,
        ).autoretain()
        cl.arm()
        bs.timer(0.55, bs.WeakCallStrict(cl.handlemessage, ExplodeMessage()))

    mine.handlemessage(bs.DieMessage())


def _spread_mines(mine: Bomb, big: bool = False,
                  ring_dist: float = MINE_RING_DIST) -> None:
    """A charged mine lays an even ring of mines around itself, one by one.
    Kicked (super-charged): once the ring is down, each of its mines tosses
    two more further out, again one by one. Mines that drop off a ledge or
    into the void are scrapped (and a scrapped one tosses nothing)."""
    if not mine.node:
        return
    pos = mine.node.position
    source = mine.get_source_player(bs.Player)
    owner = mine.owner
    base = random.uniform(0.0, 2.0 * math.pi)
    ring = [(base + 2.0 * math.pi * i / MINE_RING, ring_dist)
            for i in range(MINE_RING)]
    laid: list[Bomb] = []
    toss_timers: list[bs.Timer] = []
    mine._bst_spread_timers = toss_timers  # type: ignore[attr-defined]

    def _toss_ring_item(ang: float, dist: float) -> None:
        if not mine.node or getattr(mine, '_exploded', False):
            toss_timers.clear()
            return
        _toss_mine(pos, ang, dist, source, owner, laid)

    def _children() -> None:
        if not mine.node or getattr(mine, '_exploded', False):
            toss_timers.clear()
            return
        # Second wave (kicked only), still strictly one at a time.
        num = 0
        for parent in laid:
            if not parent.node:
                continue
            ppos = parent.node.position
            out = math.atan2(ppos[2] - pos[2], ppos[0] - pos[0])
            for j in range(MINE_CHILDREN):
                spread = (j - (MINE_CHILDREN - 1) / 2.0) * 0.6  # ~+-17 deg.
                t = bs.Timer(num * MINE_SEQ_DELAY, bs.CallStrict(
                    _toss_mine, ppos, out + spread, MINE_CHILD_DIST, source,
                    owner, None))
                toss_timers.append(t)
                num += 1

    for i, (ang, dist) in enumerate(ring):
        toss_timers.append(bs.Timer(i * MINE_SEQ_DELAY, bs.CallStrict(
            _toss_ring_item, ang, dist)))
    if big:
        # After the whole ring has landed and settled.
        toss_timers.append(bs.Timer(MINE_RING * MINE_SEQ_DELAY + 1.0,
                                    _children))
    bs.emitfx(position=pos, velocity=(0, 3, 0), count=12 if not big else 25,
              scale=0.6, spread=0.4, chunk_type='metal')


def _toss_mine(origin: Sequence[float], ang: float, dist: float,
               source: Any, owner: Any, laid: list | None) -> None:
    """Toss one mine to land ~dist away; scrap it if it falls off."""
    flight = 0.55
    speed = dist / flight
    extra = Bomb(
        position=(origin[0], origin[1] + 0.5, origin[2]),
        velocity=(math.cos(ang) * speed, 3.5, math.sin(ang) * speed),
        bomb_type='land_mine',
        source_player=source,
        owner=owner,
    ).autoretain()
    _snd('bsm_mine_deploy', 0.7, origin)

    def _settle() -> None:
        if not extra.node:
            return
        epos = extra.node.position
        if _mine_off_edge(origin, epos, dist + 1.5):
            # Off the edge: no place for a mine here.
            bs.emitfx(position=epos, velocity=(0, 1, 0), count=6,
                      scale=0.5, spread=0.2, chunk_type='spark')
            extra.handlemessage(bs.DieMessage())
            return
        extra.arm()
        _snd('bsm_mine_deploy', 0.55, epos)
        if laid is not None:
            laid.append(extra)

    bs.timer(flight + 0.45, _settle)


# ------------------------------- Beads ------------------------------------
# Tentacles are chains of small glowing bubbles: 'shield' nodes, the same
# thing a shield powerup draws. The game itself moves shields around every
# frame, so they can be placed freely and are always visible.

def _beads_ok() -> bool:
    act = bs.getactivity(doraise=False)
    if act is None:
        return True
    return bool(act.customdata.get('bsm_beads_ok', True))


def _disable_beads() -> None:
    act = bs.getactivity(doraise=False)
    if act is not None:
        act.customdata['bsm_beads_ok'] = False


def _bead(pos: Sequence[float], radius: float,
          owner: bs.Node | None = None,
          color: Sequence[float] = _SLIME) -> bs.Node | None:
    if not _beads_ok():
        return None
    try:
        return bs.newnode(
            'shield',
            owner=owner,
            attrs={'position': pos, 'radius': radius, 'color': color},
        )
    except Exception:
        _disable_beads()
        return None


def _place(node: bs.Node | None, pos: Sequence[float]) -> None:
    if node is None or not node or not _beads_ok():
        return
    try:
        node.position = pos
    except Exception:
        _disable_beads()


def _draw_tentacle(beads: list, pts: list, slime: bool) -> None:
    """Pose a bead tentacle (or spray slime along it as a fallback)."""
    if _beads_ok():
        for bead, pos in zip(beads, pts):
            _place(bead, pos)
    elif slime:
        for pos in pts:
            bs.emitfx(position=pos, velocity=(0, 0, 0), count=1, scale=0.35,
                      spread=0.0, chunk_type='slime')


def _tentacle_beads(base: Sequence[float], segments: int, thick: float,
                    thin: float, owner: bs.Node | None,
                    color: Sequence[float] = _SLIME) -> list:
    """Thick at the root, thin at the tip."""
    return [_bead(base, thick + (thin - thick) * i / max(segments - 1, 1),
                  owner=owner, color=color) for i in range(segments)]


def _delete_all(nodes: list) -> None:
    for node in nodes:
        _safe_del(node)


def _tentacle_curve(base: Sequence[float], tip: Sequence[float],
                    phase: float, amp: float, segments: int) -> list[tuple]:
    """Points along a wriggling tentacle from base to tip."""
    vec = [b - a for a, b in zip(base, tip)]
    side, slen = _norm((-vec[2], 0.0, vec[0]))
    if slen < 1e-4:
        side = (1.0, 0.0, 0.0)
    pts = []
    for i in range(segments):
        frac = (i + 1) / segments
        bend = math.sin(frac * math.pi)  # Pinned at both ends.
        wave = math.sin(phase + frac * 5.0) * amp * bend
        lift = math.cos(phase * 0.7 + frac * 4.0) * amp * 0.5 * bend
        pts.append(tuple(base[k] + vec[k] * frac + side[k] * wave
                         + (lift if k == 1 else 0.0) for k in range(3)))
    return pts


# -------------------------- Sticky bomb + charge --------------------------

_TENTACLES = 3
_SEGMENTS = 6


def _tentacle_targets(spaz: Spaz, origin: Sequence[float],
                      reach: float = TENTACLE_RANGE) -> list:
    """All living enemies within tentacle reach."""
    found = []
    for node in bs.getnodes():
        if not node or node.getnodetype() != 'spaz':
            continue
        other = node.getdelegate(Spaz)
        if other is None or not other.is_alive() or not _is_enemy(spaz, other):
            continue
        _, dist = _norm([a - b for a, b in zip(node.position_center, origin)])
        if dist <= reach + 0.5:  # Reach to their body, not middle.
            found.append(node)
    return found


def _stop_tentacle(bomb: Bomb) -> None:
    bomb._bst_tentacle_timer = None  # type: ignore[attr-defined]
    for tent in getattr(bomb, '_bst_tentacles', []):
        _delete_all(tent)
    bomb._bst_tentacles = []  # type: ignore[attr-defined]
    _safe_del(getattr(bomb, '_bst_vortex_ring', None))
    bomb._bst_vortex_ring = None  # type: ignore[attr-defined]
    sbeads = getattr(bomb, '_bst_suction_beads', None)
    if sbeads:
        for blist in sbeads.values():
            _delete_all(blist)
        sbeads.clear()


def _pose_tentacles(bomb: Bomb, bnode: bs.Node, bpos: Sequence[float],
                    victims: list, grabbed: dict, tnow: float,
                    col: Sequence[float] = _SLIME,
                    thick: float = 0.17) -> None:
    """Every tentacle holds a victim (spare ones double up), or they all
    feel around while nobody is caught."""
    tentacles = bomb._bst_tentacles
    while len(tentacles) < len(victims):  # One tentacle per victim.
        tentacles.append(
            _tentacle_beads(bnode.position, _SEGMENTS, thick, 0.07, bnode,
                            color=col)
        )
    for k, tent in enumerate(tentacles):
        ang = tnow * 1.5 + k * 2.0 * math.pi / max(len(tentacles), 1)
        if victims:
            node = victims[k % len(victims)]
            reeled = grabbed[node]
            tpos = node.position_center
            wrap = 0.35 if reeled else 0.25
            tip = (tpos[0] + math.cos(ang * 2.0) * wrap,
                   tpos[1] + 0.25 * math.sin(ang * 3.0),
                   tpos[2] + math.sin(ang * 2.0) * wrap)
            amp = 0.18 if reeled else 0.3
        else:
            tip = (bpos[0] + math.cos(ang) * 0.7,
                   bpos[1] + 0.55 + 0.2 * math.sin(tnow * 3.0 + k),
                   bpos[2] + math.sin(ang) * 0.7)
            amp = 0.15
        pts = _tentacle_curve(bpos, tip, tnow * 10.0 + k * 2.0, amp,
                              _SEGMENTS)
        _draw_tentacle(tent, pts,
                       bool(victims) and int(tnow / _TICK) % 2 == 0)


def _sticky_300_nova(bomb: Bomb, blast: Blast, grabbed_refs: list,
                     source: Any, owner: Any) -> None:
    """300% Sticky Vortex detonation: bio-slime eruption + 6 clinging
    mini-sticky bombs snapped onto caught victims or fanned outward."""
    if not blast.node:
        return
    pos = blast.node.position
    _snd('bsm_slime_nova', 1.0, pos)
    expl = bs.newnode('explosion', attrs={
        'position': pos, 'radius': 2.6, 'color': _SLIME_300, 'big': False})
    bs.timer(1.1, bs.CallStrict(_safe_del, expl))
    _dark_ring(pos, (0.09, 0.34, 0.06), TENTACLE_300_RANGE * 1.9, 0.42, peak_opacity=0.68)
    _ring(pos, _SLIME_300, TENTACLE_300_RANGE * 1.75, 0.36, peak_opacity=0.44)
    nlight = bs.newnode('light', attrs={
        'position': pos, 'color': _SLIME_300, 'radius': 2.1, 'intensity': 0.52,
        'height_attenuated': False, 'lights_volumes': True,
        'volume_intensity_scale': 0.42})
    bs.animate(nlight, 'intensity', {0.0: 0.52, 0.55: 0.0})
    bs.timer(0.6, bs.CallStrict(_safe_del, nlight))
    bs.emitfx(position=pos, velocity=(0, 6.5, 0), count=56, scale=1.05,
              spread=1.9, chunk_type='slime')
    bs.emitfx(position=pos, velocity=(0, 1.8, 0), count=3,
              emit_type='tendrils', tendril_type='thin_smoke')
    # Lingering glossy green bio-slime splat on the ground.
    try:
        splat_y = pos[1] - 0.55
        bs.emitfx(position=(pos[0], splat_y, pos[2]), velocity=(0, 1.0, 0),
                  count=10, scale=0.95, spread=1.1, chunk_type='slime',
                  emit_type='stickers')
        for i in range(8):
            ang = 2.0 * math.pi * i / 8.0
            bs.emitfx(
                position=(pos[0] + math.cos(ang) * 1.9, splat_y,
                          pos[2] + math.sin(ang) * 1.9),
                velocity=(0, 0.8, 0), count=3, scale=0.75, spread=0.45,
                chunk_type='slime', emit_type='stickers',
            )
    except Exception:
        pass
    live = []
    for n in grabbed_refs:
        if n and n.getnodetype() == 'spaz':
            sp = n.getdelegate(Spaz)
            if sp is not None and sp.is_alive():
                live.append(n)
    base_ang = random.uniform(0.0, 2.0 * math.pi)
    for i in range(6):
        ang = base_ang + 2.0 * math.pi * i / 6
        if live:
            tgt = live[i % len(live)]
            to, _ = _norm([tgt.position_center[k] - pos[k] for k in range(3)])
            vel = (to[0] * 10.0, max(3.0, to[1] * 10.0 + 3.5), to[2] * 10.0)
        else:
            vel = (math.cos(ang) * 5.5, 4.5, math.sin(ang) * 5.5)
        mini = Bomb(
            position=(pos[0] + math.cos(ang) * 0.4, pos[1] + 0.45,
                      pos[2] + math.sin(ang) * 0.4),
            velocity=vel,
            bomb_type='sticky',
            blast_radius=1.6,
            bomb_scale=0.55,
            source_player=source,
            owner=owner,
        ).autoretain()
        bs.timer(0.55 + 0.08 * i,
                 bs.WeakCallStrict(mini.handlemessage, ExplodeMessage()))


def _start_tentacle(bomb: Bomb) -> None:
    """Thrown charged sticky bomb: writhing tentacles that grab every enemy
    in reach and reel them in. At 300%: Bio-Slime Vortex (5.5m reach +
    strong pull + clinging mini-sticky cluster nova)."""
    bnode = bomb.node
    if not bnode or getattr(bomb, '_exploded', False):
        return
    _stop_tentacle(bomb)
    start = bnode.position
    charge = float(getattr(bomb, '_bst_sticky_charge', 0.0)) or _bomb_charge(bomb)
    is_300 = charge >= MAX_CHARGE_TRIGGER
    reach = TENTACLE_300_RANGE if is_300 else TENTACLE_RANGE
    pull_force = TENTACLE_300_PULL if is_300 else TENTACLE_PULL
    col = _SLIME_300 if is_300 else _SLIME
    thick = 0.24 if is_300 else 0.17

    try:
        bomb._bst_tentacles = [  # type: ignore[attr-defined]
            _tentacle_beads(start, _SEGMENTS, thick, 0.07, bnode, color=col)
            for _ in range(_TENTACLES + (2 if is_300 else 0))
        ]
    except Exception:
        _disable_beads()
        bomb._bst_tentacles = []  # type: ignore[attr-defined]

    if is_300:
        vring = bs.newnode(
            'locator',
            owner=bomb.node,
            attrs={
                'shape': 'circleOutline',
                'position': start,
                'color': (0.16, 0.62, 0.10),
                'opacity': 0.56,
                'draw_beauty': True,
                'additive': False,
            },
        )
        bnode.connectattr('position', vring, 'position')
        bs.animate_array(vring, 'size', 1,
                         {0: [reach * 1.95], 0.4: [reach * 1.5],
                          0.8: [reach * 1.95]}, loop=True)
        vlight = bs.newnode('light', owner=bomb.node, attrs={
            'color': _SLIME_300, 'radius': 0.8, 'intensity': 0.36,
            'height_attenuated': False, 'lights_volumes': True,
            'volume_intensity_scale': 0.38})
        bnode.connectattr('position', vlight, 'position')
        bomb._bst_vortex_ring = vring  # type: ignore[attr-defined]
        _popup_text('БИО-ВОРОНКА!', start, _SLIME_300)

    # Grabbed enemies, in order of capture: node -> reeled in yet?
    grabbed: dict = {}
    suction_beads: dict = {}
    bomb._bst_sticky_grabbed = grabbed  # type: ignore[attr-defined]
    bomb._bst_suction_beads = suction_beads  # type: ignore[attr-defined]
    state = {'time': 0.0, 'slime_tick': 0}
    _snd('bsm_slime_grab', 0.85, start)

    if is_300 and not getattr(bomb, '_bst_300_cb', False):
        bomb._bst_300_cb = True  # type: ignore[attr-defined]
        sp = bomb._bst_tentacle_owner()
        src = bomb.get_source_player(bs.Player)
        own = bomb.owner or (sp.node if sp else None)
        bomb.add_explode_callback(
            lambda bmb, bl: _sticky_300_nova(
                bmb, bl, list(getattr(bmb, '_bst_sticky_grabbed', ())),
                src, own))

    def _step() -> None:
        state['time'] += _TICK
        tnow = state['time']
        spaz = bomb._bst_tentacle_owner()
        if spaz is None or not bnode or getattr(bomb, '_exploded', False):
            _stop_tentacle(bomb)
            return
        bpos = bnode.position

        # Let go of the dead; grab everyone (new) in reach.
        for node in list(grabbed):
            victim = node.getdelegate(Spaz) if node else None
            if victim is None or not victim.is_alive():
                del grabbed[node]
                _delete_all(suction_beads.pop(node, []))
        for node in _tentacle_targets(spaz, bpos, reach):
            if node not in grabbed:
                grabbed[node] = False
                _snd('bsm_slime_grab', 0.95, bpos)
                bs.emitfx(position=node.position_center, velocity=(0, 2, 0),
                          count=14, scale=0.65, spread=0.3,
                          chunk_type='slime')
                if is_300:
                    slist = []
                    for bi in range(2):
                        sbead = bs.newnode(
                            'locator',
                            owner=bnode,
                            attrs={
                                'shape': 'circle',
                                'position': node.position_center,
                                'color': (0.14, 0.48, 0.10),
                                'opacity': 0.72,
                                'draw_beauty': False,
                                'additive': False,
                            },
                        )
                        bs.animate_array(
                            sbead,
                            'size',
                            1,
                            {0: [0.22 + 0.04 * bi], 0.25: [0.36],
                             0.5: [0.22 + 0.04 * bi]},
                            loop=True,
                        )
                        slist.append(sbead)
                    suction_beads[node] = slist
        victims = list(grabbed)

        # Bomb and victims pull on each other.
        state['slime_tick'] += 1
        # 300% swirling bog spiral of slime droplets sweeping across 5.5 m.
        if is_300 and state['slime_tick'] % 2 == 0:
            arm_base = tnow * 3.8
            for arm in range(3):
                for frac in (0.45, 0.88):
                    a = arm_base + arm * (2.0 * math.pi / 3.0) + frac * 1.6
                    rad = reach * frac
                    spos = (
                        bpos[0] + math.cos(a) * rad,
                        bpos[1] - 0.18,
                        bpos[2] + math.sin(a) * rad,
                    )
                    bs.emitfx(
                        position=spos,
                        velocity=(-math.cos(a) * 2.2, 0.7, -math.sin(a) * 2.2),
                        count=1,
                        scale=0.58 if frac > 0.6 else 0.48,
                        spread=0.10,
                        chunk_type='slime',
                    )
        for node in victims:
            tpos = node.position_center
            slist = suction_beads.get(node)
            if slist:
                for bi, sbead in enumerate(slist):
                    if sbead:
                        sa = tnow * 4.5 + bi * math.pi
                        sbead.position = (
                            tpos[0] + math.cos(sa) * 0.42,
                            tpos[1] + 0.15 * math.sin(sa * 2.0),
                            tpos[2] + math.sin(sa) * 0.42,
                        )
            if is_300 and state['slime_tick'] % 12 == 0:
                bs.emitfx(position=tpos, velocity=(0, 1.5, 0),
                          count=6, scale=0.5, spread=0.2, chunk_type='slime')
            _, dist3 = _norm([a - b for a, b in zip(bpos, tpos)])
            if grabbed[node]:
                if dist3 > 1.25:
                    grabbed[node] = False
                else:
                    continue
            if dist3 < 0.9:
                grabbed[node] = True  # Got them: hold on until it blows.
                _snd('bsm_slime_grab', 0.85, bpos)
                continue
            # Pull horizontally with positive upward lift so a bomb stuck on
            # the ground never pins victims down into floor friction.
            hdir, hlen = _norm((bpos[0] - tpos[0], 0.0, bpos[2] - tpos[2]))
            if hlen < 0.05:
                hdir = (0.0, 0.0, 0.0)
            grounded = math.hypot(bnode.velocity[0], bnode.velocity[2]) < 0.8
            pf = pull_force * (1.25 if grounded else 1.0)
            node.handlemessage(
                'impulse', tpos[0], tpos[1], tpos[2], 0.0, 0.0, 0.0,
                pf, pf * 0.08, 0.0, 0,
                hdir[0], 0.32, hdir[2],
            )
            if not grounded:
                bnode.handlemessage(
                    'impulse', bpos[0], bpos[1], bpos[2], 0.0, 0.0, 0.0,
                    pull_force, pull_force * 0.08, 0.0, 0,
                    -hdir[0], 0.12, -hdir[2],
                )

        try:
            _pose_tentacles(bomb, bnode, bpos, victims, grabbed, tnow,
                            col=col, thick=thick)
        except Exception:
            _disable_beads()

    bomb._bst_tentacle_timer = bs.Timer(  # type: ignore[attr-defined]
        _TICK, _step, repeat=True
    )


# ---------------------------- Tentacle whip -------------------------------

_WHIP_SEGMENTS = 12


def _update_counter(spaz: Spaz) -> None:
    """Whips, then shells, show in the counter over the head (mines once out
    of both) - in the order the bomb button uses them."""
    node = spaz.node
    if not node:
        return
    if spaz._bst_whips > 0:
        node.counter_text = f'x{spaz._bst_whips}'
        node.counter_texture = _classicassets.textures.powerup_sticky_bombs.get()
    elif spaz._bst_ice_orbs > 0:
        node.counter_text = f'x{spaz._bst_ice_orbs}'
        node.counter_texture = _classicassets.textures.powerup_ice_bombs.get()
    elif spaz._bst_shots > 0:
        node.counter_text = f'x{spaz._bst_shots}'
        node.counter_texture = _classicassets.textures.powerup_bomb.get()
    else:
        _orig_set_land_mine_count(spaz, spaz.land_mine_count)


def _wrap_into_whip(spaz: Spaz, bomb: Bomb) -> None:
    """Charged punch on our sticky bomb: it turns into tentacle whips."""
    if spaz._bst_whips >= WHIP_MAX:
        return
    charge = _bomb_charge(bomb) or Spaz.bsm_take_charge(spaz)
    bpos = bomb.node.position
    bomb.handlemessage(bs.DieMessage())  # Consumed, never goes off.
    old_count = spaz._bst_whips
    spaz._bst_whips = min(WHIP_MAX, old_count + WHIP_PER_BOMB)
    added = spaz._bst_whips - old_count
    spaz._bst_whip_charges.extend([charge] * added)
    _update_counter(spaz)

    is_300 = charge >= MAX_CHARGE_TRIGGER
    col = _SLIME_300 if is_300 else _SLIME
    bs.emitfx(position=bpos, velocity=(0, 3, 0), count=22, scale=0.75,
              spread=0.45, chunk_type='slime')
    _flash(bpos, col, 0.7, 1.0, 1.1, 0.22)
    _snd('bsm_slime_grab', 1.0, bpos)
    label = f'РОЙ ЩУПАЛЕЦ x{added}!' if is_300 else 'ЩУПАЛЬЦЕ!'
    _popup_text(label, spaz.node.position, col)


def _whips_list() -> list[dict]:
    act = bs.getactivity(doraise=False)
    if act is None:
        return []
    lst = act.customdata.get('bsm_whips')
    if lst is None:
        lst = []
        act.customdata['bsm_whips'] = lst
    return lst


def _whip_taken(node: bs.Node, mine: dict | None = None) -> bool:
    """Another tentacle is already after (or holding) them."""
    whips = _whips_list()
    whips[:] = [whip for whip in whips if whip.get('claim')]
    return any(whip is not mine and whip.get('claim') == node
               for whip in whips)


def _whip_target(spaz: Spaz, facing: Sequence[float]) -> bs.Node | None:
    """Who the tentacle goes for: the closest enemy in front (horizontal
    cone, any height) nobody else's tentacle has; if all in front are
    taken, the free one nearest to where you look anywhere on the map;
    only if every enemy is taken, the one in front anyway."""
    facing, _ = _norm((facing[0], 0.0, facing[2]))
    origin = spaz.node.position_center
    min_cos = math.cos(math.radians(WHIP_ANGLE))
    cone: list = []
    free: list = []
    for node in bs.getnodes():
        if not node or node.getnodetype() != 'spaz':
            continue
        other = node.getdelegate(Spaz)
        if other is None or not other.is_alive() or not _is_enemy(spaz, other):
            continue
        tpos = node.position_center
        _, dist = _norm([a - b for a, b in zip(tpos, origin)])
        flat, flen = _norm((tpos[0] - origin[0], 0.0, tpos[2] - origin[2]))
        if dist > WHIP_RANGE or flen < 0.01:
            continue
        cos = flat[0] * facing[0] + flat[2] * facing[2]
        taken = _whip_taken(node)
        if cos >= min_cos:
            cone.append((dist / cos, taken, node))
        if not taken:
            # Off to the side counts for more than far away.
            free.append((dist * (2.0 - cos), node))
    for score, taken, node in sorted(cone, key=lambda c: c[0]):
        if not taken:
            return node
    if free:
        return min(free, key=lambda f: f[0])[1]
    return min(cone, key=lambda c: c[0])[2] if cone else None


def _ground_under(pos: Sequence[float]) -> tuple:
    """Just above the floor under a fighter (no ray casts in the game API;
    erring high keeps the tentacle visible instead of inside the floor)."""
    return (pos[0], pos[1] - 0.35, pos[2])


def _whip_curve(base: Sequence[float], tip: Sequence[float], phase: float,
                amp: float, segments: int) -> list[tuple]:
    """A tentacle standing up out of the ground: bulges upward, wriggles."""
    top = max(base[1], tip[1]) + 0.8
    ctrl = (base[0], top, base[2])
    side, slen = _norm((tip[2] - base[2], 0.0, base[0] - tip[0]))
    if slen < 1e-4:
        side = (1.0, 0.0, 0.0)
    pts = []
    for i in range(segments):
        t = (i + 1) / segments
        # Quadratic bezier: base -> (above base) -> tip.
        p = [(1 - t) ** 2 * base[k] + 2 * (1 - t) * t * ctrl[k]
             + t * t * tip[k] for k in range(3)]
        wave = math.sin(phase + t * 6.0) * amp * math.sin(t * math.pi)
        pts.append((p[0] + side[0] * wave, p[1], p[2] + side[2] * wave))
    return pts


_WHIP_BODY = 14  # Beads in the crawling body.
_WHIP_GAP = 0.3  # Spacing between them along the trail (meters).


def _fire_whip(spaz: Spaz) -> None:
    """The bomb button: a tentacle slithers out at your feet and crawls along
    the ground toward the enemy you're looking at. At 300%, crawls faster,
    lashes nearby enemies too, and slaps 5 wider mini-stickies."""
    node = spaz.node
    spaz._bst_whips -= 1
    charge = spaz._bst_whip_charges.pop(0) if spaz._bst_whip_charges else 0.0
    is_300 = charge >= MAX_CHARGE_TRIGGER
    _update_counter(spaz)

    facing = _aim_dir(spaz)
    target = _whip_target(spaz, facing)
    here = node.position
    start = _ground_under((here[0] + facing[0] * 0.8, here[1],
                           here[2] + facing[2] * 0.8))
    col = _SLIME_300 if is_300 else _SLIME
    beads = _tentacle_beads(start, max(_WHIP_BODY, _WHIP_SEGMENTS),
                            0.52 if is_300 else 0.45, 0.18, None, color=col)
    head_light = bs.newnode('light', attrs={
        'position': start, 'color': col, 'radius': 0.25 if is_300 else 0.16,
        'intensity': 0.42 if is_300 else 0.30, 'height_attenuated': False,
        'lights_volumes': True, 'volume_intensity_scale': 0.35})
    source = spaz.source_player
    glide = _glider(head_light, start)
    crawl_spd = WHIP_300_CRAWL_SPEED if is_300 else WHIP_CRAWL_SPEED
    state: dict[str, Any] = {'time': 0.0, 'phase': 'crawl', 'victim': None,
                             'minis': [], 'head': start, 'trail': [start],
                             'crawled': 0.0, 'base': start, 'claim': target,
                             'last_dir': facing, 'straight_goal': None,
                             'timer': None}
    whips = _whips_list()
    whips.append(state)

    bs.emitfx(position=start, velocity=(0, 4, 0), count=10, scale=0.7,
              spread=0.3, chunk_type='rock')
    bs.emitfx(position=start, count=1, emit_type='tendrils',
              tendril_type='smoke')
    _snd('bsm_slime_whip', 0.95, start)
    spaz_ref = weakref.ref(spaz)

    def _finish() -> None:
        if state in whips:
            whips.remove(state)
        sp = spaz_ref()
        if sp is not None:
            timers = sp._bst_whip_timers
            if state['timer'] in timers:
                timers.remove(state['timer'])
        state['timer'] = None
        _delete_all(beads)
        _safe_del(head_light)

    def _slime_body(pts: list) -> None:
        """Slime all along the body: visible even if the beads aren't."""
        for pos in pts[::2]:
            bs.emitfx(position=pos, velocity=(0.0, 0.6, 0.0), count=1,
                      scale=0.55, spread=0.04, chunk_type='slime')

    def _dodged(victim_node: bs.Node) -> str | None:
        """Jumping over it or parrying it beats the tentacle."""
        victim = victim_node.getdelegate(Spaz)
        if victim is None:
            return None
        if getattr(victim, '_ab_active', False):
            return 'parry'
        since_jump = bs.time() * 1000.0 - getattr(victim, 'last_jump_time_ms',
                                                  -9999)
        if since_jump < 700 or victim_node.velocity[1] > 2.0:
            return 'jump'
        return None

    def _latch(victim_node: bs.Node) -> None:
        sp = spaz_ref()
        dodge = _dodged(victim_node)
        if dodge is not None:
            vpos = victim_node.position_center
            if dodge == 'parry':
                _snd('bsm_shield_parry', 0.85, vpos)
            else:
                _snd('swip', 0.8, vpos)
            bs.emitfx(position=vpos, velocity=(0, 2, 0), count=8, scale=0.5,
                      spread=0.3, chunk_type='slime')
            state['phase'] = 'flail'
            state['flail_until'] = state['time'] + 0.4
            return
        state['phase'] = 'hold'
        state['victim'] = victim_node
        state['claim'] = victim_node
        state['hold_until'] = state['time'] + WHIP_FUSE + 0.45
        vpos = victim_node.position_center
        bs.emitfx(position=vpos, velocity=(0, 3, 0), count=22, scale=0.75,
                  spread=0.45, chunk_type='slime')
        # Tight splash crown on latch.
        for ci in range(10):
            ang = 2.0 * math.pi * ci / 10.0
            bs.emitfx(
                position=(vpos[0] + math.cos(ang) * 0.25, vpos[1],
                          vpos[2] + math.sin(ang) * 0.25),
                velocity=(math.cos(ang) * 4.2, 3.6, math.sin(ang) * 4.2),
                count=1,
                scale=0.62 if ci % 2 == 0 else 0.45,
                spread=0.06,
                chunk_type='slime',
            )
        _dark_ring(victim_node.position, (0.10, 0.38, 0.06), 2.1, 0.26, peak_opacity=0.66)
        _snd('bsm_slime_grab', 1.0, vpos)
        if is_300:
            _dark_ring(victim_node.position, _SLIME_300, 3.8, 0.35, peak_opacity=0.62)
            bs.timer(WHIP_FUSE, bs.CallStrict(_snd, 'bsm_slime_nova', 0.9, vpos))

        blast = 1.2 + min(1.0, charge / 1000.0)
        mini_count = WHIP_300_MINIS if is_300 else 4
        for i in range(mini_count):
            ang = i * 2.0 * math.pi / mini_count + math.pi / 4
            off = (math.cos(ang) * 0.35, 0.15 * (1 if i % 2 else -1),
                   math.sin(ang) * 0.35)
            mini = Bomb(
                position=tuple(vpos[k] + off[k] for k in range(3)),
                velocity=(0.0, 0.0, 0.0),
                bomb_type='sticky',
                blast_radius=blast,
                bomb_scale=0.5,
                source_player=source,
                owner=node if node else None,
            ).autoretain()
            state['minis'].append({
                'bomb': mini, 'off': off, 'target': victim_node,
                'latched': True,
            })
            bs.timer(WHIP_FUSE + 0.09 * i,
                     bs.WeakCallStrict(mini.handlemessage, ExplodeMessage()))

        # 300% Swarm Whip: also lashes up to 2 nearby secondary enemies!
        if is_300 and sp is not None:
            lashed = 0
            for extra_n in _tentacle_targets(sp, vpos, WHIP_300_LASH_RANGE):
                if extra_n == victim_node:
                    continue
                epos = extra_n.position_center
                to, _ = _norm([epos[k] - vpos[k] for k in range(3)])
                bs.emitfx(position=epos, velocity=(0, 2.5, 0), count=14,
                          scale=0.6, spread=0.35, chunk_type='slime')
                for j in range(2):
                    off2 = (0.25 if j == 0 else -0.25, 0.2, 0.0)
                    m2 = Bomb(
                        position=(vpos[0] + to[0] * 0.4, vpos[1] + 0.2,
                                  vpos[2] + to[2] * 0.4),
                        velocity=(to[0] * 12.0 + (0.4 if j == 0 else -0.4),
                                  max(2.0, to[1] * 12.0 + 2.5),
                                  to[2] * 12.0),
                        bomb_type='sticky',
                        blast_radius=1.6,
                        bomb_scale=0.45,
                        source_player=source,
                        owner=node if node else None,
                    ).autoretain()
                    if m2.node:
                        _unleash(m2.node)
                    state['minis'].append({
                        'bomb': m2, 'off': off2, 'target': extra_n,
                        'latched': False, 'latch_at': state['time'] + 0.16,
                    })
                    bs.timer(WHIP_FUSE + 0.15 * j,
                             bs.WeakCallStrict(m2.handlemessage,
                                               ExplodeMessage()))
                lashed += 1
                if lashed >= 2:
                    break

    def _rear_up(victim: bs.Node | None) -> None:
        state['phase'] = 'rise'
        state['rise_at'] = state['time']
        state['base'] = state['head']
        state['rise_victim'] = victim
        bs.emitfx(position=state['head'], velocity=(0, 6, 0), count=12,
                  scale=0.8, spread=0.4, chunk_type='rock')
        _snd('bsm_mine_deploy', 0.85, state['head'])

    def _body_along_trail() -> list[tuple]:
        """Beads laid back along the path the head took, wriggling."""
        trail = state['trail']
        pts = []
        idx = len(trail) - 1
        carry = 0.0
        prev = trail[idx]
        tnow = state['time']
        for i in range(len(beads)):
            want = i * _WHIP_GAP
            while idx > 0 and carry < want:
                seg = math.dist(trail[idx], trail[idx - 1])
                if carry + seg >= want:
                    frac = (want - carry) / max(seg, 1e-6)
                    prev = tuple(trail[idx][k] + (trail[idx - 1][k]
                                 - trail[idx][k]) * frac for k in range(3))
                    break
                carry += seg
                idx -= 1
                prev = trail[idx]
            # Side-to-side slither and a hump off the ground.
            wave = math.sin(tnow * 10.0 - i * 0.7) * 0.18
            pts.append((prev[0] + facing[2] * wave, prev[1] + 0.15
                        + 0.08 * abs(math.sin(tnow * 8.0 - i * 0.5)),
                        prev[2] - facing[0] * wave))
        return pts

    def _step() -> None:
        sp = spaz_ref()
        if sp is None:
            _finish()
            return
        state['time'] += _TICK
        tnow = state['time']
        phase = state['phase']
        if phase == 'crawl':
            victim = target.getdelegate(Spaz) if target else None
            homing = victim is not None and victim.is_alive()
            if homing:
                goal = _ground_under(target.position)
            else:
                if state['straight_goal'] is None:
                    ldir = state['last_dir']
                    state['straight_goal'] = tuple(
                        state['head'][k] + ldir[k] * 8.0 for k in range(3))
                goal = state['straight_goal']
            move, dist = _norm([a - b for a, b in zip(goal, state['head'])])
            if homing and dist > 0.01:
                state['last_dir'] = move
            step = crawl_spd * _TICK
            head = goal if dist <= step else tuple(
                state['head'][k] + move[k] * step for k in range(3))
            state['crawled'] += min(step, dist)
            state['head'] = head
            state['trail'].append(head)
            if len(state['trail']) > 200:
                state['trail'] = state['trail'][-200:]
            for vnode in _tentacle_targets(sp, head):
                if vnode != target and _whip_taken(vnode, state):
                    continue
                if (math.hypot(vnode.position[0] - head[0],
                               vnode.position[2] - head[2]) < 1.0
                        and abs(vnode.position[1] - head[1]) < 1.4):
                    _rear_up(vnode)
                    break
            else:
                if (not homing and dist <= step) or tnow > WHIP_CRAWL_TIME:
                    _rear_up(None)
            if state['phase'] == 'crawl':
                try:
                    body = _body_along_trail()
                    _draw_tentacle(beads, body, False)
                    _glide_to(glide, head)
                    if int(tnow / _TICK) % 2 == 0:
                        _slime_body(body)
                except Exception:
                    _disable_beads()
                if int(tnow / _TICK) % 2 == 0:
                    w_tick = int(tnow / _TICK)
                    bs.emitfx(
                        position=head,
                        velocity=(0, 1.0, 0),
                        count=3,
                        scale=0.74 if w_tick % 4 == 0 else 0.42,
                        spread=0.14,
                        chunk_type='slime',
                    )
                    try:
                        bs.emitfx(
                            position=(head[0], head[1] + 0.02, head[2]),
                            velocity=(0, 0.4, 0),
                            count=1,
                            scale=0.68 if w_tick % 4 == 0 else 0.42,
                            spread=0.10,
                            chunk_type='slime',
                            emit_type='stickers',
                        )
                    except Exception:
                        pass
                if int(tnow / _TICK) % 3 == 0:
                    _snd('sticky_impact', 0.2, head)
                return
            phase = state['phase']
        base = state['base']
        if phase == 'rise':
            grow = min(1.0, (tnow - state['rise_at']) / 0.25)
            victim = state.get('rise_victim')
            goal = (victim.position_center if victim
                    else (base[0], base[1] + WHIP_HEIGHT, base[2]))
            tip = tuple(base[k] + (goal[k] - base[k]) * grow
                        for k in range(3))
            if grow >= 1.0:
                alive = victim.getdelegate(Spaz) if victim else None
                if alive is not None and alive.is_alive():
                    _latch(victim)
                else:
                    state['phase'] = 'flail'
                    state['flail_until'] = tnow + 0.6
        elif phase == 'hold':
            vnode = state['victim']
            vpos = vnode.position_center if vnode else (
                base[0], base[1] + WHIP_HEIGHT * 0.6, base[2])
            tip = (vpos[0] + 0.25 * math.cos(tnow * 8.0), vpos[1] + 0.2,
                   vpos[2] + 0.25 * math.sin(tnow * 8.0))
            for entry in state['minis']:
                mini = entry['bomb']
                anchor = entry['target']
                off = entry['off']
                if not mini.node or not anchor:
                    continue
                apos = anchor.position_center
                if not entry['latched']:
                    if (math.dist(mini.node.position, apos) < 1.0
                            or tnow >= entry.get('latch_at', 0.0)):
                        entry['latched'] = True
                    else:
                        continue
                goal = tuple(apos[k] + off[k] for k in range(3))
                mini.node.velocity = tuple(
                    (g - p) * 15.0 for g, p in zip(goal, mini.node.position))
            if tnow >= state['hold_until'] or not vnode:
                state['phase'] = 'sink'
                state['sink_from'] = tip
                state['sink_at'] = tnow
                _snd('swip', 0.8, base)
        elif phase == 'flail':
            tip = (base[0] + 0.8 * math.cos(tnow * 6.0),
                   base[1] + WHIP_HEIGHT * (0.8 + 0.1 * math.sin(tnow * 9)),
                   base[2] + 0.8 * math.sin(tnow * 6.0))
            if tnow >= state['flail_until']:
                state['phase'] = 'sink'
                state['sink_from'] = tip
                state['sink_at'] = tnow
        else:  # Sinking back into the ground.
            frac = min(1.0, (tnow - state['sink_at']) / 0.3)
            src = state['sink_from']
            tip = tuple(src[k] + (base[k] - src[k]) * frac for k in range(3))
            if frac >= 1.0:
                _finish()
                return
        amp = 0.35 if state['phase'] in ('rise', 'flail') else 0.15
        try:
            pts = _whip_curve(base, tip, tnow * 12.0, amp, len(beads))
            _draw_tentacle(beads, pts, False)
            _glide_to(glide, tip)
            if int(tnow / _TICK) % 2 == 0:  # Always visible, even w/o beads.
                _slime_body(pts)
        except Exception:
            _disable_beads()

    state['timer'] = bs.Timer(_TICK, _step, repeat=True)
    spaz._bst_whip_timers.append(state['timer'])
    _step()


def _glider(node: bs.Node, start: Sequence[float]) -> dict:
    """Moves a node's position smoothly between our 30 ms ticks: the engine
    interpolates along curves we only re-aim each tick (no new nodes)."""
    glide: dict[str, Any] = {'node': node, 'last': tuple(start),
                             'curves': None}
    try:
        gnode = bs.getactivity().globalsnode
        combine = bs.newnode('combine', owner=node, attrs={'size': 3})
        curves = []
        for i in range(3):
            curve = bs.newnode('animcurve', owner=node, name='Driving')
            gnode.connectattr('time', curve, 'in')
            curve.times = [0]
            curve.values = [start[i]]
            curve.connectattr('out', combine, f'input{i}')
            curves.append(curve)
        combine.connectattr('output', node, 'position')
        glide['curves'] = curves
    except Exception:
        glide['curves'] = None  # Then it just jumps tick to tick.
    return glide


def _glide_to(glide: dict, pos: Sequence[float]) -> None:
    node = glide['node']
    if not node:
        return
    curves = glide['curves']
    if curves is None:
        node.position = tuple(pos)
        return
    now = int(bs.time() * 1000.0)
    step = int(_TICK * 1000.0)
    for i, curve in enumerate(curves):
        curve.times = [0, step]
        curve.values = [glide['last'][i], pos[i]]
        curve.offset = now
    glide['last'] = tuple(pos)


# ---------------------------- Nuclear suicide -----------------------------

_QTE_KEYS = {
    'jump': ('button_jump', 'ПРЫЖОК', (0.3, 1.0, 0.3)),
    'punch': ('button_punch', 'УДАР', (1.0, 0.85, 0.2)),
    'bomb': ('button_bomb', 'БОМБА', (1.0, 0.3, 0.25)),
    'pickup': ('button_pick_up', 'СХВАТИТЬ', (0.35, 0.6, 1.0)),
}


def _screen_text(text: str, pos: tuple, color: Sequence[float],
                 scale: float) -> bs.Node:
    return bs.newnode(
        'text',
        attrs={
            'text': text,
            'position': pos,
            'h_attach': 'center',
            'v_attach': 'center',
            'h_align': 'center',
            'v_align': 'center',
            'color': (color[0], color[1], color[2], 1.0),
            'scale': scale,
            'shadow': 1.0,
            'flatness': 1.0,
        },
    )


def _start_nuke_qte(spaz: Spaz, source_player: Any = None) -> None:
    """The cursed one parried their own curse: a QTE decides the nuke."""
    node = spaz.node
    node.invincible = True  # Nothing may set the curse off mid-QTE.
    spaz._curse_timer = None  # pylint: disable=protected-access
    node.curse_death_time = 0
    used_slots: set[int] = set()
    for other_n in bs.getnodes():
        if other_n and other_n.getnodetype() == 'spaz':
            other = other_n.getdelegate(Spaz)
            oq = getattr(other, '_bst_qte', None)
            if oq is not None and not oq.get('done', False):
                used_slots.add(int(oq.get('slot', 0)))
    slot = 0
    while slot in used_slots:
        slot += 1
    ox = (0 if slot == 0
          else (1 if slot % 2 else -1) * 260 * ((slot + 1) // 2))
    oy = -30 * slot
    keys = [random.choice(list(_QTE_KEYS)) for _ in range(NUKE_QTE_KEYS)]
    qte: dict[str, Any] = {'keys': keys, 'idx': 0, 'nodes': [],
                           'time': 0.0, 'done': False,
                           'slot': slot, 'offset': (ox, oy),
                           'source_player': source_player}
    spaz._bst_qte = qte

    head = _screen_text('СПАРИРОВАЛ ПРОКЛЯТИЕ! ЖМИ!', (ox, 170 + oy),
                        (1.0, 0.35, 0.25), 1.4)
    timer_text = _screen_text('', (ox, 125 + oy), (1.0, 1.0, 1.0), 1.1)
    qte['fixed'] = [head, timer_text]
    _seq(node.position, (0, 'alarm', 0.7), (0, 'orchestra_hit3', 0.8),
         (0.05, 'shield_hit', 0.8))
    _show_qte_key(spaz)
    spaz_ref = weakref.ref(spaz)

    def _tick() -> None:
        sp = spaz_ref()
        if sp is None or qte['done']:
            return
        qte['time'] += 0.05
        left = NUKE_QTE_TIME - qte['time']
        if timer_text:
            timer_text.text = f'{max(0.0, left):.1f}'
        if left <= 0:
            _qte_finish(sp, success=False)

    qte['timer'] = bs.Timer(0.05, _tick, repeat=True)


def _show_qte_key(spaz: Spaz) -> None:
    qte = spaz._bst_qte
    for old in qte['nodes']:
        _safe_del(old)
    ox, oy = qte.get('offset', (0, 0))
    key = qte['keys'][qte['idx']]
    tex_name, label, color = _QTE_KEYS[key]
    # A big glow in the button's color behind it: readable at a glance.
    glow = bs.newnode(
        'image',
        attrs={
            'texture': _classicassets.textures.light_soft.get(),
            'position': (ox, oy),
            'scale': (10, 10),
            'attach': 'center',
            'absolute_scale': True,
            'color': color,
            'opacity': 0.85,
        },
    )
    bs.animate_array(glow, 'scale', 2, {0: (10, 10), 0.12: (460, 460)})
    img = bs.newnode(
        'image',
        attrs={
            'texture': getattr(_classicassets.textures, tex_name).get(),
            'position': (ox, oy),
            'scale': (10, 10),
            'attach': 'center',
            'absolute_scale': True,
            'color': tuple(0.35 + 0.65 * c for c in color),
        },
    )
    bs.animate_array(img, 'scale', 2,
                     {0: (10, 10), 0.08: (230, 230), 0.14: (190, 190)})
    text = _screen_text(label, (ox, -130 + oy), color, 1.6)
    step = _screen_text(f'{qte["idx"] + 1} / {NUKE_QTE_KEYS}',
                        (ox, -175 + oy), (0.8, 0.8, 0.8), 0.9)
    qte['nodes'] = [glow, img, text, step]
    _snd('race_beep1', 0.8)


def _qte_input(spaz: Spaz, key: str) -> None:
    qte = spaz._bst_qte
    if qte is None or qte['done']:
        return
    if key != qte['keys'][qte['idx']]:
        _qte_finish(spaz, success=False)
        return
    qte['idx'] += 1
    _snd('ding_small_high', 0.9)
    if qte['idx'] >= NUKE_QTE_KEYS:
        _qte_finish(spaz, success=True)
    else:
        _show_qte_key(spaz)


def _qte_finish(spaz: Spaz, success: bool) -> None:
    qte = spaz._bst_qte
    if qte is None or qte['done']:
        return
    qte['done'] = True
    qte['timer'] = None
    for old in qte['nodes'] + qte['fixed']:
        _safe_del(old)
    node = spaz.node
    if not success:
        spaz._bst_qte = None
        _snd('boo', 0.6)
        if node:
            node.invincible = False
            _orig_curse_explode(spaz, qte.get('source_player'))
        return
    _snd('race_beep2', 1.0)
    _start_nuke(spaz)


def _nuke_begin_fx(gnode: bs.Node) -> dict[str, Any]:
    """Acquire refcounted nuke globals protection on activity.customdata."""
    activity = bs.getactivity(doraise=False)
    gs = _gstate(activity)
    count = int(gs['nuke_count'])
    if count <= 0 or gs['nuke_saved'] is None:
        count = 0
        ch_orig = gs.get('chroma_orig')
        if ch_orig is not None:
            gnode.tint = ch_orig
            gs['chroma_orig'] = None
            gs['chroma_token'] = None
        if_orig = gs['if_orig']
        if if_orig is not None:
            if len(if_orig) == 3 and isinstance(if_orig[0], tuple):
                gnode.tint = if_orig[0]
                gnode.vignette_outer = if_orig[1]
                gnode.vignette_inner = if_orig[2]
            else:
                gnode.tint = if_orig
            gs['if_orig'] = None
        panda_v = gs['panda_orig_v']
        if panda_v is not None:
            gnode.vignette_outer = panda_v[0]
            gnode.vignette_inner = panda_v[1]
            gs['panda_orig_v'] = None
        gs['nuke_saved'] = (
            tuple(gnode.tint),
            tuple(gnode.ambient_color),
            tuple(gnode.vignette_outer),
            tuple(gnode.vignette_inner),
            tuple(gnode.area_of_interest_bounds),
        )
    gs['nuke_count'] = count + 1
    gs['nuke_active'] = True
    orig_tint, orig_amb, orig_vo, orig_vi, orig_aoi = gs['nuke_saved']
    return {
        'tint': orig_tint,
        'ambient_color': orig_amb,
        'vignette_outer': orig_vo,
        'vignette_inner': orig_vi,
        'aoi': orig_aoi,
        'slow': gnode.slow_motion,
        'focus': {},
        'fx_released': False,
        'act_ref': weakref.ref(activity) if activity is not None else None,
    }


def _nuke_end_fx(gnode: bs.Node, saved: dict[str, Any]) -> None:
    """Release refcounted nuke globals protection; restore when count == 0."""
    if saved.get('fx_released'):
        return
    saved['fx_released'] = True
    try:
        if not gnode:
            return
        act_ref = saved.get('act_ref')
        act = act_ref() if act_ref is not None else bs.getactivity(doraise=False)
        gs = _gstate(act)
        count = max(0, int(gs['nuke_count']) - 1)
        gs['nuke_count'] = count
        if count == 0:
            orig = gs['nuke_saved']
            gs['nuke_active'] = False
            if orig is not None:
                try:
                    gnode.tint = orig[0]
                    gnode.ambient_color = orig[1]
                    gnode.vignette_outer = orig[2]
                    gnode.vignette_inner = orig[3]
                    gnode.area_of_interest_bounds = orig[4]
                except Exception:
                    pass
            gs['nuke_saved'] = None
    except Exception:
        pass


def _nuke_tint_step(gnode: bs.Node, tint: tuple, is_last: bool,
                    saved: dict[str, Any]) -> None:
    try:
        act_ref = saved.get('act_ref')
        act = act_ref() if act_ref is not None else bs.getactivity(doraise=False)
        if gnode and int(_gstate(act)['nuke_count']) <= 1:
            gnode.tint = tint
    except Exception:
        pass
    if is_last:
        _nuke_end_fx(gnode, saved)


def _start_nuke(spaz: Spaz) -> None:
    """Countdown to the nuclear blast: alarm, rising glow, red world."""
    node = spaz.node
    activity = bs.getactivity()
    gnode = activity.globalsnode
    saved = _nuke_begin_fx(gnode)
    text = _screen_text('ЯДЕРНЫЙ ЗАРЯД', (0, 150), (1.0, 0.25, 0.15), 1.8)
    count = _screen_text(f'{NUKE_COUNTDOWN:.1f}', (0, 80), (1.0, 1.0, 1.0),
                         2.2)
    light = bs.newnode(
        'light',
        owner=node,
        attrs={'color': (0.98, 0.26, 0.10), 'radius': 0.45,
               'height_attenuated': False, 'lights_volumes': True,
               'volume_intensity_scale': 0.42},
    )
    node.connectattr('position_center', light, 'position')
    bs.animate(light, 'intensity', {0: 0.32, 0.25: 0.72, 0.5: 0.32}, loop=True)
    bs.animate(light, 'radius', {0: 0.45, NUKE_COUNTDOWN: 1.3})
    _seq(node.position, (0, 'bsm_nuke_alarm', 1.0), (0, 'announce_three', 1.0),
         (NUKE_COUNTDOWN - 2.0, 'announce_two', 1.0),
         (NUKE_COUNTDOWN - 1.0, 'announce_one', 1.0),
         (NUKE_COUNTDOWN - 1.0, 'laser', 0.8))
    state = {'time': 0.0}
    holder: list[bs.Timer] = []

    def _drop_holder() -> None:
        holder.clear()
        if holder in _NUKE_TIMERS:
            _NUKE_TIMERS.remove(holder)

    def _tick() -> None:
        try:
            state['time'] += 0.05
            tnow = state['time']
            if not node or not spaz.is_alive() or not gnode:
                # They died before it went off: put the world back.
                _drop_holder()
                _restore_world(gnode, saved)
                _nuke_end_fx(gnode, saved)
                _safe_del(text)
                _safe_del(count)
                spaz._bst_qte = None
                return
            # Exact time to the blast (game time, so slow-mo slows it too).
            if count:
                count.text = f'{max(0.0, NUKE_COUNTDOWN - tnow):.1f}'
            # The world goes red with soft amber-red vignette breathing.
            red = min(1.0, tnow / NUKE_COUNTDOWN)
            orig = saved['tint']
            gnode.tint = (orig[0] * (1.0 + 0.35 * red),
                          orig[1] * (1.0 - 0.35 * red),
                          orig[2] * (1.0 - 0.45 * red))
            breath = 0.5 + 0.5 * math.sin(tnow * 6.5)
            mix = (0.25 + 0.25 * breath) * red
            vo = saved['vignette_outer']
            gnode.vignette_outer = (
                vo[0] + (0.62 - vo[0]) * mix,
                vo[1] + (0.24 - vo[1]) * mix,
                vo[2] + (0.16 - vo[2]) * mix,
            )
            # Energy sucked into them from all around.
            pos = node.position_center
            ang = tnow * 9.0
            out = (math.cos(ang) * 2.0, 0.6 * math.sin(ang * 1.7),
                   math.sin(ang) * 2.0)
            bs.emitfx(position=tuple(pos[k] + out[k] for k in range(3)),
                      velocity=tuple(-out[k] * 3.0 for k in range(3)),
                      count=3, scale=0.7, spread=0.05, chunk_type='spark')
            # Rising dark soot/amber ring every ~0.5 s during countdown.
            if int(tnow * 20) % 10 == 0:
                try:
                    fpos = node.position
                    sring = bs.newnode(
                        'locator',
                        attrs={
                            'shape': 'circleOutline',
                            'color': (0.42, 0.26, 0.18) if int(tnow * 20) % 20 == 0 else (0.92, 0.36, 0.12),
                            'opacity': 0.52,
                            'draw_beauty': True,
                            'additive': False,
                        },
                    )
                    scomb = bs.newnode('combine', owner=sring,
                                       attrs={'size': 3})
                    scomb.connectattr('output', sring, 'position')
                    scomb.input0 = fpos[0]
                    scomb.input2 = fpos[2]
                    bs.animate(scomb, 'input1',
                               {0: fpos[1] + 0.1, 0.85: fpos[1] + 2.4})
                    bs.animate_array(sring, 'size', 1,
                                     {0: [0.65], 0.85: [3.1]})
                    bs.animate(sring, 'opacity', {0: 0.52, 0.85: 0.0})
                    bs.timer(0.9, bs.CallStrict(_safe_del, sring))
                except Exception:
                    pass
            if int(tnow * 20) % 5 == 0:
                _snd('tick', 0.7, pos)
            if tnow >= NUKE_COUNTDOWN - NUKE_SLOWMO and not saved.get('zoomed'):
                saved['zoomed'] = True
                _nuke_close_up(gnode, node, saved)
            if tnow >= NUKE_COUNTDOWN:
                _drop_holder()
                _safe_del(text)
                _safe_del(count)
                _detonate(spaz, gnode, saved)
        except Exception:
            logging.exception('BSM: nuke countdown error')
            _drop_holder()
            _restore_world(gnode, saved)
            _nuke_end_fx(gnode, saved)
            _safe_del(text)
            _safe_del(count)
            if node:
                node.invincible = False
            spaz._bst_qte = None

    holder.append(bs.Timer(0.05, _tick, repeat=True))
    _NUKE_TIMERS.append(holder)


# Running nuke countdowns (nothing else in the game holds on to them).
_NUKE_TIMERS: list[list] = []


def _nuke_close_up(gnode: bs.Node, node: bs.Node, saved: dict) -> None:
    """The very last moment: slow motion and the camera closing in."""
    try:
        _slowmo_on(gnode)
        saved['slow_held'] = True
    except Exception:
        pass
    try:
        pos = node.position
        gnode.area_of_interest_bounds = (pos[0] - 2.5, pos[1] - 1.5,
                                         pos[2] - 2.5, pos[0] + 2.5,
                                         pos[1] + 2.5, pos[2] + 2.5)
        for other in bs.getnodes():
            if other and other != node and other.getnodetype() == 'spaz':
                saved['focus'][other] = other.is_area_of_interest
                other.is_area_of_interest = False
        act_now = saved.get('act_ref')() if saved.get('act_ref') else bs.getactivity(doraise=False)
        for anc in _gstate(act_now).get('map_lock_nodes', ()):
            if anc:
                saved['focus'][anc] = anc.is_area_of_interest
                anc.is_area_of_interest = False
    except Exception:
        pass
    bs.emitfx(position=node.position_center, emit_type='distortion',
              spread=2.0)
    _seq(node.position, (0, 'orchestra_hit_big2', 0.8), (0, 'hiss', 0.8))


def _restore_world(gnode: bs.Node, saved: dict) -> None:
    if saved.pop('slow_held', False):
        _slowmo_off(gnode)
    try:
        act_ref = saved.get('act_ref')
        act = act_ref() if act_ref is not None else bs.getactivity(doraise=False)
        if gnode and int(_gstate(act)['nuke_count']) <= 1:
            gnode.area_of_interest_bounds = saved['aoi']
        for other, val in saved['focus'].items():
            if other:
                other.is_area_of_interest = val
    except Exception:
        pass


def _detonate(spaz: Spaz, gnode: bs.Node, saved: dict) -> None:
    """The nuke: flash, a mushroom cloud, fire across the map, and
    everyone on it gone (unless they parry the blast)."""
    node = spaz.node
    try:
        _restore_world(gnode, saved)
        if not node or not gnode:
            _nuke_end_fx(gnode, saved)
            return
        center = node.position
        source = spaz.source_player
        bounds = saved['aoi']

        # Warm golden-amber flare settling back to normal (never blinding white or disco).
        orig = saved['tint']
        flash = (orig[0] * 1.32, orig[1] * 1.12, orig[2] * 0.82)
        steps = 22
        for i in range(steps + 1):
            frac = i / steps
            tint = tuple(f + (o - f) * frac for f, o in zip(flash, orig))
            bs.timer(0.1 * i, bs.CallStrict(
                _nuke_tint_step, gnode, tint, i == steps, saved))

        # Authentic fireball core + dark soot mushroom column lit by 2 warm orange tiers.
        core = bs.newnode('explosion', attrs={
            'position': center, 'radius': 6.0,
            'color': (1.0, 0.56, 0.16), 'big': True})
        bs.timer(2.0, bs.CallStrict(_safe_del, core))
        for i in range(14):
            epos = (random.uniform(bounds[0], bounds[3]),
                    center[1] + random.uniform(-0.5, 1.5),
                    random.uniform(bounds[2], bounds[5]))
            delay = 0.08 + 0.04 * i
            bs.timer(delay, bs.CallStrict(_nuke_fire, epos))
        # Dark ash stem + glowing orange underside of the cap.
        for i in range(14):
            bs.timer(0.045 * i, bs.CallStrict(
                bs.emitfx,
                position=(center[0], center[1] + 0.72 * i, center[2]),
                count=3, emit_type='tendrils', tendril_type='smoke'))
            if i % 2 == 0:
                bs.timer(0.045 * i, bs.CallStrict(
                    bs.emitfx,
                    position=(center[0], center[1] + 0.72 * i, center[2]),
                    velocity=(0, 3.8, 0), count=4, scale=0.62, spread=0.55,
                    chunk_type='rock'))
        under_cap = bs.newnode(
            'locator',
            attrs={
                'shape': 'circle',
                'position': (center[0], center[1] + 7.4, center[2]),
                'color': (0.12, 0.10, 0.10),
                'opacity': 0.0,
                'size': [6.2],
                'draw_beauty': False,
                'additive': False,
            },
        )
        bs.animate(under_cap, 'opacity', {0: 0.0, 0.52: 0.62, 2.6: 0.0})
        bs.timer(2.7, bs.CallStrict(_safe_del, under_cap))
        for l_y, l_col, l_rad, l_int in (
            (1.6, (1.0, 0.42, 0.08), 3.6, 0.85),
            (8.6, (1.0, 0.58, 0.18), 3.2, 0.70),
        ):
            tier_light = bs.newnode(
                'light',
                attrs={
                    'position': (center[0], center[1] + l_y, center[2]),
                    'color': l_col,
                    'radius': l_rad,
                    'height_attenuated': False,
                    'lights_volumes': True,
                    'volume_intensity_scale': 0.46,
                },
            )
            bs.animate(tier_light, 'intensity', {0: 0.0, 0.45: l_int, 2.4: 0.0})
            bs.timer(2.5, bs.CallStrict(_safe_del, tier_light))
        for i in range(12):
            ang = 2.0 * math.pi * i / 12
            bs.timer(0.58, bs.CallStrict(
                bs.emitfx, position=(center[0] + math.cos(ang) * 2.8,
                                     center[1] + 9.2,
                                     center[2] + math.sin(ang) * 2.8),
                count=2, emit_type='tendrils', tendril_type='smoke'))
        # Crisp pale Wilson condensation ring aloft expanding cleanly.
        wilson = bs.newnode(
            'locator',
            attrs={
                'shape': 'circleOutline',
                'position': (center[0], center[1] + 3.0, center[2]),
                'color': (0.86, 0.88, 0.92),
                'opacity': 0.60,
                'draw_beauty': True,
                'additive': False,
            },
        )
        bs.animate_array(wilson, 'size', 1, {0: [1.3], 1.15: [16.0]})
        bs.animate(wilson, 'opacity', {0: 0.60, 0.82: 0.34, 1.15: 0.0})
        bs.timer(1.2, bs.CallStrict(_safe_del, wilson))
        # Sparse falling ash drifting across the arena over 3.5 s.
        ash_state = {'step': 0}
        ash_holder: list = []
        ash_act = bs.getactivity(doraise=False)
        ash_act_ref = weakref.ref(ash_act) if ash_act is not None else None

        def _ash_tick() -> None:
            stopping = False
            try:
                ash_state['step'] += 1
                cur = bs.getactivity(doraise=False)
                if (
                    ash_state['step'] > 14
                    or (ash_act_ref is not None and cur is not ash_act_ref())
                ):
                    stopping = True
                    return
                apos = (
                    random.uniform(bounds[0], bounds[3]),
                    center[1] + random.uniform(5.0, 7.5),
                    random.uniform(bounds[2], bounds[5]),
                )
                bs.emitfx(
                    position=apos,
                    velocity=(random.uniform(-0.6, 0.6), -1.6,
                              random.uniform(-0.6, 0.6)),
                    count=2,
                    scale=0.32,
                    spread=0.9,
                    chunk_type='rock' if ash_state['step'] % 2 == 0 else 'sweat',
                )
            except Exception:
                stopping = True
            finally:
                if stopping and ash_holder:
                    _FX_TIMERS.discard(ash_holder[0])

        ash_holder.append(bs.Timer(0.25, _ash_tick, repeat=True))
        _FX_TIMERS.add(ash_holder[0])
        # Ground blast waves: dark soot dust wall + warm amber shock edge.
        _dark_ring(center, (0.28, 0.20, 0.14), 60.0, 1.25, peak_opacity=0.68, start_size=0.6)
        _ring(center, (0.98, 0.56, 0.20), 58.0, 1.20, peak_opacity=0.45,
              delay=0.10, start_size=0.6)
        bs.emitfx(position=center, emit_type='distortion', spread=12.0)
        for chunk, count in (('spark', 150), ('rock', 40), ('metal', 30)):
            bs.emitfx(position=center, velocity=(0, 12, 0), count=count,
                      scale=1.2, spread=4.0, chunk_type=chunk)
        scorch = bs.newnode('scorch', attrs={'position': center, 'size': 5.0,
                                             'big': True})
        bs.animate(scorch, 'presence', {6.0: 1.0, 20.0: 0.0})
        bs.timer(20.0, bs.CallStrict(_safe_del, scorch))
        bs.camerashake(5.0)
        _snd('bsm_nuke_boom', 1.0, center)
        _seq(center, (0, 'explosion03', 1.0),
             (0, 'big_impact', 1.0), (0, 'orchestra_hit_big1', 1.0),
             (0.06, 'explosion05', 1.0), (0.1, 'big_impact2', 1.0),
             (0.15, 'explosion02', 1.0), (0.2, 'orchestra_hit_big2', 0.9),
             (0.25, 'cymbal', 0.8), (0.3, 'gong', 1.0),
             (0.4, 'explosion04', 0.9), (0.6, 'debris_fall', 1.0),
             (0.9, 'wood_debris_fall', 0.9), (1.2, 'gong', 0.6))

        # Everyone on the map is swept away by the wave as it reaches them.
        for other in bs.getnodes():
            if not other or other.getnodetype() not in ('spaz', 'prop', 'bomb'):
                continue
            opos = other.position
            away, dist = _norm([a - b for a, b in zip(opos, center)])
            if dist < 0.01:
                away = (0.0, 1.0, 0.0)
            delay = min(1.0, dist / 30.0)
            bs.timer(delay, bs.CallStrict(_nuke_hit, other, center, away,
                                          source))
        # The bomber goes with it.
        node.invincible = False
        spaz._bst_qte = None
        spaz._cursed = False  # pylint: disable=protected-access
        spaz.shatter(extreme=True)
        spaz.handlemessage(bs.DieMessage())
    except Exception:
        logging.exception('BSM: nuke detonate error')
        if node:
            node.invincible = False
        spaz._bst_qte = None
        _nuke_end_fx(gnode, saved)


def _nuke_fire(pos: Sequence[float]) -> None:
    fcol = random.choice(((1.0, 0.58, 0.16), (0.96, 0.40, 0.10), (0.92, 0.28, 0.08)))
    expl = bs.newnode('explosion', attrs={
        'position': pos, 'radius': 2.6, 'color': fcol, 'big': True})
    bs.timer(1.5, bs.CallStrict(_safe_del, expl))
    _snd(random.choice(('explosion01', 'explosion02', 'explosion03',
                        'explosion04', 'explosion05')), 0.7, pos)


def _nuke_hit(other: bs.Node, center: Sequence[float],
              away: Sequence[float], source: Any) -> None:
    if not other:
        return
    opos = other.position
    victim = other.getdelegate(Spaz) if other.getnodetype() == 'spaz' else None
    shielded = (
        getattr(other, 'invincible', False)
        or (victim is not None and (
            getattr(victim, '_ab_active', False)
            or getattr(victim, 'shield', None) is not None
        ))
    )
    if not shielded:
        other.handlemessage(
            'impulse', opos[0], opos[1], opos[2], 0.0, 0.0, 0.0,
            3000.0, 200.0, 0.0, 0, away[0], away[1] + 0.6, away[2],
        )
    if other.getnodetype() == 'spaz':
        other.handlemessage(
            bs.HitMessage(
                pos=opos,
                source_player=bs.existing(source),
                force_direction=away,
                flat_damage=10000.0,
                hit_type='explosion',
                hit_subtype='normal',
            )
        )


# --------------------------- Ice bomb + charge ----------------------------


def _absorb_ice_bomb(spaz: Spaz, bomb: Bomb) -> None:
    """Charged punch on our ice bomb: it shatters into ice fists."""
    charge = _bomb_charge(bomb) or Spaz.bsm_take_charge(spaz)
    bpos = bomb.node.position
    bomb.handlemessage(bs.DieMessage())  # Consumed, never goes off.

    bs.emitfx(position=bpos, velocity=(0, 4, 0), count=32, scale=0.82,
              spread=0.5, chunk_type='ice')
    try:
        bs.emitfx(position=bpos, velocity=(0, 1.8, 0), count=3,
                  emit_type='tendrils', tendril_type='ice')
    except Exception:
        pass
    bs.emitfx(position=bpos, emit_type='distortion', spread=1.0 * FX_STRENGTH)
    _flash(bpos, _ICE, 0.75, 1.15, 0.95, 0.28)
    _dark_ring(spaz.node.position, (0.14, 0.36, 0.88), 3.2, 0.32, peak_opacity=0.62)
    _ring(spaz.node.position, (0.68, 0.88, 1.0), 2.9, 0.28, peak_opacity=0.42)
    _shake(1.0)
    _snd('bsm_ice_absorb', 1.0, bpos)
    _snd('freeze', 1.0, bpos)
    _snd('hiss', 0.8, bpos)
    _snd('orchestra_hit3', 0.8, bpos)

    duration = min(ICE_FISTS_MAX_TIME,
                   ICE_FISTS_TIME + charge * ICE_FISTS_PER_CHARGE)
    _give_ice_fists(spaz, duration)
    if charge >= MAX_CHARGE_TRIGGER and spaz._bst_ice_orbs < ICE_ORB_MAX:
        spaz._bst_ice_orbs += 1
        _update_counter(spaz)
        _popup_text('ЛЕДЯНОЙ ЗАРЯД x1', spaz.node.position, _ICE)


def _update_ice_crystals(orb: Bomb, bpos: Sequence[float], tnow: float) -> None:
    """Revolve 3 small orbiting ice crystal markers around a flying ice orb."""
    crystals = getattr(orb, '_bst_ice_crystals', ())
    if not crystals:
        return
    base = tnow * 6.5
    for i, cr in enumerate(crystals):
        if cr:
            ang = base + i * (2.0 * math.pi / 3.0)
            cr.position = (
                bpos[0] + math.cos(ang) * 0.62,
                bpos[1] + 0.22 * math.sin(ang * 1.5),
                bpos[2] + math.sin(ang) * 0.62,
            )


def _fire_ice_orb(spaz: Spaz) -> None:
    """Fire the full-charge ice reward through every enemy in sequence."""
    node = spaz.node
    spaz._bst_ice_orbs -= 1
    _update_counter(spaz)
    facing = _aim_dir(spaz)
    center = node.position_center
    start = tuple(center[k] + facing[k] * 0.9 for k in range(3))
    route = _enemy_route(spaz, start)
    target = route.pop(0) if route else None
    orb = Bomb(
        position=start,
        velocity=tuple(c * ICE_ORB_SPEED for c in facing),
        bomb_type='impact',
        blast_radius=0.1,
        bomb_scale=0.6,
        source_player=spaz.source_player,
        owner=node,
    ).autoretain()
    orb._bst_ice_orb = True  # type: ignore[attr-defined]
    _attach_fly_pass_mat(orb)
    orb._bst_levitate = target is not None  # type: ignore[attr-defined]
    orb._bst_unparriable = False  # type: ignore[attr-defined]
    orb.hit_subtype = 'normal'
    orb._bst_ice_owner = node  # type: ignore[attr-defined]
    orb._bst_ice_route = route  # type: ignore[attr-defined]
    # 3 crisp solid cyan/cobalt crystal markers orbiting the ice orb.
    if orb.node:
        orb._bst_ice_crystals = [  # type: ignore[attr-defined]
            bs.newnode(
                'locator',
                owner=orb.node,
                attrs={
                    'shape': 'circle',
                    'position': start,
                    'color': (0.28, 0.74, 1.0) if ci % 2 == 0 else (0.14, 0.42, 0.92),
                    'opacity': 0.80,
                    'size': [0.24],
                    'draw_beauty': True,
                    'additive': False,
                },
            )
            for ci in range(3)
        ]
        orb_lt = bs.newnode('light', owner=orb.node, attrs={
            'color': _ICE, 'radius': 0.42, 'intensity': 0.38,
            'height_attenuated': False, 'lights_volumes': True,
            'volume_intensity_scale': 0.38})
        orb.node.connectattr('position', orb_lt, 'position')
    else:
        orb._bst_ice_crystals = []  # type: ignore[attr-defined]
    orb.arm()
    _start_homing(orb, node, target, facing)
    state = getattr(orb, '_bst_homing', None)
    if state is not None:
        state['speed'] = ICE_ORB_SPEED
        state['vel'] = tuple(c * ICE_ORB_SPEED for c in facing)
        orb.node.velocity = state['vel']
    _flash(start, _ICE, 0.65, 0.9, 1.05, 0.2)
    _ring(start, _ICE, 2.0, 0.25)
    _seq(start, (0, 'bsm_ice_orb_fire', 0.9), (0, 'laser', 0.7),
         (0.02, 'swip2', 0.8))


def _next_ice_target(state: dict) -> bs.Node | None:
    """Take the next still-living target from an ice orb's route."""
    route = state.setdefault('ice_route', [])
    while route:
        target = route.pop(0)
        victim = target.getdelegate(Spaz) if target else None
        if victim is not None and victim.is_alive():
            return target
    return None


def _ice_orb_advance(orb: Bomb, target: bs.Node | None,
                     freeze: bool) -> None:
    """Freeze or skip the current target, then continue through the route."""
    state = getattr(orb, '_bst_homing', None)
    if state is None or not orb.node:
        return
    if target is not None and target and freeze:
        victim = target.getdelegate(Spaz)
        if (victim is None or not victim.is_alive()
                or getattr(victim, '_ab_active', False)
                or getattr(target, 'invincible', False)
                or getattr(victim, 'shield', None) is not None):
            _ring(target.position_center, _ICE, 2.0, 0.18)
            _snd('shield_hit', 0.65, target.position_center)
        else:
            direction, _ = _norm(state.get('vel', (0.0, 1.0, 0.0)))
            _route_blast(orb, target.position_center, direction, ice=True)
    elif target is not None and target:
        _ring(target.position_center, _ICE, 2.2, 0.2)
        _snd('shield_hit', 0.7, target.position_center)

    next_target = state.pop('ice_resume', None)
    victim = next_target.getdelegate(Spaz) if next_target else None
    if victim is None or not victim.is_alive():
        next_target = _next_ice_target(state)
    if next_target is None:
        orb._bst_flight = None  # type: ignore[attr-defined]
        orb.handlemessage(bs.DieMessage())
        return
    state.update({
        'target': next_target,
        'time': 0.0,
        'last': orb.node.position,
        'slow': 0,
        'avoid_until': 0.0,
        'attempt': 0,
        'pingpong': False,
        'ignore_node': target,
        'ignore_until': bs.time() + 0.25 if target is not None else 0.0,
    })
    _start_route_turn(orb, state, next_target)
    _snd('activate_beep', 0.65, next_target.position_center)


def _give_ice_fists(spaz: Spaz, duration: float) -> None:
    node = spaz.node
    now = bs.time()
    spaz._bst_ice_until = max(spaz._bst_ice_until, now + duration)
    if not spaz._bst_ice_nodes:
        light = bs.newnode(
            'light',
            owner=node,
            attrs={
                'color': _ICE,
                'radius': 0.25,
                'height_attenuated': False,
                'lights_volumes': True,
                'volume_intensity_scale': 0.32,
            },
        )
        node.connectattr('position_center', light, 'position')
        bs.animate(light, 'intensity', {0: 0.22, 0.5: 0.38, 1.0: 0.22},
                   loop=True)
        spaz._bst_ice_nodes = [light]
        # Clean frosty rim highlight.
        spaz._bst_old_highlight = node.highlight
        node.highlight = (0.55, 0.88, 1.25)
    spaz._bst_ice_fx_timer = bs.Timer(
        0.15, _wcall(_ice_fists_tick, spaz), repeat=True
    )
    spaz._bst_ice_timer = bs.Timer(
        spaz._bst_ice_until - now, _wcall(_end_ice_fists, spaz)
    )
    _popup_text('ЛЕДЯНЫЕ КУЛАКИ!', node.position, _ICE)


def _ice_fists_tick(spaz: Spaz) -> None:
    node = spaz.node
    if node:
        bs.emitfx(position=node.position_center, velocity=(0, 1, 0), count=1,
                  scale=0.4, spread=0.1, chunk_type='ice')


def _end_ice_fists(spaz: Spaz) -> None:
    spaz._bst_ice_until = 0.0
    spaz._bst_ice_fx_timer = None
    spaz._bst_ice_timer = None
    for gnode in spaz._bst_ice_nodes:
        _safe_del(gnode)
    spaz._bst_ice_nodes = []
    node = spaz.node
    if node:
        if (spaz._bst_old_highlight is not None
                and all(abs(a - b) < 1e-3
                        for a, b in zip(node.highlight, (0.55, 0.88, 1.25)))):
            node.highlight = spaz._bst_old_highlight
        _snd('hiss', 0.6, node.position)
    spaz._bst_old_highlight = None


def _ice_fists_active(spaz: Spaz) -> bool:
    return getattr(spaz, '_bst_ice_until', 0.0) > bs.time()


def _ice_punch(victim_node: bs.Node) -> None:
    victim = victim_node.getdelegate(Spaz) if victim_node else None
    if (victim is None or not victim.is_alive()
            or getattr(victim, '_ab_active', False)
            or getattr(victim_node, 'invincible', False)
            or getattr(victim, 'shield', None) is not None
            or getattr(victim, 'frozen', False)):
        return
    pos = victim_node.position_center
    victim_node.handlemessage(bs.FreezeMessage(time=ICE_FISTS_FREEZE))
    bs.emitfx(position=pos, velocity=(0, 3.6, 0), count=20, scale=0.72,
              spread=0.45, chunk_type='ice')
    try:
        bs.emitfx(position=pos, velocity=(0, 1.5, 0), count=2,
                  emit_type='tendrils', tendril_type='ice')
    except Exception:
        pass
    _flash(pos, _ICE, 0.55, 0.85, 0.95, 0.22)
    _dark_ring(victim_node.position, (0.14, 0.36, 0.88), 2.7, 0.26, peak_opacity=0.60)
    _seq(pos, (0, 'bsm_ice_punch', 1.0), (0, 'impact_hard2', 0.7),
         (0.03, 'ding_small_high', 0.4), (0.03, 'shatter', 0.3))


# --------------------------- Thrown ice bomb ------------------------------


def _play_at_node(obj: Any, sound: str, volume: float) -> None:
    node = getattr(obj, 'node', None)
    if node:
        _snd(sound, volume, node.position)


def _ice_burst(thrower: bs.Node | None, bomb: Bomb, blast: Blast) -> None:
    """Charged ice bomb: toss out a few glowing mini ice bombs around it."""
    if not blast.node:
        return
    pos = blast.node.position
    source = bomb.get_source_player(bs.Player)
    owner = thrower if thrower else None
    _seq(pos, (0, 'cork_pop', 1.0), (0.06, 'cork_pop', 0.8),
         (0.12, 'cork_pop', 0.7), (0, 'orchestra_hit2', 0.7))
    base = random.uniform(0, 2 * math.pi)
    for i in range(ICE_MINI_BOMBS):
        ang = base + 2 * math.pi * i / ICE_MINI_BOMBS
        mini = Bomb(
            position=(pos[0], pos[1] + 0.5, pos[2]),
            velocity=(math.cos(ang) * 4.5, 4.0, math.sin(ang) * 4.5),
            bomb_type='ice',
            bomb_scale=0.75,
            source_player=source,
            owner=owner,
        ).autoretain()
        if not mini.node:
            continue
        glow = bs.newnode(
            'light',
            owner=mini.node,
            attrs={
                'color': _ICE,
                'radius': 0.12,
                'intensity': 0.38,
                'height_attenuated': False,
                'volume_intensity_scale': 0.3,
            },
        )
        mini.node.connectattr('position', glow, 'position')
        boom_at = ICE_MINI_DELAY + ICE_MINI_STAGGER * i
        bs.timer(boom_at,
                 bs.WeakCallStrict(mini.handlemessage, ExplodeMessage()))
        bs.timer(max(0.0, boom_at - 0.25),
                 bs.WeakCallStrict(_play_at_node, mini, 'tick', 0.6))


# ------------------------------ Ball game ---------------------------------

# Bot levels: name, how far off their swing at the ball can be (seconds,
# doubles at top speed), how briskly they move about, how often they swing
# at someone close by.
_BOT_LEVELS = (
    ('Лёгкие', 0.25, 0.45, 0.06),
    ('Средние', 0.14, 0.6, 0.1),
    ('Сложные', 0.06, 0.75, 0.15),
    ('Безумные', 0.02, 0.9, 0.2),
)
_BOT_NAMES = ('Вася', 'Маша', 'Кузя', 'Глаша', 'Боря', 'Дуся', 'Тоша',
              'Фрося', 'Гоша', 'Нюша', 'Сеня', 'Зина')
_BOT_LOOKS = (
    ('Spaz', (0.9, 0.3, 0.2), (1.0, 0.8, 0.3)),
    ('Zoe', (0.3, 0.6, 1.0), (1.0, 1.0, 1.0)),
    ('Kronk', (0.3, 0.8, 0.3), (0.9, 0.9, 0.2)),
    ('Mel', (1.0, 0.5, 0.8), (0.4, 0.2, 0.6)),
    ('Jack Morgan', (0.8, 0.6, 0.2), (0.2, 0.2, 0.2)),
    ('Frosty', (0.6, 0.9, 1.0), (0.3, 0.5, 1.0)),
    ('Bones', (0.9, 0.9, 0.9), (0.5, 0.2, 0.9)),
    ('Agent Johnson', (0.3, 0.3, 0.35), (1.0, 0.3, 0.3)),
    ('Pixel', (1.0, 0.8, 0.2), (0.2, 0.9, 0.9)),
    ('Bernard', (0.6, 0.4, 0.2), (0.9, 0.6, 0.3)),
)


class _BallArena(FootballStadium):
    """The stadium by night: the biggest flat field in the game, lit up
    for a ball match."""

    name = 'BSM Арена'

    @classmethod
    def get_play_types(cls) -> list[str]:
        return ['bsm_ball', 'melee', 'keep_away', 'team_flag']

    def __init__(self) -> None:
        super().__init__()
        gnode = bs.getactivity().globalsnode
        gnode.tint = (0.75, 0.8, 1.0)
        gnode.ambient_color = (0.8, 0.85, 1.1)
        gnode.vignette_outer = (0.4, 0.42, 0.55)
        gnode.vignette_inner = (0.95, 0.95, 1.0)
        # Floodlights round the field.
        for xpos in (-9.0, 0.0, 9.0):
            for zpos in (-4.0, 4.8):
                bs.newnode('light', attrs={
                    'position': (xpos, 6.0, zpos), 'radius': 0.9,
                    'intensity': 0.35, 'color': (0.8, 0.85, 1.0),
                    'height_attenuated': False,
                    'volume_intensity_scale': 0.1})


def _ball_slots(count: int) -> list[tuple[float, float, float]]:
    """Places evenly round an oval in the middle of the field."""
    return [(math.cos(2.0 * math.pi * i / count + math.pi) * 7.0, 0.5,
             0.4 + math.sin(2.0 * math.pi * i / count + math.pi) * 3.2)
            for i in range(max(1, count))]


def _hearts(lives: int) -> str:
    return '♥' * max(0, lives)


class _BallBot(Spaz):
    """A ball-game bot: strolls about its spot and, when the ball comes at
    it, tries to punch it on - how well depends on its level and the speed
    of the ball."""

    def __init__(self, level: int, name: str, look: tuple,
                 home: Sequence[float], lives: int) -> None:
        super().__init__(color=look[1], highlight=look[2], character=look[0],
                         start_invincible=False, can_accept_powerups=False)
        self.bsm_team = object()  # Everyone's opponent.
        self.lives = lives
        self.bsm_spec = (level, name, look, tuple(home))  # To come back as.
        self.bsm_out = False  # Knocked out of the match by the game itself.
        self._level = _BOT_LEVELS[level]
        self._home = tuple(home)
        self._goal = tuple(home)
        self._goal_time = 0.0
        self._leg: tuple | None = None
        self._swing_at = BALL_SWING_LEAD
        self._swung = False
        self.node.name = name
        self.node.name_color = _bright(look[1], 1.0)
        self.handlemessage(bs.StandMessage(self._home,
                                           random.uniform(0.0, 360.0)))
        self._think_timer = bs.Timer(0.1, _wcall(_BallBot._think, self),
                                     repeat=True)

    def handlemessage(self, msg: Any) -> Any:
        if isinstance(msg, bs.DieMessage) and self.is_alive():
            result = super().handlemessage(msg)
            game = BallGame.current()
            if game is not None and not self.bsm_out:
                game.bsm_bot_down(self)  # Beaten up: costs a life.
            return result
        return super().handlemessage(msg)

    def _move(self, vec: Sequence[float], speed: float) -> None:
        self.on_move_left_right(vec[0] * speed)
        self.on_move_up_down(-vec[2] * speed)

    def _think(self) -> None:
        node = self.node
        if not node or not self.is_alive() or self.frozen:
            return
        pos = node.position
        ball = BallGame.ball_after(self)
        if ball is not None:
            # It's coming at us: face it, ready to swing.
            # Keep turned to it (a little step its way) to meet it with
            # the fist.
            to, dist = _norm((ball[0] - pos[0], 0.0, ball[2] - pos[2]))
            self._move(to, 0.25 if dist > 3.0 else 0.12)
            return
        # Someone right up close: turn on them and have a swing.
        foes = [n for n in _live_fighters() if n != node
                and math.dist(n.position, pos) < 1.4]
        if foes:
            foe = min(foes, key=lambda n: math.dist(n.position, pos))
            to, _ = _norm((foe.position[0] - pos[0], 0.0,
                           foe.position[2] - pos[2]))
            self._move(to, 0.3)
            if random.random() < self._level[3]:
                self._swing()
            return
        now = bs.time()
        if now > self._goal_time or math.dist(pos, self._goal) < 0.4:
            # Somewhere new near our spot (now and then just stand still).
            ang = random.uniform(0.0, 2.0 * math.pi)
            rad = random.uniform(0.0, 1.6)
            self._goal = (self._home[0] + math.cos(ang) * rad, self._home[1],
                          self._home[2] + math.sin(ang) * rad)
            self._goal_time = now + random.uniform(1.0, 2.5)
        to, dist = _norm((self._goal[0] - pos[0], 0.0,
                          self._goal[2] - pos[2]))
        self._move(to, self._level[2] if dist > 0.4 else 0.0)

    def _swing(self) -> None:
        if self.node and self.is_alive():
            self.on_punch_press()
            bs.timer(0.1, _wcall(Spaz.on_punch_release, self))

    def bsm_ball_incoming(self, bomb: Bomb, dist: float,
                          speed: float) -> None:
        """The ball is on its way to us: swing so the fist meets it. Only a
        real hit knocks it on (the engine's punch); the level sets how well
        the swing is timed, the faster the ball the harder."""
        if (not self.node or not self.is_alive() or self.frozen
                or self.node.knockout > 0.0):
            return
        state = bomb._bst_homing  # type: ignore[attr-defined]
        deflects = state.get('deflects', 0)
        prev_bomb = self._leg[0]() if self._leg is not None else None
        if prev_bomb is not bomb or self._leg[1] != deflects:
            # A new approach: how far off this swing will be.
            frac = max(0.0, min(1.0, (speed - IMPACT_SPEED)
                                / (DEFLECT_MAX_SPEED - IMPACT_SPEED)))
            spread = self._level[1] * (1.0 + frac)
            self._leg = (weakref.ref(bomb), deflects)
            self._swing_at = BALL_SWING_LEAD + random.uniform(-spread, spread)
            self._swung = False
        if not self._swung and dist / max(speed, 1.0) <= self._swing_at:
            self._swung = True
            self._swing()


class _BallPlayer(bs.Player['_BallTeam']):
    """A player in the ball game."""

    def __init__(self) -> None:
        self.lives = 0
        self.slot: tuple | None = None


class _BallTeam(bs.Team[_BallPlayer]):
    """A team in the ball game."""

    def __init__(self) -> None:
        self.score = 0


class BallGame(bs.TeamGameActivity[_BallPlayer, _BallTeam]):
    """Dodgeball the BSM way: the ball flies round from one to the next,
    faster and faster; punch it on or lose a life."""

    name = 'Мячик'
    description = ('Отбивай мяч кулаком — он летит дальше по кругу и '
                   'разгоняется. Пропустил — минус жизнь.')
    allow_mid_activity_joins = False

    _current: weakref.ref | None = None

    @classmethod
    def get_available_settings(
        cls, sessiontype: type[bs.Session]
    ) -> list[bs.Setting]:
        return [
            bs.IntSetting('Боты', default=3, min_value=0, max_value=10),
            bs.IntChoiceSetting(
                'Сложность ботов',
                choices=[(level[0], i) for i, level in
                         enumerate(_BOT_LEVELS)],
                default=1),
            bs.IntSetting('Жизни', default=BALL_LIVES, min_value=1,
                          max_value=10),
            bs.BoolSetting('Epic Mode', default=False),
        ]

    @classmethod
    def supports_session_type(cls, sessiontype: type[bs.Session]) -> bool:
        return issubclass(sessiontype, (bs.DualTeamSession,
                                        bs.FreeForAllSession))

    @classmethod
    def get_supported_maps(cls, sessiontype: type[bs.Session]) -> list[str]:
        return [_BallArena.name, 'Football Stadium']

    @classmethod
    def current(cls) -> BallGame | None:
        game = cls._current() if cls._current is not None else None
        return None if game is None or game.expired else game

    @classmethod
    def ball_after(cls, bot: _BallBot) -> tuple | None:
        """Where the ball is, if it's flying at this bot."""
        game = cls._current() if cls._current is not None else None
        ball = game._ball if game is not None else None
        state = getattr(ball, '_bst_homing', None)
        if state is None or not ball.node or state.get('target') != bot.node:
            return None
        return ball.node.position

    def __init__(self, settings: dict):
        super().__init__(settings)
        self._bot_count = int(settings.get('Боты', 3))
        self._level = int(settings.get('Сложность ботов', 1))
        self._lives = int(settings.get('Жизни', BALL_LIVES))
        self._epic = bool(settings.get('Epic Mode', False))
        self.slow_motion = self._epic
        self.default_music = (bs.MusicType.EPIC if self._epic
                              else bs.MusicType.SPORTS)
        self._bots: list[_BallBot] = []
        self._ball: Bomb | None = None
        self._serve_timer: bs.Timer | None = None
        self._tick_timer: bs.Timer | None = None
        self._out = 0  # How many have been knocked out so far.
        self._ended = False
        self._slots: list = []
        self._scoreboard = Scoreboard()

    def get_instance_description(self) -> str | Sequence:
        return self.description

    def get_instance_description_short(self) -> str | Sequence:
        return 'отбивай мяч дальше по кругу'

    def on_player_join(self, player: _BallPlayer) -> None:
        if self.has_begun():
            player.lives = 0  # Sits this match out.
            bs.broadcastmessage(f'{player.getname()}: дождись следующего '
                                f'матча', color=(1.0, 1.0, 0.4))
            return
        player.lives = self._lives
        self.spawn_player(player)

    def on_player_leave(self, player: _BallPlayer) -> None:
        super().on_player_leave(player)
        bs.timer(0.1, bs.WeakCallStrict(self._check_end))

    def _slot(self) -> tuple:
        if not self._slots:
            total = len(self.session.sessionplayers) + self._bot_count
            self._slots = _ball_slots(total)
            random.shuffle(self._slots)
        return self._slots.pop()

    def spawn_player(self, player: _BallPlayer) -> bs.Actor:
        if player.slot is None:
            player.slot = self._slot()
        spaz = self.spawn_player_spaz(player, player.slot)
        # No bombs: fists, and 'pick up' to catch the ball and ride it.
        spaz.connect_controls_to_player(enable_bomb=False)
        spaz.set_score_text(_hearts(player.lives), color=(1.0, 0.3, 0.3))
        return spaz

    def on_begin(self) -> None:
        super().on_begin()
        self._bst_no_shield = True
        BallGame._current = weakref.ref(self)
        names = random.sample(_BOT_NAMES, min(len(_BOT_NAMES),
                                              self._bot_count))
        for i in range(self._bot_count):
            look = _BOT_LOOKS[i % len(_BOT_LOOKS)]
            name = names[i] if i < len(names) else f'Бот {i + 1}'
            bot = _BallBot(self._level, name, look, self._slot(), self._lives)
            bot.set_score_text(_hearts(bot.lives), color=(1.0, 0.3, 0.3))
            self._bots.append(bot)
        self._update_scoreboard()
        self._serve_timer = bs.Timer(2.0, bs.WeakCallStrict(self._serve))
        self._tick_timer = bs.Timer(0.5, bs.WeakCallStrict(self._tick),
                                    repeat=True)

    def _fighters(self) -> list[Spaz]:
        out: list[Spaz] = [bot for bot in self._bots
                           if bot.node and bot.is_alive()]
        for player in self.players:
            actor = player.actor
            if (player.lives > 0 and isinstance(actor, Spaz) and actor.node
                    and actor.is_alive()):
                out.append(actor)
        return out

    def _serve(self) -> None:
        self._serve_timer = None
        if self._ended:
            return
        fighters = self._fighters()
        if len(fighters) < 2:
            self._check_end()
            return
        target = random.choice(fighters)
        start = (0.0, 1.2, 0.4)  # Low, from the middle of the field.
        ball = Bomb(position=start, velocity=(0.0, 0.0, 0.0),
                    bomb_type='impact', bomb_scale=1.2).autoretain()
        ball._bst_levitate = True  # type: ignore[attr-defined]
        ball._bst_unparriable = False  # type: ignore[attr-defined]
        ball.hit_subtype = 'normal'
        ball._bst_ball_game = weakref.ref(self)  # type: ignore[attr-defined]
        ball.arm()
        light = bs.newnode('light', owner=ball.node, attrs={
            'color': (1.0, 0.9, 0.6), 'radius': 0.15, 'intensity': 0.42,
            'height_attenuated': False, 'volume_intensity_scale': 0.2})
        ball.node.connectattr('position', light, 'position')
        self._ball = ball
        aim, _ = _norm((target.node.position[0] - start[0], 0.0,
                        target.node.position[2] - start[2]))
        # Served a little to one side: it curves in.
        heading = _arc_heading(start, target.node, _turn_flat(
            aim, math.radians(random.uniform(-30.0, 30.0))), IMPACT_SPEED)
        _start_homing(ball, None, target.node, heading)
        bs.emitfx(position=start, velocity=(0.0, 2.0, 0.0), count=30,
                  scale=0.8, spread=0.6, chunk_type='spark')
        _seq(start, (0, 'bsm_ball_serve', 0.8), (0.05, 'activate_beep', 0.7))

    def bsm_ball_hit(self, ball: Bomb) -> None:
        """The ball went off: whoever didn't return it loses a life."""
        state = getattr(ball, '_bst_homing', None) or {}
        ball._exploded = True  # pylint: disable=protected-access
        ball._bst_flight = None  # type: ignore[attr-defined]
        if ball is self._ball:
            self._ball = None
        pos = ball.node.position if ball.node else (0.0, 1.0, 0.4)
        victim: Spaz | None = None
        target = state.get('target')
        spaz = target.getdelegate(Spaz) if target else None
        if (spaz is not None and spaz.is_alive()
                and math.dist(target.position_center, pos) < 2.0):
            victim = spaz
        else:
            # It went off on someone else who got in its way.
            near = [s for s in self._fighters() if s.node != ball.owner
                    and math.dist(s.node.position_center, pos) < 1.3]
            if near:
                victim = min(near, key=lambda s: math.dist(
                    s.node.position_center, pos))
        expl = bs.newnode('explosion', attrs={'position': pos,
                                               'radius': 0.9})
        bs.timer(1.0, bs.CallStrict(_safe_del, expl))
        bs.emitfx(position=pos, velocity=(0.0, 3.0, 0.0), count=40,
                  scale=1.0, spread=0.6, chunk_type='spark')
        _shake(1.5)
        _seq(pos, (0, 'explosion01', 0.8), (0, 'bsm_ball_ko', 0.9),
             (0.05, 'score_hit01', 0.7))
        if ball.node:
            ball.handlemessage(bs.DieMessage())
        if victim is not None:
            self._lose_life(victim, state.get('dir', (0.0, 0.0, 1.0)))
        if not self._ended:
            self._serve_timer = bs.Timer(BALL_SERVE_DELAY,
                                         bs.WeakCallStrict(self._serve))

    def _lose_life(self, spaz: Spaz, push: Sequence[float]) -> None:
        node = spaz.node
        pos = node.position_center
        # Soft overhead spotlight fading over 0.9 s at the KO position.
        spot_floor = bs.newnode(
            'locator',
            attrs={
                'shape': 'circle',
                'position': (pos[0], max(0.05, pos[1] - 0.55), pos[2]),
                'color': (1.0, 0.96, 0.82),
                'opacity': 0.34,
                'draw_beauty': False,
                'additive': True,
            },
        )
        bs.animate_array(spot_floor, 'size', 1, {0: [2.2], 0.9: [2.5]})
        bs.animate(spot_floor, 'opacity', {0: 0.34, 0.65: 0.18, 0.9: 0.0})
        bs.timer(0.95, bs.CallStrict(_safe_del, spot_floor))
        spot_light = bs.newnode(
            'light',
            attrs={
                'position': (pos[0], pos[1] + 3.2, pos[2]),
                'color': (1.0, 0.95, 0.82),
                'radius': 1.8,
                'height_attenuated': False,
                'volume_intensity_scale': 0.35,
            },
        )
        bs.animate(spot_light, 'intensity', {0: 0.52, 0.9: 0.0})
        bs.timer(0.95, bs.CallStrict(_safe_del, spot_light))
        node.handlemessage('impulse', pos[0], pos[1], pos[2], 0.0, 0.0, 0.0,
                           600.0, 60.0, 0.0, 0, push[0], push[1] + 0.4,
                           push[2])
        node.handlemessage('knockout', 300.0)
        player = spaz.getplayer(_BallPlayer) if isinstance(
            spaz, PlayerSpaz) else None
        lives = self._spend_life(spaz, player)
        spaz.set_score_text(_hearts(lives) or 'ВЫБЫЛ', color=(1.0, 0.3, 0.3),
                            flash=True)
        if lives <= 0:
            if isinstance(spaz, _BallBot):
                spaz.bsm_out = True
            bs.timer(0.8, _wcall(BallGame._knock_out, spaz))

    def _spend_life(self, spaz: Spaz | None,
                    player: _BallPlayer | None) -> int:
        """One life off (ball missed or beaten up); lives left."""
        if player is not None:
            player.lives -= 1
            lives = player.lives
        else:
            spaz.lives = getattr(spaz, 'lives', 1) - 1  # type: ignore
            lives = spaz.lives  # type: ignore[attr-defined]
        if spaz is not None and spaz.node:
            _popup_text('-1 ♥', spaz.node.position, (1.0, 0.3, 0.3))
        if lives <= 0:
            self._out += 1
            if player is not None:
                player.team.score = max(player.team.score, self._out)
            _snd('boo', 0.6)
        else:
            _snd('cheer', 0.4)
        self._update_scoreboard()
        bs.timer(1.0, bs.WeakCallStrict(self._check_end))
        return lives

    @staticmethod
    def _knock_out(spaz: Spaz) -> None:
        if spaz.node and spaz.is_alive():
            spaz.handlemessage(bs.DieMessage())

    def bsm_bot_down(self, bot: _BallBot) -> None:
        """A bot was beaten up: a life off, back on its spot if it's got
        any left."""
        if self._ended or bot.lives <= 0:
            return
        if self._spend_life(bot, None) > 0:
            bs.timer(2.0, _wcall(self._bot_back, bot))

    def _bot_back(self, bot: _BallBot) -> None:
        if self._ended or bot not in self._bots:
            return
        level, name, look, home = bot.bsm_spec
        fresh = _BallBot(level, name, look, home, bot.lives)
        fresh.set_score_text(_hearts(fresh.lives), color=(1.0, 0.3, 0.3))
        self._bots[self._bots.index(bot)] = fresh

    def handlemessage(self, msg: Any) -> Any:
        if isinstance(msg, bs.PlayerDiedMessage):
            super().handlemessage(msg)
            player = msg.getplayer(_BallPlayer)
            # Beaten up (the game's own knock-out leaves no lives): costs
            # a life, then back in if any are left.
            if (player.lives > 0 and not self._ended
                    and self._spend_life(player.actor if isinstance(
                        player.actor, Spaz) else None, player) > 0):
                self.respawn_player(player)
            bs.timer(0.1, bs.WeakCallStrict(self._check_end))
            return None
        return super().handlemessage(msg)

    def _tick(self) -> None:
        # A ball lost off the map (or anything else): serve a new one.
        if (not self._ended and self._serve_timer is None
                and (self._ball is None or not self._ball.node)):
            self._ball = None
            self._serve_timer = bs.Timer(BALL_SERVE_DELAY,
                                         bs.WeakCallStrict(self._serve))
        self._check_end()

    def _check_end(self) -> None:
        if self._ended or not self.has_begun():
            return
        humans = [p for p in self.players if p.lives > 0]
        bots = [b for b in self._bots if b.lives > 0]  # (Or coming back.)
        teams = {p.team for p in humans}
        sides = len(teams) + len(bots)
        # Over when one side is left - or when every human is out.
        if sides <= 1 or (self.players and not humans):
            self._ended = True
            bs.timer(1.0, bs.WeakCallStrict(self.end_game))

    def _update_scoreboard(self) -> None:
        for team in self.teams:
            self._scoreboard.set_team_value(
                team, sum(max(0, p.lives) for p in team.players),
                self._lives * max(1, len(team.players)))

    def end_game(self) -> None:
        self._serve_timer = None
        self._tick_timer = None
        if self._ball is not None and self._ball.node:
            self._ball.handlemessage(bs.DieMessage())
        results = bs.GameResults()
        for team in self.teams:
            alive = any(p.lives > 0 for p in team.players)
            results.set_team_score(team, team.score + (100 if alive else 0))
        self.end(results=results)

# ----------------------- Spaz/Bomb patches (merged) -----------------------

def _patched_init(self: Spaz, *args: Any, **kwargs: Any) -> None:
    _orig_init(self, *args, **kwargs)
    # Shield state.
    self._ab_shield_node: bs.Node | None = None
    self._ab_shield_timer: bs.Timer | None = None
    self._ab_active = False
    self._ab_ready_time = 0.0
    self._ab_last_grab_tap = -999.0
    self._ab_last_absorb_time = -1.0
    self._ab_shield_start = 0.0
    self._ab_shield_end = 0.0
    self._ab_absorbed = 0.0  # Absorbed during the current shield.
    self._ab_stored = 0.0  # Charge waiting for the next attack.
    self._ab_pierce_until = 0.0  # Until then, hits blow straight through
    #                            (see bsm_pierce_shield).
    self._ab_glow_nodes: list[bs.Node] = []
    self._ab_satellites: list[bs.Node] = []
    self._ab_sat_phase = 0.0
    self._ab_glow_tick_i = 0
    self._ab_glow_timer: bs.Timer | None = None
    self._ab_charge_timer: bs.Timer | None = None
    # Boosters state.
    self._bst_ice_until = 0.0
    self._bst_ice_nodes: list[bs.Node] = []
    self._bst_ice_timer: bs.Timer | None = None
    self._bst_ice_fx_timer: bs.Timer | None = None
    self._bst_old_highlight: Any = None
    self._bst_whips = 0
    self._bst_whip_charges: list[float] = []
    self._bst_whip_timers: list[bs.Timer] = []
    self._bst_shots = 0
    self._bst_shot_queue: list[bool] = []
    self._bst_stick_lr = 0.0
    self._bst_stick_ud = 0.0
    self._bst_ice_orbs = 0
    self._bst_qte: dict | None = None
    if SHOW_HINT and isinstance(self, PlayerSpaz):
        _show_hint_once()


def _patched_on_move(self: Spaz, x: float, y: float) -> None:
    self._bst_stick_lr = float(x)
    self._bst_stick_ud = float(y)
    _orig_on_move(self, x, y)


def _patched_on_move_up_down(self: Spaz, value: float) -> None:
    self._bst_stick_ud = float(value)
    _orig_on_move_up_down(self, value)


def _patched_on_move_left_right(self: Spaz, value: float) -> None:
    self._bst_stick_lr = float(value)
    _orig_on_move_left_right(self, value)

def _patched_handlemessage(self: Spaz, msg: Any) -> Any:
    if not hasattr(self, '_bst_ice_until'):
        return _absorb_handlemessage(self, msg)

    if isinstance(msg, PunchHitMessage) and self.node:
        try:
            hit = bs.getcollision().opposingnode
        except bs.NotFoundError:
            hit = None
        fresh = hit is not None and hit not in self._punched_nodes

        bomb = hit.getdelegate(Bomb) if fresh else None

        # Ping-pong: the homing bomb's target knocks it back at the sender.
        # (In the ball game anyone but its rider can: a real fist on it.)
        homing = getattr(bomb, '_bst_homing', None)
        if (
            homing is not None
            and getattr(bomb, '_bst_flight', None) is not None
        ):
            if homing.get('sender') == self.node:
                return None
            if (
                (homing['target'] is not None
                 and homing['target'] == self.node)
                or (homing.get('low') and homing.get('rider') != self.node)
            ):
                speed = float(homing.get('speed', IMPACT_SPEED))
                cooldown = min(0.28, max(0.08, 4.0 / max(speed, 1.0)))
                last_def = getattr(bomb, '_bst_last_deflect', None)
                if (last_def is not None and last_def[0] == self.node
                        and bs.time() - last_def[1] < cooldown):
                    return None
                self._punched_nodes.add(hit)
                _deflect_homing(self, bomb)
                return None

        # Deflecting an incoming mini shell back at its shooter.
        if (
            bomb is not None
            and getattr(bomb, '_bst_shell', False)
            and getattr(bomb, '_bst_flight', None) is not None
            and bomb.owner != self.node
        ):
            _deflect_shell(self, bomb)
            return None

        # Bat back a super-thrown enemy, box, or bomb with a punch.
        if fresh and _st_try_punch_parry(self, hit):
            return None

        # Kicking our own charged mine (before it arms): the big minefield.
        if (
            bomb is not None
            and bomb.bomb_type == 'land_mine'
            and getattr(bomb, '_bst_mine_spread', False)
            and _is_own_bomb(self, bomb)
        ):
            self._punched_nodes.add(hit)
            _kick_mine(self, bomb)
            return None

        # Charged punch on our own flying normal bomb: mini shells.
        if (
            bomb is not None
            and bomb.node
            and bomb.bomb_type == 'normal'
            and not getattr(bomb, '_bst_shell', False)
            and not getattr(bomb, '_bst_shrapnel', False)
            and _is_own_bomb(self, bomb)
            and (_charged(self) or _bomb_charge(bomb) > 0)
            and _norm(bomb.node.velocity)[1] > 1.5
            and self._bst_shots < SHOT_MAX
        ):
            self._punched_nodes.add(hit)
            _bomb_to_shots(self, bomb)
            return None

        # Charged punch on our own impact/ice/sticky bomb.
        if (
            bomb is not None
            and bomb.bomb_type in ('impact', 'ice', 'sticky')
            and not getattr(bomb, '_bst_shell', False)
            and not getattr(bomb, '_bst_ice_orb', False)
            and not getattr(bomb, '_bst_shrapnel', False)
            and _is_own_bomb(self, bomb)
            and (_charged(self) or _bomb_charge(bomb) > 0)
            and (bomb.bomb_type != 'sticky' or self._bst_whips < WHIP_MAX)
        ):
            self._punched_nodes.add(hit)
            if bomb.bomb_type == 'impact':
                _launch_impact_bomb(self, bomb)
            elif bomb.bomb_type == 'ice':
                _absorb_ice_bomb(self, bomb)
            else:
                _wrap_into_whip(self, bomb)
            return None

        # Ice fists: whoever we punch freezes.
        if fresh and _ice_fists_active(self):
            result = _absorb_handlemessage(self, msg)
            victim = hit.getdelegate(Spaz) if hit else None
            if (
                hit in self._punched_nodes
                and victim is not None
                and victim is not self
            ):
                _ice_punch(hit)
            return result

    if isinstance(msg, bs.PickedUpMessage) and self.node:
        _st_try_catch(self.node, getattr(msg, 'node', None))
    if isinstance(msg, bs.DieMessage) and self._bst_ice_nodes:
        _end_ice_fists(self)
    if isinstance(msg, bs.DieMessage):
        self._bst_whips = 0
        self._bst_whip_charges.clear()
        self._bst_whip_timers.clear()
        self._bst_shots = 0
        self._bst_shot_queue.clear()
        self._bst_ice_orbs = 0
        qte = self._bst_qte
        if qte is not None and not qte['done']:
            # Died mid-QTE (fell off, etc.): just clear the prompts.
            qte['done'] = True
            qte['timer'] = None
            for old in qte['nodes'] + qte['fixed']:
                _safe_del(old)
            self._bst_qte = None

    return _absorb_handlemessage(self, msg)

def _patched_drop_bomb(self: Spaz) -> Bomb | None:
    if getattr(self, '_bst_whips', 0) > 0 and self.node and not self.frozen:
        _fire_whip(self)  # No cooldown: as many at once as you've got.
        # Not a bomb: other plugins/games shouldn't treat it as one.
        return None
    if getattr(self, '_bst_ice_orbs', 0) > 0 and self.node and not self.frozen:
        _fire_ice_orb(self)
        return None
    if getattr(self, '_bst_shots', 0) > 0 and self.node and not self.frozen:
        _fire_shot(self)
        return None
    # Captured before the call: the shield charge is spent inside it.
    charge = float(getattr(self, '_ab_stored', 0.0)) if _charged(self) else 0.0
    bomb = _orig_drop_bomb(self)
    # The shield charge rides into the bomb (the shield's half).
    if bomb is not None and getattr(self, '_ab_stored', 0) > 0:
        _power_up_bomb(self, bomb)
    if bomb is not None and charge > 0:
        if bomb.bomb_type == 'sticky':
            # Lashes out at enemies once thrown (see _start_tentacle).
            bomb._bst_tentacle_owner = weakref.ref(self)  # type: ignore[attr-defined]
            bomb._bst_sticky_charge = charge  # type: ignore[attr-defined]
        elif bomb.bomb_type == 'land_mine':
            bomb._bst_mine_spread = True  # type: ignore[attr-defined]
            if charge >= MAX_CHARGE_TRIGGER:
                bomb._bst_supermine = True  # type: ignore[attr-defined]
        elif bomb.bomb_type == 'ice':
            thrower = self.node
            bomb.add_explode_callback(
                lambda bmb, blast: _ice_burst(thrower, bmb, blast)
            )
        elif bomb.bomb_type == 'impact':
            _start_thrown_impact_skip(self, bomb, charge)
        elif bomb.bomb_type == 'normal':
            _attach_normal_charged(self, bomb, charge)
    return bomb

def _patched_set_land_mine_count(self: Spaz, count: int) -> None:
    _orig_set_land_mine_count(self, count)
    if (getattr(self, '_bst_whips', 0) > 0
            or getattr(self, '_bst_ice_orbs', 0) > 0
            or getattr(self, '_bst_shots', 0) > 0):
        _update_counter(self)



def _patched_bomb_handlemessage(self: Bomb, msg: Any) -> Any:
    if isinstance(msg, bs.PickedUpMessage) and self.node:
        _st_try_catch(self.node, getattr(msg, 'node', None))
    if isinstance(msg, (bs.DieMessage, ExplodeMessage)):
        h = getattr(self, '_bst_homing', None)
        if h is not None and h.get('panda') is not None:
            _end_panda(h)
    homing = getattr(self, '_bst_homing', None)
    if (isinstance(msg, bs.HitMessage)
            and (getattr(self, '_bst_ice_orb', False)
                 or bool(homing and homing.get('touring')))):
        # Route-stop blasts must hit nearby fighters and props, but never
        # knock their own carrier out of its multi-target flight.
        return None
    if isinstance(msg, ExplodeMessage) and getattr(self, '_bst_shrapnel', False):
        _shrapnel_pop(self)
        return None
    if isinstance(msg, ExplodeMessage) and getattr(self, '_bst_ice_orb', False):
        if self.node:
            pos = self.node.position
            bs.emitfx(position=pos, velocity=(0, 3, 0), count=16, scale=0.6,
                      spread=0.4, chunk_type='ice')
            _snd('shatter', 0.8, pos)
        for cr in getattr(self, '_bst_ice_crystals', ()):
            _safe_del(cr)
        self._bst_ice_crystals = []  # type: ignore[attr-defined]
        self._bst_flight = None  # type: ignore[attr-defined]
        self.handlemessage(bs.DieMessage())
        return None
    if isinstance(msg, ExplodeMessage) and getattr(self, '_bst_shell', False):
        _shell_pop(self)
        return None
    game_ref = getattr(self, '_bst_ball_game', None)
    if game_ref is not None:
        # The ball game's ball: punches and blasts don't set it off; when
        # it goes off, the game sorts out who missed it.
        if isinstance(msg, bs.HitMessage):
            return None
        if isinstance(msg, bs.PickedUpMessage):
            # Anyone may grab it: off it goes with them in tow.
            picker = msg.node
            homing = getattr(self, '_bst_homing', None) or {}
            spaz = picker.getdelegate(Spaz) if picker else None
            if spaz is not None and homing.get('rider') != picker:
                _catch(spaz, self)
            return None
        game = game_ref()
        if (isinstance(msg, ExplodeMessage) and game is not None
                and not getattr(self, '_exploded', False)):
            game.bsm_ball_hit(self)
            return None
    if (
        game_ref is None
        and homing is not None
        and getattr(self, '_bst_flight', None) is not None
    ):
        if isinstance(msg, bs.HitMessage):
            return None
        if (isinstance(msg, bs.PickedUpMessage)
                and not getattr(self, '_bst_ice_orb', False)):
            picker = msg.node
            spaz = picker.getdelegate(Spaz) if picker else None
            result = _orig_bomb_handlemessage(self, msg)
            if spaz is not None and spaz.is_alive() and self.node:
                if homing.get('rider') != picker:
                    _let_go(homing, self)
                    homing['rider'] = picker
                    homing['ride_until'] = bs.time() + 2.5
                    self.owner = picker
                    if spaz.source_player is not None:
                        self._source_player = spaz.source_player  # type: ignore[attr-defined]
                    if homing.get('target') == picker:
                        nxt = _next_in_round(homing, picker)
                        homing['sender'] = picker
                        homing['deflects'] = homing.get('deflects', 0) + 1
                        if nxt is not None:
                            homing['target'] = nxt
                            homing['straight'] = False
                            heading, _ = _norm([
                                a - b for a, b in zip(
                                    nxt.position_center, self.node.position)])
                            homing['dir'] = heading
                            homing['vel'] = tuple(
                                c * homing['speed'] for c in heading)
                            self._bst_levitate = True  # type: ignore[attr-defined]
                            self._bst_unparriable = True  # type: ignore[attr-defined]
                            self.hit_subtype = 'bsm_unparriable'
                        else:
                            homing['target'] = None
                            homing['straight'] = True
                            facing = _aim_dir(spaz)
                            homing['dir'] = facing
                            homing['vel'] = tuple(
                                c * homing['speed'] for c in facing)
                    try:
                        self.node.gravity_scale = 0.0
                    except Exception:
                        pass
                    _popup_text('ПОЙМАЛ!', picker.position,
                                _bright(_color(spaz), 1.0))
                    _snd('swip2', 0.9, self.node.position)
            return result
        if (isinstance(msg, bs.DroppedMessage)
                and not getattr(self, '_bst_ice_orb', False)
                and homing.get('rider') is not None):
            homing['rider'] = None
            homing['ride_until'] = 0.0
    if (
        isinstance(msg, ExplodeMessage)
        and homing is not None
        and homing.get('deflects', 0) >= CONE_AFTER_DEFLECTS
        and not homing.get('timed_out', False)
        and not getattr(self, '_bst_ice_orb', False)
        and game_ref is None
        and not getattr(self, '_exploded', False)
    ):
        _cone_blast(self)
        return None
    result = _orig_bomb_handlemessage(self, msg)
    if isinstance(msg, ArmMessage):
        if getattr(self, '_bst_supermine', False):
            self._bst_supermine = False  # type: ignore[attr-defined]
            _activate_supermine(self, kicked=False)
        elif getattr(self, '_bst_mine_spread', False):
            self._bst_mine_spread = False  # type: ignore[attr-defined]
            _spread_mines(self)
    if getattr(self, '_bst_tentacle_owner', None) is not None:
        if isinstance(msg, bs.DroppedMessage):
            _start_tentacle(self)
        elif isinstance(msg, bs.PickedUpMessage):
            _stop_tentacle(self)
    return result



def _patched_bomb_handle_impact(self: Bomb) -> None:
    if not self.node:
        return
    # Small homing bombs pass right through BSM Mega Sky floating obstacles.
    try:
        activity = bs.getactivity(doraise=False)
        obs_mat = (activity.customdata.get('bsm_fly_obs_mat')
                   if activity is not None else None)
        if obs_mat is not None:
            opposing = bs.getcollision().opposingnode
            if opposing and obs_mat in getattr(opposing, 'materials', ()):
                is_small_homing = (
                    getattr(self, '_bst_ice_orb', False)
                    or getattr(self, '_bst_levitate', False)
                    or (
                        getattr(self, '_bst_shell', False)
                        and bool((getattr(self, '_bst_shell_state', None)
                                  or {}).get('homing'))
                    )
                )
                if is_small_homing:
                    return
    except bs.NotFoundError:
        pass
    except Exception:
        pass
    if getattr(self, '_bst_levitate', False):
        # Homing after our punch: only its target sets it off; walls,
        # floors, props, our owner and bystanders are ignored.
        try:
            node = bs.getcollision().opposingnode
        except bs.NotFoundError:
            return
        if not node or node.getnodetype() != 'spaz' or node == self.owner:
            self._bst_bump_time = bs.time()  # type: ignore[attr-defined]
            return
        homing = getattr(self, '_bst_homing', None)
        # After switching targets the projectile can remain physically
        # touching the previous fighter for another collision tick. Never
        # let that stale contact fall through to Bomb._handle_impact(), which
        # would explode a tour bomb (or delete an ice orb) after its first
        # target.
        routed = (getattr(self, '_bst_ice_orb', False)
                  or bool(homing and homing.get('touring')))
        if homing is None:
            if routed:
                self._bst_bump_time = bs.time()  # type: ignore[attr-defined]
                return
        else:
            ignore_until = homing.get('ignore_until', 0.0)
            if (node == homing.get('ignore_node')
                    and bs.time() < ignore_until):
                self._bst_bump_time = bs.time()  # type: ignore[attr-defined]
                return
            if node != homing.get('target'):
                self._bst_bump_time = bs.time()  # type: ignore[attr-defined]
                return
            if not homing.get('low'):
                here = self.node.position
                victim = node.getdelegate(Spaz)
                if getattr(victim, '_ab_active', False):
                    if getattr(self, '_bst_ice_orb', False):
                        _ice_orb_advance(self, node, freeze=False)
                        return
                    if homing.get('touring'):
                        _impact_tour_hit(self, node, damage=False)
                        return
                if _try_contact_deflect(self, homing.get('last', here), here):
                    return  # Met their fist: deflected, not hit.
                if getattr(self, '_bst_ice_orb', False):
                    _ice_orb_advance(self, node, freeze=True)
                    return
                if homing.get('touring'):
                    _impact_tour_hit(self, node)
                    return
                if getattr(victim, '_ab_active', False):
                    _parry_blast(self, node)
                    return
    elif getattr(self, '_bst_impact_skip', None) is not None:
        try:
            node = bs.getcollision().opposingnode
        except bs.NotFoundError:
            node = None
        if node != self.owner:
            owner_spaz = (self.owner.getdelegate(Spaz)
                          if self.owner else None)
            owner_src = getattr(self, '_source_player', None)
            owner_team = getattr(owner_src, 'team', None)
            other_spaz = (node.getdelegate(Spaz)
                          if node and node.getnodetype() == 'spaz' else None)
            if other_spaz is None or not other_spaz.is_alive():
                is_enemy_spaz = False
            elif owner_spaz is not None:
                is_enemy_spaz = _is_enemy(owner_spaz, other_spaz)
            elif owner_team is not None:
                other_src = getattr(other_spaz, 'source_player', None)
                is_enemy_spaz = getattr(other_src, 'team', None) is not owner_team
            else:
                is_enemy_spaz = True
            if (not is_enemy_spaz
                    and _impact_skip_bounce(self, self.node.position)):
                return
    _orig_bomb_handle_impact(self)



def _patched_curse_explode(self: Spaz, source_player: Any = None) -> None:
    if getattr(self, '_bst_qte', None) is not None:
        return  # Mid-QTE or mid-countdown: the nuke decides now.
    if (
        self._cursed  # pylint: disable=protected-access
        and self.node
        and getattr(self, '_ab_active', False)  # Parried (Absorb Shield).
        and isinstance(self, PlayerSpaz)
    ):
        _start_nuke_qte(self, source_player)
        return
    _orig_curse_explode(self, source_player)



def _qte_press(key: str, orig_name: str) -> Any:
    def _press(self: Spaz) -> None:
        qte = getattr(self, '_bst_qte', None)
        if qte is not None and not qte.get('done', False):
            _qte_input(self, key)
            return
        globals()[orig_name](self)

    return _press

# ------------------------- Retire the split mods ---------------------------

def _retire_split_mods() -> None:
    """BSM used to ship as several separate plugins (absorb_shield.py,
    boosters.py, bsm_updater.py). If one of those old copies is already
    running - built into an earlier APK or left in the mods folder - put
    the engine's own methods back so this mod patches a clean game. (The
    old copies always load the shield first, so its captures are the
    engine's own methods.)"""
    absorb = (sys.modules.get('bsm_absorb_shield')
              or sys.modules.get('absorb_shield'))
    if absorb is not None:
        for attr, name in (
            ('__init__', '_orig_init'),
            ('handlemessage', '_orig_handlemessage'),
            ('on_pickup_press', '_orig_pickup_press'),
            ('on_hold_position_press', '_orig_hold_position_press'),
            ('drop_bomb', '_orig_drop_bomb'),
        ):
            orig = getattr(absorb, name, None)
            if orig is not None:
                setattr(Spaz, attr, orig)
    boosters = (sys.modules.get('bsm_boosters')
                or sys.modules.get('boosters'))
    if boosters is not None:
        for attr, name in (
            ('set_land_mine_count', '_orig_set_land_mine_count'),
            ('curse_explode', '_orig_curse_explode'),
            ('on_jump_press', '_orig_jump_press'),
            ('on_punch_press', '_orig_punch_press'),
            ('on_bomb_press', '_orig_bomb_press'),
        ):
            orig = getattr(boosters, name, None)
            if orig is not None:
                setattr(Spaz, attr, orig)
        for cls, attr, name in (
            (Bomb, '_handle_impact', '_orig_bomb_handle_impact'),
            (Bomb, 'handlemessage', '_orig_bomb_handlemessage'),
        ):
            orig = getattr(boosters, name, None)
            if orig is not None:
                setattr(cls, attr, orig)
    # Their guards too, so a late-loading old copy patches nothing on top.
    Spaz._ab_patched = True  # type: ignore[attr-defined]
    Spaz._bst_patched = True  # type: ignore[attr-defined]

# ------------------------------ Self-update --------------------------------
# Only a bumped BSM_VERSION counts as a release, so work in progress on
# main never reaches players.

RAW_URL = 'https://raw.githubusercontent.com/ir00nman/BSM/main/'
FILES = {
    # Downloaded file -> module names that may already be running it.
    'bsm.py': ('bsm', 'bsm_builtin'),
}
# The mod used to be three separate plugin files; they only get in the way
# now, so the mods folder is cleaned of them whenever we are online.
_LEGACY_FILES = ('absorb_shield.py', 'boosters.py', 'bsm_updater.py')
_VERSION_RE = re.compile(r"^BSM_VERSION = '([^']+)'", re.MULTILINE)


def _version_key(version: str) -> tuple:
    return tuple(int(part) for part in re.findall(r'\d+', version))


def _running_version(modules: tuple) -> str:
    """Highest version among the copies loaded right now."""
    best = '0'
    for name in modules:
        version = getattr(sys.modules.get(name), 'BSM_VERSION', None)
        if version and _version_key(version) > _version_key(best):
            best = version
    return best


def _ssl_context() -> ssl.SSLContext:
    try:
        import certifi  # Bundled with the game.

        return ssl.create_default_context(cafile=certifi.where())
    except Exception:
        return ssl.create_default_context()


def _fetch(name: str, context: ssl.SSLContext) -> str | None:
    request = urllib.request.Request(
        f'{RAW_URL}{name}?cb={random.randint(1, 1000000000)}',
        headers={'User-Agent': 'BSM-updater', 'Cache-Control': 'no-cache'},
    )
    with urllib.request.urlopen(request, timeout=15, context=context) as resp:
        if resp.status != 200:
            return None
        return resp.read().decode('utf-8')


def _looks_valid(text: str, name: str) -> bool:
    """A real plugin file, not an error page or a half download."""
    if '# ba_meta require api 9' not in text:
        return False
    if '# ba_meta export babase.Plugin' not in text:
        return False
    try:
        compile(text, name, 'exec')
    except SyntaxError:
        return False
    return True


def _check_for_updates() -> None:
    moddir = babase.app.env.python_directory_user
    if not moddir:
        return
    try:
        os.makedirs(moddir, exist_ok=True)
        context = _ssl_context()
    except Exception:
        return
    updated = []
    for name, modules in FILES.items():
        try:
            text = _fetch(name, context)
        except Exception:
            continue  # Offline or GitHub hiccup: keep what we have.
        if not text or not _looks_valid(text, name):
            continue
        match = _VERSION_RE.search(text)
        if match is None:
            continue
        remote = match.group(1)
        if _version_key(remote) <= _version_key(_running_version(modules)):
            continue
        path = os.path.join(moddir, name)
        try:
            with open(path + '.tmp', 'w', encoding='utf-8') as outfile:
                outfile.write(text)
            os.replace(path + '.tmp', path)
        except Exception:
            continue
        updated.append(remote)
    for legacy in _LEGACY_FILES:
        try:
            os.remove(os.path.join(moddir, legacy))
        except OSError:
            pass
    if updated:
        babase.pushcall(
            babase.CallStrict(_announce, max(updated, key=_version_key)),
            from_other_thread=True,
        )


def _announce(version: str) -> None:
    babase.screenmessage(
        f'BSM: загружено обновление {version} — перезапусти игру',
        color=(0.4, 1.0, 0.4),
    )
    try:
        from babase import _commonassets

        _commonassets.audio.ding.get().play()
    except Exception:
        pass

# -------------------- Whole-Map Camera Lock Button -------------------------

_MAP_LOCK_CFG = 'bsm_map_lock'
_map_lock_enabled: bool = False
_map_lock_timer: babase.AppTimer | None = None
_map_lock_root: Any = None
_map_lock_btn: Any = None
_map_lock_vsize: tuple[float, float] | None = None
_last_fg_act_ref: weakref.ref | None = None


def _load_map_lock_pref() -> None:
    global _map_lock_enabled
    try:
        _map_lock_enabled = bool(babase.app.config.get(_MAP_LOCK_CFG, False))
    except Exception:
        _map_lock_enabled = False


def _save_map_lock_pref(val: bool) -> None:
    try:
        cfg = babase.app.config
        cfg[_MAP_LOCK_CFG] = bool(val)
        cfg.commit()
    except Exception:
        pass


def _foreground_match_activity() -> Any:
    """Return active gameplay host activity, or None in menus/overlays."""
    try:
        uiv1 = getattr(babase.app, 'ui_v1', None)
        if uiv1 is not None and getattr(uiv1, 'has_main_window', lambda: False)():
            return None
    except Exception:
        pass
    act = None
    try:
        getter = getattr(bs, 'get_foreground_host_activity', None)
        if getter is not None:
            act = getter()
    except Exception:
        act = None
    if act is None:
        return None
    if act.__class__.__name__ == 'MainMenuActivity':
        return None
    if not isinstance(act, bs.GameActivity):
        return None
    if getattr(act, 'expired', False):
        return None
    try:
        if getattr(act, 'has_ended', lambda: False)():
            return None
    except Exception:
        return None
    if getattr(act, '_game_over', False):
        return None
    if getattr(act, 'globalsnode', None) is None:
        return None
    return act


def _valid_bounds(b: Any) -> tuple[float, float, float, float, float, float] | None:
    try:
        x0, y0, z0, x1, y1, z1 = (float(v) for v in b)
    except Exception:
        return None
    if any(not math.isfinite(v) or abs(v) > 200.0 for v in (x0, y0, z0, x1, y1, z1)):
        return None
    if x1 <= x0 or y1 <= y0 or z1 <= z0:
        return None
    if (x1 - x0) > 120.0 or (y1 - y0) > 80.0 or (z1 - z0) > 120.0:
        return None
    return (x0, y0, z0, x1, y1, z1)


def _compute_map_lock_anchors(act: Any) -> list[tuple[float, float, float]]:
    """Compute 4 invisible corner AOI points enclosing the full playable map."""
    gnode = act.globalsnode
    is_flying = bool(getattr(gnode, 'happy_thoughts_mode', False))
    bounds: tuple[float, float, float, float, float, float] | None = None

    # Prefer the map's own static AOI box so toggling during a nuke zoom or
    # mid-round never locks onto a shrunken temporary camera box.
    amap = getattr(act, 'map', None)
    if amap is not None:
        try:
            get_box = getattr(amap, 'get_def_bound_box', None)
            if get_box is not None:
                bounds = _valid_bounds(get_box('area_of_interest_bounds'))
        except Exception:
            bounds = None

    if bounds is None and _gstate(act).get('nuke_count', 0) == 0:
        try:
            bounds = _valid_bounds(gnode.area_of_interest_bounds)
        except Exception:
            bounds = None

    # Fallback: union of spawn/flag/powerup map points with slight margin.
    if bounds is None and amap is not None:
        defs = getattr(amap, 'defs', None)
        pts = getattr(defs, 'points', None) if defs is not None else None
        if isinstance(pts, dict) and pts:
            xs: list[float] = []
            ys: list[float] = []
            zs: list[float] = []
            for p in pts.values():
                if isinstance(p, (tuple, list)) and len(p) >= 3:
                    xs.append(float(p[0]))
                    ys.append(float(p[1]))
                    zs.append(float(p[2]))
            if xs:
                bounds = (
                    min(xs) - 2.5,
                    min(ys) - 1.0,
                    min(zs) - (0.0 if is_flying else 2.5),
                    max(xs) + 2.5,
                    max(ys) + 2.5,
                    max(zs) + (0.0 if is_flying else 2.5),
                )

    if bounds is None:
        return []

    x0, y0, z0, x1, y1, z1 = bounds
    if is_flying:
        z_mid = (z0 + z1) * 0.5
        return [
            (x0, y0, z_mid),
            (x1, y0, z_mid),
            (x0, y1, z_mid),
            (x1, y1, z_mid),
        ]
    # 4 opposite box vertices enclose the full 3D arena volume cleanly.
    return [
        (x0, y0, z0),
        (x1, y0, z1),
        (x0, y1, z1),
        (x1, y1, z0),
    ]


def _clear_map_lock_nodes(act: Any) -> None:
    gs = _gstate(act)
    nodes = gs.pop('map_lock_nodes', None)
    if nodes:
        for anc in nodes:
            _safe_del(anc)
    gs['map_lock_applied'] = False


def _apply_map_lock(act: Any, enable: bool) -> None:
    """Spawn or remove invisible AOI corner anchors on act."""
    if act is None or getattr(act, 'expired', False):
        return
    try:
        with act.context:
            _clear_map_lock_nodes(act)
            if not enable:
                return
            pts = _compute_map_lock_anchors(act)
            if not pts:
                return
            gs = _gstate(act)
            mat = gs.get('map_lock_ghost_mat')
            if mat is None:
                mat = bs.Material()
                mat.add_actions(
                    actions=(
                        ('modify_part_collision', 'collide', False),
                        ('modify_part_collision', 'physical', False),
                    )
                )
                gs['map_lock_ghost_mat'] = mat
            nuke_active = int(gs.get('nuke_count', 0)) > 0
            nodes: list[bs.Node] = []
            for pos in pts:
                anc = bs.newnode(
                    'prop',
                    attrs={
                        'body_scale': 0.2,
                        'body': 'sphere',
                        'position': pos,
                        'gravity_scale': 0.0,
                        'max_speed': 0.0,
                        'is_area_of_interest': not nuke_active,
                        'materials': [mat],
                    },
                )
                nodes.append(anc)
            gs['map_lock_nodes'] = nodes
            gs['map_lock_applied'] = True
    except Exception:
        logging.exception('BSM: failed to update map lock anchors')


def _destroy_map_lock_ui() -> None:
    global _map_lock_root, _map_lock_btn, _map_lock_vsize
    root = _map_lock_root
    _map_lock_root = None
    _map_lock_btn = None
    _map_lock_vsize = None
    if root is not None:
        try:
            root.delete()
        except Exception:
            pass


def _refresh_map_lock_btn() -> None:
    btn = _map_lock_btn
    if btn is None:
        return
    try:
        import bauiv1 as bui

        bui.buttonwidget(
            edit=btn,
            label='ВСЯ КАРТА' if _map_lock_enabled else 'КАРТА',
            color=(0.14, 0.54, 0.80) if _map_lock_enabled else (0.22, 0.27, 0.34),
        )
    except Exception:
        pass


def _toggle_map_lock() -> None:
    global _map_lock_enabled
    _map_lock_enabled = not _map_lock_enabled
    _save_map_lock_pref(_map_lock_enabled)
    _refresh_map_lock_btn()
    act = _foreground_match_activity()
    if act is not None:
        _apply_map_lock(act, _map_lock_enabled)
    try:
        if _map_lock_enabled:
            babase.screenmessage(
                'Камера: вся карта зафиксирована', color=(0.45, 0.90, 1.0)
            )
        else:
            babase.screenmessage('Камера: обычная', color=(0.82, 0.86, 0.92))
    except Exception:
        pass


def _ensure_map_lock_ui(show: bool) -> None:
    global _map_lock_root, _map_lock_btn, _map_lock_vsize
    if not show:
        if _map_lock_root is not None:
            _destroy_map_lock_ui()
        return
    try:
        import bauiv1 as bui

        overlay = bui.get_special_widget('overlay_stack')
        vw, vh = bui.get_virtual_screen_size()
        vsize = (round(float(vw), 1), round(float(vh), 1))
        if _map_lock_root is not None and _map_lock_vsize == vsize:
            try:
                if _map_lock_root.exists():
                    return
            except Exception:
                return
        _destroy_map_lock_ui()
        bw, bh = 122.0, 40.0
        ox = float(vw) * 0.5 - 242.0
        oy = float(vh) * 0.5 - 32.0
        root = bui.containerwidget(
            parent=overlay,
            size=(bw, bh),
            stack_offset=(ox, oy),
            background=False,
            claims_left_right=False,
            claims_tab=False,
            selection_loop_to_parent=False,
        )
        btn = bui.buttonwidget(
            parent=root,
            position=(0.0, 0.0),
            size=(bw, bh),
            label='ВСЯ КАРТА' if _map_lock_enabled else 'КАРТА',
            text_scale=0.80,
            color=(0.14, 0.54, 0.80) if _map_lock_enabled else (0.22, 0.27, 0.34),
            textcolor=(1.0, 1.0, 1.0),
            button_type='square',
            enable_sound=True,
            selectable=False,
            on_activate_call=_toggle_map_lock,
        )
        _map_lock_root = root
        _map_lock_btn = btn
        _map_lock_vsize = vsize
    except Exception:
        pass


def _cleanup_stale_match_state(cur_act: Any) -> None:
    _punch_bonus[0] = None
    for k in list(_blast_bonus):
        if not k:
            _blast_bonus.pop(k, None)
    prev_if = _IMPACT_FRAME_STATE['act_ref']() if _IMPACT_FRAME_STATE.get('act_ref') is not None else None
    if prev_if is None or prev_if is not cur_act:
        _IMPACT_FRAME_STATE['on'] = False
        _IMPACT_FRAME_STATE['act_ref'] = None
        _IMPACT_FRAME_STATE['token'] = None
    prev_sl = _SLOWMO['act_ref']() if _SLOWMO.get('act_ref') is not None else None
    if prev_sl is None or prev_sl is not cur_act:
        _slowmo_reset()
    _FX_TIMERS.clear()
    _NUKE_TIMERS.clear()


def _map_lock_tick() -> None:
    global _last_fg_act_ref
    try:
        act = _foreground_match_activity()
        if act is not None:
            prev_act = _last_fg_act_ref() if _last_fg_act_ref is not None else None
            if prev_act is not act:
                _cleanup_stale_match_state(act)
                _last_fg_act_ref = weakref.ref(act)
            _ensure_map_lock_ui(True)
            if _map_lock_enabled:
                gs = _gstate(act)
                if not gs.get('map_lock_applied', False):
                    _apply_map_lock(act, True)
        else:
            prev_act = _last_fg_act_ref() if _last_fg_act_ref is not None else None
            if prev_act is not None and (getattr(prev_act, 'expired', False) or getattr(prev_act, '_game_over', False)):
                _cleanup_stale_match_state(None)
                _last_fg_act_ref = None
            _ensure_map_lock_ui(False)
    except Exception:
        logging.exception('BSM: _map_lock_tick failed')


def _start_map_lock() -> None:
    global _map_lock_timer
    if _map_lock_timer is not None:
        return
    _load_map_lock_pref()
    try:
        _map_lock_timer = babase.AppTimer(0.25, _map_lock_tick, repeat=True)
    except Exception:
        pass


# -------------------------- Усиленный бросок ------------------------------

SUPER_THROW_BASE_MULT = 1.0
SUPER_THROW_MULT_PER_LEVEL = 0.45  # 100% -> 1.45x, 200% -> 1.90x, 300% -> 2.35x
SUPER_THROW_BASE_CAP = 18.0  # 100% -> 22.5, 200% -> 27.0, 300% -> 31.5 m/s
SUPER_THROW_CAP_PER_LEVEL = 4.5
SUPER_THROW_MIN_BASE = 9.0  # Weak standing throw still gets a clean boost.
SUPER_THROW_MIN_PER_LEVEL = 2.5
SUPER_THROW_BASE_DMG = 280.0
SUPER_THROW_CHARGE_DMG = 0.16


def _st_list(act: Any = None) -> list[dict[str, Any]]:
    if act is None:
        act = bs.getactivity(doraise=False)
    if act is None:
        return []
    lst = act.customdata.get('bsm_super_throws')
    if lst is None:
        lst = []
        act.customdata['bsm_super_throws'] = lst
    return lst


def _st_flight_mat(act: Any) -> bs.Material | None:
    if act is None:
        return None
    gs = _gstate(act)
    mat = gs.get('st_flight_mat')
    if mat is not None:
        return mat
    try:
        shared = SharedObjects.get()
        mat = bs.Material()
        # Let super-thrown objects sail past invisible map railing bumpers
        # without bouncing wildly back into the arena.
        mat.add_actions(
            conditions=('they_have_material', shared.railing_material),
            actions=(
                ('modify_part_collision', 'collide', False),
                ('modify_part_collision', 'physical', False),
            ),
        )
        mat.add_actions(
            conditions=('they_have_material', shared.footing_material),
            actions=(
                ('modify_part_collision', 'friction', 0.0),
            ),
        )
        gs['st_flight_mat'] = mat
        return mat
    except Exception:
        return None


def _st_same_team(
    owner_spaz: Spaz | None,
    owner_team: Any,
    other: Spaz,
) -> bool:
    if owner_spaz is not None:
        return not _is_enemy(owner_spaz, other)
    if owner_team is not None:
        return _team(other) is owner_team
    return False


def _st_push(
    target: bs.Node,
    pos: Sequence[float],
    fdir: Sequence[float],
    magnitude: float,
    velocity_magnitude: float,
) -> None:
    if not target or target.getnodetype() not in ('spaz', 'prop', 'bomb'):
        return
    target.handlemessage(
        'impulse',
        pos[0],
        pos[1],
        pos[2],
        0.0,
        0.0,
        0.0,
        magnitude,
        velocity_magnitude,
        0.0,
        0,
        fdir[0],
        fdir[1],
        fdir[2],
    )


def _st_set_velocity(
    node: bs.Node,
    h_type: str,
    target_vel: tuple[float, float, float],
) -> None:
    # Apply clean target velocity without stun/KO or ODE-breaking spikes.
    if not node:
        return
    if h_type in ('bomb', 'prop'):
        try:
            node.velocity = target_vel
            return
        except Exception:
            pass
    try:
        cur = node.velocity
        dv = (
            target_vel[0] - float(cur[0]),
            target_vel[1] - float(cur[1]),
            target_vel[2] - float(cur[2]),
        )
    except Exception:
        dv = target_vel
    dlen = math.sqrt(dv[0] * dv[0] + dv[1] * dv[1] + dv[2] * dv[2])
    if dlen < 0.05:
        return
    pos = node.position_center if h_type == 'spaz' else node.position
    # Pure velocity-change impulse (magnitude=0) keeps flight natural and stable.
    _st_push(
        node,
        pos,
        (dv[0] / dlen, dv[1] / dlen, dv[2] / dlen),
        0.0,
        min(420.0, dlen * 18.0),
    )


def _st_find_active(node: bs.Node | None) -> dict[str, Any] | None:
    if not node:
        return None
    for st in _st_list():
        if st.get('active') and st.get('held') == node:
            return st
    return None


def _st_restore_physics(st: dict[str, Any]) -> None:
    if st.get('restored'):
        return
    st['restored'] = True
    held = st.get('held')
    mat = st.get('flight_mat')
    pmat = st.get('player_mat')
    if held:
        try:
            cur_mats = tuple(held.materials)
            if mat is not None:
                cur_mats = tuple(m for m in cur_mats if m != mat)
            if st.get('removed_player_mat') and pmat is not None and pmat not in cur_mats:
                cur_mats = cur_mats + (pmat,)
            held.materials = cur_mats
        except Exception:
            pass
        if st.get('h_type') == 'spaz':
            try:
                cur_rmats = tuple(held.roller_materials)
                if mat is not None:
                    cur_rmats = tuple(m for m in cur_rmats if m != mat)
                if st.get('removed_roller_player_mat') and pmat is not None and pmat not in cur_rmats:
                    cur_rmats = cur_rmats + (pmat,)
                held.roller_materials = cur_rmats
            except Exception:
                pass
        orig_g = st.get('orig_gravity')
        if orig_g is not None:
            try:
                held.gravity_scale = orig_g
            except Exception:
                pass


def _st_stop(st: dict[str, Any]) -> None:
    if not st.get('active'):
        return
    st['active'] = False
    _st_restore_physics(st)
    _safe_del(st.get('tlight'))
    st['tlight'] = None
    timer = st.get('timer')
    if timer is not None:
        _FX_TIMERS.discard(timer)
        st['timer'] = None
    try:
        lst = _st_list(st.get('act_ref')() if st.get('act_ref') else None)
        if st in lst:
            lst.remove(st)
    except Exception:
        pass


def _st_redirect(
    st: dict[str, Any],
    defender: Spaz,
    speed_mult: float,
    label: str,
    sound: str,
    toward_owner: bool = True,
) -> None:
    # Reflect or bat back a flying super-thrown object.
    held = st.get('held')
    dnode = defender.node
    if not st.get('active') or not held or not dnode:
        return
    prev_owner = st.get('owner')
    h_type = st['h_type']
    pos = held.position_center if h_type == 'spaz' else held.position
    heading: tuple[float, float, float] | None = None
    stick = math.hypot(
        float(getattr(defender, '_bst_stick_lr', 0.0)),
        float(getattr(defender, '_bst_stick_ud', 0.0)),
    )
    if not toward_owner or stick >= 0.25:
        heading = _aim_dir(defender)
    elif prev_owner and prev_owner != dnode:
        ps = prev_owner.getdelegate(Spaz)
        if ps is not None and ps.is_alive():
            vec, dlen = _norm([
                prev_owner.position_center[k] - pos[k] for k in range(3)
            ])
            if dlen > 1e-3:
                heading = (vec[0], 0.0, vec[2])
    if heading is None:
        heading, _ = _norm((-st['aim'][0], 0.0, -st['aim'][2]))
    flat, flen = _norm((heading[0], 0.0, heading[2]))
    if flen < 1e-4:
        flat = (1.0, 0.0, 0.0)

    new_spd = min(SUPER_THROW_BASE_CAP + 3.0 * SUPER_THROW_CAP_PER_LEVEL + 3.0, max(14.0, st['speed'] * speed_mult))
    new_vy = max(2.2, min(6.5, float(st['lift_y'])))
    st['speed'] = new_spd
    st['aim'] = flat
    st['lift_y'] = new_vy
    st['owner'] = dnode
    st['owner_team'] = _team(defender)
    st['source'] = defender.source_player
    st['hit_nodes'] = {dnode, held}
    st['time'] = 0.0
    st['max_time'] = min(1.0, float(st['max_time']) + 0.15)
    st['parry_cd'] = bs.time() + 0.14
    st['col'] = _bright(_color(defender), 1.0)
    _st_set_velocity(held, h_type, (flat[0] * new_spd, new_vy, flat[2] * new_spd))
    if h_type == 'bomb':
        bmb = held.getdelegate(Bomb)
        if bmb is not None:
            bmb.owner = dnode
            if defender.source_player is not None:
                bmb._source_player = defender.source_player  # type: ignore[attr-defined]
    col = st['col']
    _snd(sound, 0.95, pos)
    _flash(pos, col, 0.52, 0.85, 0.90, 0.16)
    _ring(dnode.position, col, 2.3, 0.24, peak_opacity=0.52)
    bs.emitfx(
        position=pos,
        velocity=(flat[0] * 9.0, 2.5, flat[2] * 9.0),
        count=18,
        scale=0.72,
        spread=0.32,
        chunk_type='spark',
    )
    _popup_text(label, dnode.position, col, big=True)


def _st_try_punch_parry(spaz: Spaz, hit: bs.Node | None) -> bool:
    st = _st_find_active(hit)
    if st is None or not spaz.node:
        return False
    if st.get('owner') == spaz.node:
        return False
    if bs.time() < float(st.get('parry_cd', 0.0)):
        return False
    spaz._punched_nodes.add(hit)
    _st_redirect(
        st,
        spaz,
        speed_mult=1.15,
        label='ОТБИТО!',
        sound='bsm_pingpong_hit',
        toward_owner=True,
    )
    return True


def _st_try_catch(node: bs.Node | None, picker: bs.Node | None) -> bool:
    st = _st_find_active(node)
    if st is None or not picker:
        return False
    if st.get('owner') == picker:
        return False
    sp = picker.getdelegate(Spaz)
    pos = picker.position
    col = _bright(_color(sp), 1.0) if sp is not None else (0.95, 0.92, 0.45)
    _st_stop(st)
    _snd('swip2', 0.85, pos)
    _ring(pos, col, 1.8, 0.20, peak_opacity=0.48)
    _popup_text('ПОЙМАЛ!', pos, col)
    return True


def _super_throw_launch(
    spaz: Spaz,
    held: bs.Node,
    charge: float,
    saved_aim: Sequence[float] | None = None,
) -> None:
    if not spaz.node or not held:
        return
    owner_node = spaz.node
    owner_team = _team(spaz)
    source = spaz.source_player
    h_type = held.getnodetype()
    hpos = held.position_center if h_type == 'spaz' else held.position

    try:
        v0 = tuple(float(c) for c in held.velocity)
    except Exception:
        v0 = (0.0, 0.0, 0.0)
    flat_v0, flat_spd = _norm((v0[0], 0.0, v0[2]))

    if flat_spd >= 1.5:
        aim = flat_v0
    else:
        live_aim = _aim_dir(spaz)
        if saved_aim is not None and math.hypot(
            float(getattr(spaz, '_bst_stick_lr', 0.0)),
            float(getattr(spaz, '_bst_stick_ud', 0.0)),
        ) < 0.15:
            aim = (float(saved_aim[0]), 0.0, float(saved_aim[2]))
        else:
            aim = live_aim
        aim, alen = _norm((aim[0], 0.0, aim[2]))
        if alen < 1e-4:
            aim = (1.0, 0.0, 0.0)

    level = max(0.0, min(3.0, charge / 1000.0))
    mult = SUPER_THROW_BASE_MULT + SUPER_THROW_MULT_PER_LEVEL * level
    cap = SUPER_THROW_BASE_CAP + SUPER_THROW_CAP_PER_LEVEL * level
    min_spd = SUPER_THROW_MIN_BASE + SUPER_THROW_MIN_PER_LEVEL * level
    # Scale strictly off the player's actual throw speed (spin / run / jump).
    speed = min(cap, max(min_spd, flat_spd * mult))
    # Preserve real vertical jump/throw arc without sky-rocketing.
    lift_y = max(1.8, min(9.5, v0[1] * (1.0 + 0.15 * level) if v0[1] > 0.5 else 2.6 + 0.7 * level))
    duration = 0.55 + 0.15 * level  # 100% -> 0.70s, 300% -> 1.00s

    _unleash(held)

    act = bs.getactivity(doraise=False)
    flight_mat = _st_flight_mat(act)
    player_mat: bs.Material | None = None
    try:
        player_mat = SharedObjects.get().player_material
    except Exception:
        player_mat = None
    removed_player_mat = False
    removed_roller_player_mat = False
    # Remove player_material during flight so map railing_material (which
    # only collides with player_material) lets the target fly past bumpers
    # deterministically, then restore it when flight ends.
    if flight_mat is not None or player_mat is not None:
        try:
            mats = tuple(getattr(held, 'materials', ()))
            if player_mat is not None and player_mat in mats:
                mats = tuple(m for m in mats if m != player_mat)
                removed_player_mat = True
            if flight_mat is not None and flight_mat not in mats:
                mats = mats + (flight_mat,)
            held.materials = mats
        except Exception:
            pass
        if h_type == 'spaz':
            try:
                rmats = tuple(getattr(held, 'roller_materials', ()))
                if player_mat is not None and player_mat in rmats:
                    rmats = tuple(m for m in rmats if m != player_mat)
                    removed_roller_player_mat = True
                if flight_mat is not None and flight_mat not in rmats:
                    rmats = rmats + (flight_mat,)
                held.roller_materials = rmats
            except Exception:
                pass
    orig_gravity: float | None = None
    try:
        orig_gravity = float(held.gravity_scale)
        held.gravity_scale = max(0.38, 0.78 - 0.13 * level)
    except Exception:
        orig_gravity = None

    _st_set_velocity(held, h_type, (aim[0] * speed, lift_y, aim[2] * speed))

    is_ultra = level >= 2.0
    is_mega = level >= 2.95
    col = (1.0, 0.78, 0.18) if is_mega else _bright(_color(spaz), 1.0)
    snd_name = 'bsm_punch_ultra' if is_ultra else 'bsm_punch_heavy'
    _snd(snd_name, 0.92, hpos)
    _flash(hpos, col, 0.52, 0.85, 0.90, 0.16)
    _dark_ring(owner_node.position, tuple(c * 0.42 for c in col), 2.4 + 0.5 * level, 0.26, peak_opacity=0.58)
    _ring(owner_node.position, col, 2.1 + 0.4 * level, 0.22, peak_opacity=0.46)
    _shake(0.35 + 0.20 * level)
    bs.emitfx(
        position=hpos,
        velocity=(aim[0] * 10.0, 2.2, aim[2] * 10.0),
        count=int(14 + 8 * level),
        scale=0.68 + 0.08 * level,
        spread=0.30,
        chunk_type='spark',
    )
    if is_mega:
        label = 'МЕГА-БРОСОК!'
    elif is_ultra:
        label = 'УЛЬТРА-БРОСОК!'
    else:
        label = 'СУПЕР-БРОСОК!'
    _popup_text(label, owner_node.position, col, big=is_ultra)

    damage = SUPER_THROW_BASE_DMG + SUPER_THROW_CHARGE_DMG * charge
    bowl_mag = 650.0 + 260.0 * level
    bowl_vel = 62.0 + 26.0 * level
    hit_r_spaz = 1.25 + 0.10 * level
    hit_r_prop = 1.15 + 0.08 * level
    act_ref = weakref.ref(act) if act is not None else None
    tlight: bs.Node | None = None
    try:
        tlight = bs.newnode(
            'light',
            owner=held,
            attrs={
                'color': _clamp_hdr(col, 1.0),
                'radius': 0.34,
                'intensity': 0.40,
                'height_attenuated': False,
                'lights_volumes': True,
                'volume_intensity_scale': 0.38,
            },
        )
        attr = 'position_center' if h_type == 'spaz' else 'position'
        held.connectattr(attr, tlight, 'position')
    except Exception:
        tlight = None

    st: dict[str, Any] = {
        'active': True,
        'restored': False,
        'held': held,
        'h_type': h_type,
        'owner': owner_node,
        'owner_team': owner_team,
        'source': source,
        'aim': aim,
        'speed': speed,
        'lift_y': lift_y,
        'col': col,
        'charge': charge,
        'flight_mat': flight_mat,
        'player_mat': player_mat,
        'removed_player_mat': removed_player_mat,
        'removed_roller_player_mat': removed_roller_player_mat,
        'orig_gravity': orig_gravity,
        'hit_nodes': {owner_node, held},
        'time': 0.0,
        'max_time': duration,
        'tick': 0,
        'parry_cd': 0.0,
        'act_ref': act_ref,
        'tlight': tlight,
        'timer': None,
    }
    _st_list(act).append(st)

    def _step() -> None:
        try:
            if not st.get('active'):
                return
            cur_act = bs.getactivity(doraise=False)
            if act_ref is not None and cur_act is not act_ref():
                _st_stop(st)
                return
            st['time'] += _TICK
            st['tick'] += 1
            cur_held = st['held']
            if not cur_held or st['time'] > st['max_time']:
                _st_stop(st)
                return
            if h_type == 'spaz':
                hsp = cur_held.getdelegate(Spaz)
                if hsp is None or not hsp.is_alive():
                    _st_stop(st)
                    return
                pos = cur_held.position_center
            else:
                pos = cur_held.position

            # Detect catch even on prop/crates (where no Spaz/Bomb message fires).
            for fnode in _live_fighters():
                if fnode == st['owner']:
                    continue
                if getattr(fnode, 'hold_node', None) == cur_held:
                    _st_try_catch(cur_held, fnode)
                    return

            bs.emitfx(
                position=pos,
                velocity=(0.0, 0.7, 0.0),
                count=2,
                scale=0.58,
                spread=0.18,
                chunk_type='spark',
            )
            if st['tick'] % 3 == 0:
                bs.emitfx(
                    position=pos,
                    count=1,
                    emit_type='tendrils',
                    tendril_type='thin_smoke',
                )

            cur_owner = st['owner']
            owner_spaz = cur_owner.getdelegate(Spaz) if cur_owner else None
            hit_nodes = st['hit_nodes']
            cur_col = st['col']
            cur_aim = st['aim']
            for other in bs.getnodes():
                if not other or other in hit_nodes:
                    continue
                otype = other.getnodetype()
                if otype not in ('spaz', 'bomb', 'prop'):
                    continue
                opos = other.position_center if otype == 'spaz' else other.position
                away, dist = _norm([opos[k] - pos[k] for k in range(3)])
                hit_r = hit_r_spaz if otype == 'spaz' else hit_r_prop
                if dist > hit_r:
                    continue
                hit_nodes.add(other)
                if dist < 1e-3:
                    away = cur_aim
                push_dir = (away[0], max(0.30, away[1]), away[2])
                if otype == 'spaz':
                    osp = other.getdelegate(Spaz)
                    if osp is None or not osp.is_alive():
                        continue
                    if _st_same_team(owner_spaz, st['owner_team'], osp):
                        continue
                    if (
                        getattr(osp, '_ab_active', False)
                        and not getattr(other, 'invincible', False)
                        and bs.time() >= float(st.get('parry_cd', 0.0))
                    ):
                        # Parry shield reflects the thrown object straight back!
                        if hasattr(osp, '_ab_stored'):
                            _add_charge(osp, damage * 0.8)
                        _st_redirect(
                            st,
                            osp,
                            speed_mult=1.12,
                            label='ОТРАЗИЛ!',
                            sound='bsm_shield_parry',
                            toward_owner=True,
                        )
                        return
                    if (
                        not getattr(other, 'invincible', False)
                        and getattr(osp, 'shield', None) is None
                    ):
                        _st_push(other, opos, push_dir, bowl_mag, bowl_vel)
                    other.handlemessage(
                        bs.HitMessage(
                            pos=opos,
                            source_player=bs.existing(st['source']),
                            force_direction=away,
                            flat_damage=damage,
                            hit_type='impact',
                            hit_subtype='bsm_super_throw',
                        )
                    )
                else:
                    _st_push(other, opos, push_dir, bowl_mag * 0.85, bowl_vel * 0.85)
                _snd('bsm_punch_heavy', 0.85, opos)
                _flash(opos, cur_col, 0.45, 0.72, 0.85, 0.14)
                bs.emitfx(
                    position=opos,
                    velocity=(away[0] * 6.0, 3.0, away[2] * 6.0),
                    count=14,
                    scale=0.68,
                    spread=0.40,
                    chunk_type='spark',
                )
        except Exception:
            _st_stop(st)

    timer = bs.Timer(_TICK, _step, repeat=True)
    st['timer'] = timer
    _FX_TIMERS.add(timer)


def _on_super_throw_check(
    spaz: Spaz,
    held: bs.Node | None,
    saved_aim: Sequence[float] | None = None,
) -> None:
    if not spaz.node or not spaz.is_alive() or not held:
        return
    if spaz.node.hold_node == held:
        return
    if not _charged(spaz):
        return
    h_type = held.getnodetype()
    if h_type not in ('spaz', 'prop', 'bomb'):
        return
    if h_type == 'spaz':
        victim = held.getdelegate(Spaz)
        if victim is None or not victim.is_alive() or not _is_enemy(spaz, victim):
            return
    charge = _take_charge(spaz)
    _super_throw_launch(spaz, held, charge, saved_aim=saved_aim)


def _schedule_super_throw(spaz: Spaz, held: bs.Node | None) -> None:
    if not held or not (
        _charged(spaz) or getattr(spaz, '_ab_active', False)
    ):
        return
    saved_aim = _aim_dir(spaz) if spaz.node else None
    token = object()
    spaz._st_poll_token = token  # type: ignore[attr-defined]
    sp_ref = weakref.ref(spaz)
    act = bs.getactivity(doraise=False)
    act_ref = weakref.ref(act) if act is not None else None
    state = {'ticks': 0}

    def _stop(sp: Spaz | None) -> None:
        if sp is not None and getattr(sp, '_st_poll_token', None) is token:
            sp._st_poll_token = None  # type: ignore[attr-defined]
            sp._st_poll_timer = None  # type: ignore[attr-defined]

    def _poll() -> None:
        sp = sp_ref()
        if sp is None or getattr(sp, '_st_poll_token', None) is not token:
            return
        cur_act = bs.getactivity(doraise=False)
        if (
            (act_ref is not None and cur_act is not act_ref())
            or not sp.node
            or not sp.is_alive()
            or not held
        ):
            _stop(sp)
            return
        state['ticks'] += 1
        if sp.node.hold_node == held:
            if state['ticks'] >= 18:
                _stop(sp)
            return
        _stop(sp)
        _on_super_throw_check(sp, held, saved_aim=saved_aim)

    spaz._st_poll_timer = bs.Timer(  # type: ignore[attr-defined]
        0.02,
        _poll,
        repeat=True,
    )


# ba_meta export babase.Plugin
class BSMPlugin(babase.Plugin):
    """BSM: the parry shield, the bomb boosters and the ball game in one
    mod; keeps itself fresh from GitHub."""

    def __init__(self) -> None:
        # The mod may be both built into BSM and dropped into mods/;
        # only the first copy patches the game.
        if getattr(Spaz, '_bsm_patched', False):
            return
        Spaz._bsm_patched = True  # type: ignore[attr-defined]
        _ensure_audio_files()
        _ensure_mesh_files()
        # Old split copies first, so what we capture below is the engine.
        _retire_split_mods()

        global _orig_init, _orig_handlemessage, _orig_pickup_press
        global _orig_hold_position_press, _orig_drop_bomb
        global _orig_bomb_handle_impact, _orig_bomb_handlemessage
        global _orig_set_land_mine_count, _orig_curse_explode
        global _orig_jump_press, _orig_punch_press, _orig_bomb_press
        global _orig_on_move, _orig_on_move_up_down, _orig_on_move_left_right
        _orig_init = Spaz.__init__
        _orig_handlemessage = Spaz.handlemessage
        _orig_pickup_press = Spaz.on_pickup_press
        _orig_hold_position_press = Spaz.on_hold_position_press
        _orig_drop_bomb = Spaz.drop_bomb
        _orig_bomb_handle_impact = Bomb._handle_impact
        _orig_bomb_handlemessage = Bomb.handlemessage
        _orig_set_land_mine_count = Spaz.set_land_mine_count
        _orig_curse_explode = Spaz.curse_explode
        _orig_jump_press = Spaz.on_jump_press
        _orig_punch_press = Spaz.on_punch_press
        _orig_bomb_press = Spaz.on_bomb_press
        _orig_on_move = getattr(Spaz, 'on_move', None)
        _orig_on_move_up_down = getattr(Spaz, 'on_move_up_down', None)
        _orig_on_move_left_right = getattr(Spaz, 'on_move_left_right', None)

        # The charge is one system now, but the hooks stay: outside mods
        # may spend the shield charge through them too.
        Spaz.bsm_take_charge = staticmethod(_hook_take_charge)
        Spaz.bsm_charge_projectile = staticmethod(_hook_charge_projectile)
        Spaz.bsm_charge_projectile_amount = staticmethod(
            _hook_charge_projectile_amount
        )
        Spaz.bsm_pierce_shield = staticmethod(_hook_pierce_shield)

        Spaz.__init__ = _patched_init
        Spaz.handlemessage = _patched_handlemessage
        Spaz.drop_bomb = _patched_drop_bomb
        # The nuke QTE eats the buttons while it runs; the shield's double
        # tap on 'pickup' sits right under it.
        Spaz.on_pickup_press = _qte_press('pickup', '_patched_pickup_press')
        Spaz.on_hold_position_press = _patched_hold_position_press
        Bomb._handle_impact = _patched_bomb_handle_impact
        Bomb.handlemessage = _patched_bomb_handlemessage
        Spaz.set_land_mine_count = _patched_set_land_mine_count
        Spaz.curse_explode = _patched_curse_explode
        Spaz.on_jump_press = _qte_press('jump', '_orig_jump_press')
        Spaz.on_punch_press = _qte_press('punch', '_orig_punch_press')
        Spaz.on_bomb_press = _qte_press('bomb', '_orig_bomb_press')
        if _orig_on_move is not None:
            Spaz.on_move = _patched_on_move
        if _orig_on_move_up_down is not None:
            Spaz.on_move_up_down = _patched_on_move_up_down
        if _orig_on_move_left_right is not None:
            Spaz.on_move_left_right = _patched_on_move_left_right
        _register_ball_game()

    def on_app_running(self) -> None:
        _start_map_lock()
        threading.Thread(target=_check_for_updates, daemon=True).start()

_SKY_PLANE_Z = -5.52  # Exact Ballistica kHappyThoughtsZPlane.

_EMBEDDED_MESHES: dict[str, str] = {
    'bsm_megasky_island.cob': (
        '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'
        'OlTS'
    ),
    'bsm_megasky_obs.bob': (
        'eNp9W3mcztUXPuerVKPs2ULZBmMJI8NI5pWmSJJUkrZJoyyhVERMUiEiS2ZkmUIpQtYRZUaTlJFi'
        'rJWSomSvVPql37lz3/O9957X9YfzOfdxP8+5y/Oe+/DOJC0DQABIDgBSKNk1Nzulz7pFkXkDj+bu'
        'fu3DKwFSh5bdVYTnMl73UYPH7VqeOyPrvUhi4oHcfunLqll4CuNTsgwueSJb1zepOxVgS8Gi3EbL'
        '3inC+/U+Es84QG5uz4nvFvG832t/bcZlXR9P/scApSdqPLvK3Cg+sgXjin9Qmzej/ONa2rhd18cT'
        '2RrZquqqfaWVzo7ua0kbxtU6ExPnRNe5pi3jsq6PB+CDF6PnlsL47tcMrs6Z+adkrWlr4U5dH8/6'
        'Jrou7SuF9zUlc2QLxmmdKbzOzq+Pa8m4rOvjufba8NxS+F6mZB6JZ1zx8zl3fn1/bRu36/p41jfR'
        '9y51y7jUIeOyrm8+wH8j1exYnbv46XrDJZ7C+Pl4Rswf1QMgVm8SVzw2Luv6eDADgHFbbxLX/C5u'
        '1/XxjJg/Yj6vx9abxPU6DS7r+nioO2Xwebo6d3F9zg7u1PXxjOoRrsfRm8QVj43Luj4efeuxepO4'
        '5ndxu66PZ1SPUA+ObiXOOmRc1vXNV337WL1z6Vzj3M/LL+4dvgtRPIVxfkfOxaP69p6+sXpjnPu5'
        '4uF3QeGyro9H9e0TA2P1xjj3c82v3wXG7bo+HtW3VV2pN8a5n+t16neB92XX9fGovh09N6FzjXM/'
        '1+es3wW+F7uuj0f17ei5OXpjnPu54uF3Ibovp66PR/Xt6Lk5emOc+7nm1+8C43ZdH4/q29Fzc3TL'
        'uNQh47KuNV/4HN05Yn0RdxSA9PS3inDIWNVYzjf61y9A7OeFXwbNo3DmUbj0M8wv9WnPt/2JPd/W'
        'm70e12+E6xf6CecLH2L26+owXI/jB6z1OPdrz7ffd3u+fV88P6d6JG9Y+VFF88t0GDsaIGlY92/V'
        'eiaH+NSGBp+4YVreloJRRX1yS8KOUYzftD85xHd3NLjkGZ5f7PrZ8wDKL56WN3HDiCJ8T8LhcYxv'
        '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'
    ),
    'bsm_megasky_obs.cob': (
        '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'
    ),
    'bsm_megasky_rock.bob': (
        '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'
        'WUvWlnVkXVlP1pcNZEPZSDaW38gmsqlsJr+VzeV38nvZQra0ri1lK+tVa9nGurax3rWV7WR72UF2'
        'lD/IH2Un+ZPsLLvIrvJn2U3+T3aXPWRP2Uv2ln1kX9lP9pe/yAFyoBwkB8shcqgcJofLEXKkHCVH'
        'yzFyrBwnA2SgDJLj5a9ygpwog2WIDJVhcpKcLKfIqXKanC5nyJlylpwt58i5cp6cLxfIcLlQLpKL'
        '5RK5VC6TETJSLpe/yRVypVwlV8s18ne5Vq6T6+UGGSU3yk1ys9wio+VW+Yf8U26Tf8ntcofcKXdJ'
        'h3TK3XKPjJF75T65Xx6QB+UhGSvj5GF5RB6Vx+RxeUKelKfkafm3PCPPynj5jzwnz8sL8qK8JC/L'
        'KzJBXpXX5HV5Q96Ut+RteUfelfes6z1533qVKB9Y1wfWu4fykXwsn8in8pl8Ll/Il/KVfC3fyLfy'
        'nUySyVZRwpVQUillU14qnUqvMqiMKpPyVplVFpVVZVPZVQ6VU+VSuZWPyqPyqnwqvyqgCqpC6iNV'
        'WBVRRVUxVVyVUB+rkqqU+kR9qkqrz1QZVVZ9rsqp8spXfaEqqIqqkvpS+amv1Neqsqqiqqpqqrqq'
        'ofyVXdVUtVRtVUfVVfVUfdVANVSNVGP1jWqimqpm6lvVXH2nvlctVEvVSrVWbVRb1U61Vx1UR/WD'
        '+lF1Uj+pzqqL6qp+Vt3U/1R31UP1VL1Ub9VH9VX9VH/1ixqgBqpBarAaooaqYWq4GqFGqlFqtBqj'
        'xqpxKsC6BqhA61WQGm9dx1vvflUT1EQVrEJUqApTk9RkNUVNVdPUdDVDzVSz1Gw1R81V89R8tUCF'
        'q4VqkVqslqilapmKUJFqufpNrVAr1Sq1Wq1Rv6u1ap1arzaoKLVRbVKb1RYVrbaqP9Sfapv6S21X'
        'O9ROtUs5lFPtVntUjNqr9qn96oA6qA6pWBWnDqsj6qg6po6rE+qk9feUdT2t/lZn1FkVr/5R59R5'
        'dUFdVJfUZXVFJair6pq6rm6om+qWuq3uqLvqnrqvEtUD9VA9Uo/VE/VUPVPP1Qv1Ur1Sr9Ub9Va9'
        'U0kq2SpRuU3YpE3ZbDYvWzpbelsGW0ZbJpu3LbMtiy2rLZstuy2HLactly23zceWx5bXls+W31bA'
        'VtBWyPaRrbD1t4h1LWorZituq9m0ZmtuVb8F//0341JqY2+n/nec8e8qnq341i6s/57N+vvW/23V'
        'XT/WqP6y0NAaf89uUeP/xGWYKA=='
    ),
    'bsm_megasky_top.bob': (
        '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'
        '+pFl/raQoCZd2pM43eOVjCUt3iPrN3b529b2bdJdc83Sjq1hrGXEWrcupTbpQtrcjg2HPuTUh7Zj'
        'Qx7Jepr0OvGw3+roW9WM1Rpm2C6ZL8t66zCPrGmd4jRJ8N+qG2rbnn1Y1gtyOxakdCiM1kKvWK7B'
        '838t66MLkicNVt2NjYWu+WOfleu3ZidPYmyGdkyNMnNcZ1VCh9/A9fB1Qkd+ieuNDcmT7K/12kzl'
        'eST+PA2HOhZkPMuJCaqRn1/iz6/+3iNrxaMlmnzlfSX+vidPvE60Pv5do1LmR+Lzc+JUk27UyyGx'
        'rmp5Pt363EtNul6sTDuuRp5/ic//7btNuk1edt3ylfJ6SXy9Qp806VivdvEPauV1l/i6q57vSuic'
        'lZGs3iOvu8TXvc+LkAFbptXr435S9N3G+4aS5JPQt6W+WOCT4vFS6NSHpGcu3CPf2rmeE7BF1rUL'
        'TycvbSPyW5eslPOryiboT4eL5ylcOlN+np9zzyedyRPP71QPlZ9/QliVTjNfvO8HNQFWet9T7eN0'
        'ARVifhgLsNL8xLBZ2gMmMZ+k03z+/up27K8mMf+k0/znPFsdHVEp1ot0Wq+tj+I050xifUmn9T3z'
        'uDD6ikn0A+nUDyecd2OvmkT/kM7756BJ9BvpvN8OmkR/ks7786BJ9DPp1M9xHnrtMZPof9Kp/4/7'
        '5cQ4TGK/kE775f1OSzT7TWJ/kU77y9Dhd80rk9iPpNN+/JvnkFiPSrF/Saf9e99Vpv3aJPY7zT/t'
        '99IXdt2SCnE+0HrR+cDut4vvuVCcM7S+dM48OpKR/HKCOGeoH+icKdlSr7frFZ33zz2vbaneq31S'
        'XJ5Cp34j/Vitu99svD9Jv1J7Ovkj+V7tweja1IapMPJkaqAazJO1ZV5AL7C2zJv5AH3AVIj5An2Z'
        'H0Zq5g/0B1Mj1g7YDswLzvbA9mB+iHUAdmABGPmzjsCOYP6IdQJ2AmsHZ2dgZ7AAxLoAu7C3MOrI'
        'ugK7gnVErBuwG1gnOLsDu4O9hVgPYA/WE6OurBewF1hXxHoDe4N1g7MPsA9YT8QCgYEsCKNeLBgY'
        'DNYLsbeBb4P1hjMEGAIWhFgoMJSFYRTMwoHhYMGIRQAjwN6GMxIYCRaGWBQwimkwCmfRwGiwcMRi'
        'gDFgEXDGAmPBNIhpgVoWh1E00wF1YNGI9QX2BYuBMx4YDxaHWD9gP5aAkY71B/YH0yGWCEwE6wtn'
        'EjAJLAGxZGAyS8GoP9MD9WD9EUsFpoIlwpkGTANLQWwAcAAbiJGepQPTwfSIDQIOAkuF0wA0gA1E'
        'TAJKbDBG6SwDmAGWjlgmMBNsEJxDgEPABiM2FDiUZWGUwYYBh4FlIJYNzAbLhHM4cDhYFmI5wBw2'
        'AqNhbCRwJNgwxN4BvgOWDeco4CiwEYjlAnPZaIxGsjxgHthIxMYAx4C9A+dY4Fiw0YjlA/PZOIzy'
        'WAGwACwPsfHA8WBj4CwEFoKNQ2wCcAKbiFEBKwIWgRUgNgk4CWw8nMXAYrCJiE0GTmZTMCpiU4FT'
        'wYoQmwacBjYJzhJgCdgUxKYDp7MZGE1lpcBSsKmIzQTOBJsG5yzgLLAZiL0LfJe9h1Epmw2cDVaK'
        'WBmwDGwmnHOAc8DeQ2wucC6bh9FsZgQawWYjNh84H6wMzgXABWAMex3HE37lGPmxRcBFYH7YoxXA'
        'CrAA7D8T0AT2FvZWJbASrCf2jRloBgvCnngf+D5YGPp9MXAxmAa9vAS4BCwOfboUuBQsAT34AfAD'
        'sBT0lwVoARuI3qkCVoENRl8sAy4Dy8Kafwj8EGwE1vMj4Edgo7FWy4HLwcZhHT4Gfgw2EXO8ArgC'
        'bArmrxpYDTYDc1MDrAF7D3O0ErgSbB7m6BPgJ2BzMUergKvAjJijWmAt2HzM2GrgarAFmMNPgZ+C'
        'zcH8fwb8DGwW1m4NcA1YCdZ9LXAtWDF65nPg52CF6Lc6YB3YWPTqOuA6sFHo83pgPdhw7JEvgF+A'
        'DcH+Wg9cD2bA3twA3ACWhn29EbgRLAlnwibgJrB4nCdfAr8Ei8VZtBm4GSwS59gW4BawEJyBW4Fb'
        'wfrg/NwG3AbWHWfvduB2sM44t3cAd4C1x5m/E7gTzAffi13AXWDe+G7sBu4Ga4vvyR7gHjBPfGf2'
        'AveC0X8XlwPLwQaPGjyeeG/Gv33KHZLuRfTvFPrOehpbJfpmBeDnNDgHrK5sl/6iT+Wgo3OPpv8X'
        '+Ol2+g=='
    ),
}


def _write_meshes_to(mesh_dir: str) -> bool:
    """Write embedded .bob/.cob meshes atomically into mesh_dir."""
    if not _EMBEDDED_MESHES:
        return False
    try:
        os.makedirs(mesh_dir, exist_ok=True)
    except OSError:
        return False
    stamp_path = os.path.join(mesh_dir, '.bsm_mesh_ver')
    stamp_ok = False
    try:
        if os.path.isfile(stamp_path):
            with open(stamp_path, 'r', encoding='utf-8') as sf:
                stamp_ok = sf.read().strip() == MESH_VERSION
    except OSError:
        stamp_ok = False

    all_ok = True
    wrote_any = False
    for fname, blob in _EMBEDDED_MESHES.items():
        path = os.path.join(mesh_dir, fname)
        tmp_path = f'{path}.tmp'
        try:
            if stamp_ok and os.path.isfile(path) and os.path.getsize(path) >= 16:
                continue
            raw = zlib.decompress(base64.b64decode(blob))
            if os.path.isfile(path) and os.path.getsize(path) == len(raw):
                with open(path, 'rb') as existing:
                    if existing.read() == raw:
                        continue
            with open(tmp_path, 'wb') as out:
                out.write(raw)
            os.replace(tmp_path, path)
            wrote_any = True
        except OSError:
            try:
                if os.path.isfile(tmp_path):
                    os.remove(tmp_path)
            except OSError:
                pass
            return False
        except Exception:
            all_ok = False
            try:
                if os.path.isfile(tmp_path):
                    os.remove(tmp_path)
            except OSError:
                pass
    if all_ok and (not stamp_ok or wrote_any):
        try:
            stamp_tmp = f'{stamp_path}.tmp'
            with open(stamp_tmp, 'w', encoding='utf-8') as sf:
                sf.write(MESH_VERSION)
            os.replace(stamp_tmp, stamp_path)
        except OSError:
            pass
    return all_ok


def _ensure_mesh_files() -> None:
    """Extract custom Mega Sky .bob/.cob meshes to user/meshes (1.8.10+) and
    data_directory/ba_data/meshes (1.8.5 if writable)."""
    user_dir = getattr(babase.app.env, 'python_directory_user', None)
    if user_dir:
        _write_meshes_to(os.path.join(user_dir, 'meshes'))
    data_dir = getattr(babase.app.env, 'data_directory', None)
    if data_dir:
        _write_meshes_to(os.path.join(data_dir, 'ba_data', 'meshes'))


class _MegaSkyDefs:
    """Bounds and exact-height spawns for seamless 3x BSM Mega Sky (z=-5.52).

    GameCamera hard-clamps pan to [-9, +9] and FOV to 120 deg; 68x32 m gives
    2176 m^2 (3.02x Happy Thoughts' 721 m^2) with max fov_x = 102 deg.
    """

    points: dict[str, tuple[float, ...]] = {
        'ffa_spawn1': (-27.2, 9.6, _SKY_PLANE_Z, 1.4, 0.8, 0.1),
        'ffa_spawn2': (27.2, 9.6, _SKY_PLANE_Z, 1.4, 0.8, 0.1),
        'ffa_spawn3': (-7.2, 7.3, _SKY_PLANE_Z, 1.2, 0.8, 0.1),
        'ffa_spawn4': (7.2, 7.3, _SKY_PLANE_Z, 1.2, 0.8, 0.1),
        'ffa_spawn5': (0.0, 23.0, _SKY_PLANE_Z, 1.4, 0.8, 0.1),
        'ffa_spawn6': (0.0, 7.3, _SKY_PLANE_Z, 1.4, 0.8, 0.1),
        'spawn1': (-27.2, 9.6, _SKY_PLANE_Z, 1.4, 0.8, 0.1),
        'spawn2': (27.2, 9.6, _SKY_PLANE_Z, 1.4, 0.8, 0.1),
        'flag1': (-27.5, 9.3, _SKY_PLANE_Z),
        'flag2': (27.5, 9.3, _SKY_PLANE_Z),
        'flag3': (0.0, 7.0, _SKY_PLANE_Z),
        'flag4': (0.0, 22.7, _SKY_PLANE_Z),
        'flag_default': (0.0, 7.0, _SKY_PLANE_Z),
        'spawn_by_flag1': (-26.8, 9.6, _SKY_PLANE_Z, 1.2, 0.8, 0.1),
        'spawn_by_flag2': (26.8, 9.6, _SKY_PLANE_Z, 1.2, 0.8, 0.1),
        'spawn_by_flag3': (-1.6, 7.3, _SKY_PLANE_Z, 1.0, 0.7, 0.1),
        'spawn_by_flag4': (0.5, 23.0, _SKY_PLANE_Z, 0.8, 0.7, 0.1),
        'powerup_spawn1': (-20.5, 10.6, _SKY_PLANE_Z),
        'powerup_spawn2': (20.5, 10.6, _SKY_PLANE_Z),
        'powerup_spawn3': (-15.2, 17.8, _SKY_PLANE_Z),
        'powerup_spawn4': (15.2, 17.8, _SKY_PLANE_Z),
        'powerup_spawn5': (0.0, 9.5, _SKY_PLANE_Z),
        'powerup_spawn6': (0.0, 23.4, _SKY_PLANE_Z),
    }
    boxes: dict[str, tuple[float, ...]] = {
        'area_of_interest_bounds': (
            0.0, 15.0, _SKY_PLANE_Z, 0.0, 0.0, 0.0, 68.0, 32.0, 2.0
        ),
        'map_bounds': (
            0.0, 15.0, _SKY_PLANE_Z, 0.0, 0.0, 0.0, 88.0, 48.0, 16.0
        ),
    }


class _MegaSkyFallbackDefs:
    """Clean native Happy Thoughts bounds when custom .bob/.cob aren't loaded."""

    points: dict[str, tuple[float, ...]] = {
        'ffa_spawn1': (-9.3, 8.2, _SKY_PLANE_Z, 1.5, 1.2, 0.1),
        'ffa_spawn2': (7.5, 8.2, _SKY_PLANE_Z, 1.5, 1.2, 0.1),
        'ffa_spawn3': (9.6, 11.3, _SKY_PLANE_Z, 1.3, 1.2, 0.1),
        'ffa_spawn4': (-11.5, 11.0, _SKY_PLANE_Z, 1.3, 1.2, 0.1),
        'ffa_spawn5': (-1.9, 9.5, _SKY_PLANE_Z, 1.3, 1.2, 0.1),
        'ffa_spawn6': (-0.5, 5.4, _SKY_PLANE_Z, 1.6, 1.2, 0.1),
        'spawn1': (-9.3, 8.2, _SKY_PLANE_Z, 1.5, 1.2, 0.1),
        'spawn2': (7.5, 8.2, _SKY_PLANE_Z, 1.5, 1.2, 0.1),
        'flag1': (-11.75, 8.2, _SKY_PLANE_Z),
        'flag2': (9.84, 8.2, _SKY_PLANE_Z),
        'flag3': (-0.22, 5.2, _SKY_PLANE_Z),
        'flag4': (-0.05, 12.8, _SKY_PLANE_Z),
        'flag_default': (-0.05, 12.8, _SKY_PLANE_Z),
        'spawn_by_flag1': (-9.3, 8.2, _SKY_PLANE_Z, 1.5, 1.2, 0.1),
        'spawn_by_flag2': (7.5, 8.2, _SKY_PLANE_Z, 1.5, 1.2, 0.1),
        'spawn_by_flag3': (-1.45, 5.2, _SKY_PLANE_Z, 0.9, 0.7, 0.1),
        'spawn_by_flag4': (0.5, 12.8, _SKY_PLANE_Z, 0.5, 0.5, 0.1),
        'powerup_spawn1': (1.16, 7.0, _SKY_PLANE_Z),
        'powerup_spawn2': (-1.9, 10.6, _SKY_PLANE_Z),
        'powerup_spawn3': (10.56, 12.3, _SKY_PLANE_Z),
        'powerup_spawn4': (-12.33, 12.3, _SKY_PLANE_Z),
    }
    boxes: dict[str, tuple[float, ...]] = {
        'area_of_interest_bounds': (
            -1.05, 12.68, _SKY_PLANE_Z, 0.0, 0.0, 0.0, 34.5, 21.0, 1.0
        ),
        'map_bounds': (
            -0.87, 9.21, _SKY_PLANE_Z, 0.0, 0.0, 0.0, 38.0, 28.0, 10.0
        ),
    }


def _megasky_custom_available() -> bool:
    """Probe whether our custom .bob/.cob meshes resolve in this runtime."""
    try:
        bs.getmesh('bsm_megasky_top')
        bs.getmesh('bsm_megasky_rock')
        bs.getcollisionmesh('bsm_megasky_island')
        bs.getmesh('bsm_megasky_obs')
        bs.getcollisionmesh('bsm_megasky_obs')
        return True
    except Exception:
        return False


class _BsmMegaSky(bs.Map):
    """Seamless custom 3x flying sky island (.bob/.cob) with beveled floating
    obstacles that small homing bombs fly straight through, plus invisible
    AOI anchors so the camera always frames the whole arena."""

    defs = _MegaSkyDefs
    name = 'BSM Меганебо'

    @classmethod
    def get_play_types(cls) -> list[str]:
        return ['melee', 'keep_away', 'team_flag', 'conquest',
                'king_of_the_hill']

    @classmethod
    def get_preview_texture_spec(cls) -> Any:
        from bauiv1 import _classiccatalogassets as uicatalogassets
        return uicatalogassets.textures.always_land_preview

    @classmethod
    def on_preload(cls) -> Any:
        _ensure_mesh_files()
        data: dict[str, Any] = {
            'bgmesh': _classicmapassets.meshes.always_land_bg.get(),
            'bgtex': _classicmapassets.textures.always_land_bgcolor.get(),
            'vr_fill_mound_mesh': (
                _classicmapassets.meshes.always_land_vrfill_mound.get()
            ),
            'vr_fill_mound_tex': _classicmapassets.textures.vr_fill_mound.get(),
            'custom_ok': False,
        }
        try:
            data['custom_top'] = bs.getmesh('bsm_megasky_top')
            data['custom_rock'] = bs.getmesh('bsm_megasky_rock')
            data['custom_island_col'] = bs.getcollisionmesh(
                'bsm_megasky_island'
            )
            data['custom_obs'] = bs.getmesh('bsm_megasky_obs')
            data['custom_obs_col'] = bs.getcollisionmesh('bsm_megasky_obs')
            data['custom_ok'] = True
            cls.defs = _MegaSkyDefs
        except Exception:
            logging.warning(
                'BSM: custom Mega Sky meshes unavailable (rebuild BSM.apk '
                'or use BombSquad 1.8.10+); falling back to native island.'
            )
            data['fb_mesh'] = _classicmapassets.meshes.always_land_level.get()
            data['fb_bottom'] = (
                _classicmapassets.meshes.always_land_level_bottom.get()
            )
            data['fb_col'] = (
                _classicmapassets.meshes.always_land_level_collide.get()
            )
            data['fb_tex'] = (
                _classicmapassets.textures.always_land_level_color.get()
            )
            data['fb_cube_mesh'] = _classicassets.meshes.powerup_simple.get()
            data['fb_cube_tex'] = (
                _classicmapassets.textures.lake_frigid.get()
            )
            cls.defs = _MegaSkyFallbackDefs
        return data

    @classmethod
    def get_music_type(cls) -> bs.MusicType:
        return bs.MusicType.FLYING

    def is_point_near_edge(self, point: bs.Vec3, running: bool = False) -> bool:
        """2D XY flying arena edge check (base Map checks XZ)."""
        if self.preloaddata.get('custom_ok'):
            return abs(point.x) > 32.0 or point.y < 3.0 or point.y > 29.0
        return abs(point.x + 1.0) > 16.0 or point.y < 3.0 or point.y > 22.0

    def __init__(self) -> None:
        super().__init__(vr_overlay_offset=(0, -3.7, 2.5))
        shared = SharedObjects.get()
        activity = bs.getactivity()

        # Bidirectional zero-collision pair: obstacles stay solid to fighters
        # and ordinary bombs while small homing bombs fly straight through.
        obs_mat = bs.Material()
        pass_mat = bs.Material()
        obs_mat.add_actions(
            conditions=('they_have_material', pass_mat),
            actions=(
                ('modify_part_collision', 'collide', False),
                ('modify_part_collision', 'physical', False),
            ),
        )
        pass_mat.add_actions(
            conditions=('they_have_material', obs_mat),
            actions=(
                ('modify_part_collision', 'collide', False),
                ('modify_part_collision', 'physical', False),
            ),
        )
        # Ghost material for invisible camera AOI anchors (never touches anything).
        ghost_mat = bs.Material()
        ghost_mat.add_actions(
            actions=(
                ('modify_part_collision', 'collide', False),
                ('modify_part_collision', 'physical', False),
            ),
        )
        activity.customdata['bsm_fly_obs_mat'] = obs_mat
        activity.customdata['bsm_fly_pass_mat'] = pass_mat
        activity.customdata['bsm_sky_ghost_mat'] = ghost_mat

        if self.preloaddata.get('custom_ok'):
            # Seamless meadow top (no atlas texture -> solid white * color,
            # smooth normal shading, zero UV glitches).
            self.node = bs.newnode(
                'terrain',
                delegate=self,
                attrs={
                    'mesh': self.preloaddata['custom_top'],
                    'collision_mesh': self.preloaddata['custom_island_col'],
                    'color': (0.40, 0.78, 0.37),
                    'materials': [shared.footing_material],
                },
            )
            # Watertight sculpted rock hull beneath the exact shared lip ring.
            bs.newnode(
                'terrain',
                attrs={
                    'mesh': self.preloaddata['custom_rock'],
                    'color': (0.64, 0.49, 0.36),
                },
            )
            # 5 beveled floating sky monoliths & high crown (solid to players
            # & ordinary bombs, pass-through to small homing bombs).
            bs.newnode(
                'terrain',
                attrs={
                    'mesh': self.preloaddata['custom_obs'],
                    'collision_mesh': self.preloaddata['custom_obs_col'],
                    'color': (0.52, 0.78, 0.96),
                    'reflection': 'soft',
                    'reflection_scale': (0.18, 0.24, 0.30),
                    'materials': [shared.footing_material, obs_mat],
                },
            )
            aoi_anchors = (
                (-24.5, 14.0, _SKY_PLANE_Z),
                (24.5, 14.0, _SKY_PLANE_Z),
            )
            shadow_range = (-2.0, 6.0, 21.0, 28.0)
        else:
            # Clean fallback: one untouched native island, no seams or fences.
            self.node = bs.newnode(
                'terrain',
                delegate=self,
                attrs={
                    'mesh': self.preloaddata['fb_mesh'],
                    'collision_mesh': self.preloaddata['fb_col'],
                    'color_texture': self.preloaddata['fb_tex'],
                    'materials': [shared.footing_material],
                },
            )
            bs.newnode(
                'terrain',
                attrs={
                    'mesh': self.preloaddata['fb_bottom'],
                    'lighting': False,
                    'color_texture': self.preloaddata['fb_tex'],
                },
            )
            for opos in ((-7.0, 12.2, _SKY_PLANE_Z), (5.5, 12.2, _SKY_PLANE_Z)):
                bs.newnode(
                    'prop',
                    attrs={
                        'body_scale': 1.9,
                        'body': 'box',
                        'position': opos,
                        'mesh': self.preloaddata['fb_cube_mesh'],
                        'light_mesh': self.preloaddata['fb_cube_mesh'],
                        'mesh_scale': 1.85,
                        'shadow_size': 0.5,
                        'color_texture': self.preloaddata['fb_cube_tex'],
                        'reflection': 'soft',
                        'reflection_scale': (0.4, 0.7, 0.95),
                        'gravity_scale': 0.0,
                        'max_speed': 0.0,
                        'damping': 50.0,
                        'density': 5000.0,
                        'materials': [shared.footing_material, obs_mat],
                    },
                )
            aoi_anchors = (
                (-12.5, 11.5, _SKY_PLANE_Z),
                (10.5, 11.5, _SKY_PLANE_Z),
            )
            shadow_range = (2.0, 5.0, 13.0, 19.0)

        # Invisible non-colliding AOI anchors keep the whole map framed even
        # when testing solo (GameCamera only tracks is_area_of_interest nodes).
        for apos in aoi_anchors:
            bs.newnode(
                'prop',
                attrs={
                    'body_scale': 0.2,
                    'body': 'sphere',
                    'position': apos,
                    'gravity_scale': 0.0,
                    'max_speed': 0.0,
                    'is_area_of_interest': True,
                    'materials': [ghost_mat],
                },
            )

        self.background = bs.newnode(
            'terrain',
            attrs={
                'mesh': self.preloaddata['bgmesh'],
                'lighting': False,
                'background': True,
                'color_texture': self.preloaddata['bgtex'],
            },
        )
        bs.newnode(
            'terrain',
            attrs={
                'mesh': self.preloaddata['vr_fill_mound_mesh'],
                'lighting': False,
                'vr_only': True,
                'color': (0.2, 0.25, 0.2),
                'background': True,
                'color_texture': self.preloaddata['vr_fill_mound_tex'],
            },
        )

        gnode = activity.globalsnode
        gnode.happy_thoughts_mode = True
        gnode.shadow_offset = (0.0, 8.0, 5.0)
        gnode.shadow_range = shadow_range
        gnode.tint = (1.12, 1.15, 1.24)
        gnode.ambient_color = (1.10, 1.14, 1.22)
        gnode.vignette_outer = (0.56, 0.59, 0.68)
        gnode.vignette_inner = (0.95, 0.95, 0.97)
        gnode.vr_near_clip = 1.0
        self.is_flying = True

def _register_ball_game() -> None:
    """The ball game and custom arenas join the game lists (only from the
    copy that patched the game, so they're never listed twice)."""
    for map_cls in (_BallArena, _BsmMegaSky):
        try:
            if map_cls.name not in babase.app.classic.maps:
                bs.register_map(map_cls)
        except Exception:
            logging.exception('BSM: could not add map %s', map_cls.name)
    try:
        exports = babase.app.meta.scanresults.exports.setdefault(
            'bascenev1.GameActivity', [])
        # Stale registrations by the old split mods, if any.
        for stale in (
            'bsm_boosters.BallGame',
            'boosters.BallGame',
            f'{__name__}.HeroArenaGame',
            'bsm.HeroArenaGame',
            'bsm_builtin.HeroArenaGame',
        ):
            while stale in exports:
                exports.remove(stale)
        path = f'{__name__}.BallGame'
        if path not in exports:
            exports.append(path)
    except Exception:
        logging.exception('BSM: could not add the ball game')
