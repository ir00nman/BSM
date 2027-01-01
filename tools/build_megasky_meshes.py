#!/usr/bin/env python3
"""Procedural generator & Ballistica .bob/.cob compiler for BSM Mega Sky.

Produces seamless, watertight, outward-wound 3D geometry strictly matching
Ballistica v1.8.5 ``tools/bacommontools/meshcompile.py``:
  - .bob: magic 45623, format 1 (kUV16N8Index16), <3f2H3h2x vertices, u16
    indices, and BOBX trailer (TAG_BOUNDS=1, TAG_UV_RANGE=2).
  - .cob: magic 13467 (kCobFileID2), f32 welded positions, u32 indices.

Outputs into <repo>/meshes/:
  - bsm_megasky_top.bob     (seamless meadow top + chamfered grass rim)
  - bsm_megasky_rock.bob    (sculpted tapered floating-island rock hull)
  - bsm_megasky_island.cob  (single unified collision mesh for the island)
  - bsm_megasky_obs.bob     (5 beveled floating sky monoliths / platforms)
  - bsm_megasky_obs.cob     (matching watertight collision mesh)
"""

from __future__ import annotations

import math
import struct
from pathlib import Path

BOB_FILE_ID = 45623
COB_FILE_ID = 13467
MESH_FORMAT_UV16_N8_INDEX16 = 1
_BOB_VERTEX_PACK = '<3f2H3h2x'
BOB_TRAILER_MAGIC = 0x58424F42  # 'BOBX' LE
BOB_TRAILER_TAG_BOUNDS = 1
BOB_TRAILER_TAG_UV_RANGE = 2

Z_CENTER = -5.52  # Exact Ballistica kHappyThoughtsZPlane.

Vec3 = tuple[float, float, float]
Tri = tuple[Vec3, Vec3, Vec3]


def _sub(a: Vec3, b: Vec3) -> Vec3:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _add(a: Vec3, b: Vec3) -> Vec3:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def _cross(a: Vec3, b: Vec3) -> Vec3:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _dot(a: Vec3, b: Vec3) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _norm(v: Vec3) -> Vec3:
    ln = math.sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2])
    if ln < 1e-12:
        return (0.0, 1.0, 0.0)
    return (v[0] / ln, v[1] / ln, v[2] / ln)


def _f32(val: float) -> float:
    return float(struct.unpack('<f', struct.pack('<f', val))[0])


def _f32_up(val: float) -> float:
    f32 = _f32(val)
    if f32 >= val:
        return f32
    bits = struct.unpack('<I', struct.pack('<f', f32))[0]
    return float(struct.unpack('<f', struct.pack('<I', bits + 1))[0])


def _round_half_away(val: float) -> int:
    return int(val + 0.5) if val >= 0 else -int(-val + 0.5)


def _ftou16(val: float) -> int:
    if val > 1.0:
        return 65535
    if val < 0.0:
        return 0
    return _round_half_away(65535.0 * val)


def _ftos16(val: float) -> int:
    return _round_half_away(32767.0 * max(-1.0, min(1.0, val)))


def _tri_normal(tri: Tri) -> Vec3:
    return _norm(_cross(_sub(tri[1], tri[0]), _sub(tri[2], tri[0])))


def _tri_area2(tri: Tri) -> float:
    c = _cross(_sub(tri[1], tri[0]), _sub(tri[2], tri[0]))
    return math.sqrt(c[0] * c[0] + c[1] * c[1] + c[2] * c[2])


def _signed_volume(tris: list[Tri]) -> float:
    vol = 0.0
    for a, b, c in tris:
        vol += _dot(a, _cross(b, c))
    return vol / 6.0


def _ensure_outward(tris: list[Tri]) -> list[Tri]:
    if _signed_volume(tris) < 0.0:
        return [(a, c, b) for a, b, c in tris]
    return tris


def _check_watertight(tris: list[Tri], label: str) -> None:
    def q(p: Vec3) -> tuple[int, int, int]:
        return (round(p[0] * 10000), round(p[1] * 10000), round(p[2] * 10000))

    edges: dict[tuple[tuple[int, int, int], tuple[int, int, int]], int] = {}
    for a, b, c in tris:
        qa, qb, qc = q(a), q(b), q(c)
        for u, v in ((qa, qb), (qb, qc), (qc, qa)):
            edges[(u, v)] = edges.get((u, v), 0) + 1
    bad = 0
    for (u, v), cnt in edges.items():
        if edges.get((v, u), 0) != cnt:
            bad += 1
    vol = _signed_volume(tris)
    if bad != 0 or vol <= 0.0:
        raise AssertionError(
            f'{label}: watertight check failed (unmatched_edges={bad}, vol={vol:.2f})'
        )
    print(f'  [OK] {label}: {len(tris)} tris, vol={vol:.1f} m^3, watertight')


def _pack_bob(
    tris: list[Tri],
    smooth_groups: bool = False,
    uv_bounds: tuple[float, float, float, float] | None = None,
) -> bytes:
    """Compile triangles into a Ballistica .bob binary (format 1, u16 idx)."""
    clean_tris = [t for t in tris if _tri_area2(t) > 1e-6]
    if uv_bounds is None:
        xs = [p[0] for t in clean_tris for p in t]
        ys = [p[1] for t in clean_tris for p in t]
        x0, x1 = min(xs), max(xs)
        y0, y1 = min(ys), max(ys)
    else:
        x0, x1, y0, y1 = uv_bounds
    dx = max(1e-5, x1 - x0)
    dy = max(1e-5, y1 - y0)

    # Optionally average vertex normals across identical positions for smooth shading.
    v_nrms: dict[tuple[int, int, int], list[float]] = {}
    if smooth_groups:
        for t in clean_tris:
            fn = _tri_normal(t)
            area = _tri_area2(t)
            for p in t:
                key = (round(p[0] * 10000), round(p[1] * 10000), round(p[2] * 10000))
                acc = v_nrms.setdefault(key, [0.0, 0.0, 0.0])
                acc[0] += fn[0] * area
                acc[1] += fn[1] * area
                acc[2] += fn[2] * area

    weld: dict[bytes, int] = {}
    verts: list[bytes] = []
    indices: list[int] = []
    for t in clean_tris:
        fn = _tri_normal(t)
        tri_idx: list[int] = []
        for p in t:
            if smooth_groups:
                key = (round(p[0] * 10000), round(p[1] * 10000), round(p[2] * 10000))
                nrm = _norm(tuple(v_nrms[key]))  # type: ignore[arg-type]
                if _dot(nrm, fn) < 0.25:
                    nrm = fn
            else:
                nrm = fn
            u = 0.02 + 0.96 * max(0.0, min(1.0, (p[0] - x0) / dx))
            v = 0.02 + 0.96 * max(0.0, min(1.0, (p[1] - y0) / dy))
            v_gl = _f32(1.0 - _f32(v))
            vbits = struct.pack(
                _BOB_VERTEX_PACK,
                _f32(p[0]),
                _f32(p[1]),
                _f32(p[2]),
                _ftou16(_f32(u)),
                _ftou16(v_gl),
                _ftos16(_f32(nrm[0])),
                _ftos16(_f32(nrm[1])),
                _ftos16(_f32(nrm[2])),
            )
            idx = weld.get(vbits)
            if idx is None:
                idx = len(verts)
                weld[vbits] = idx
                verts.append(vbits)
            tri_idx.append(idx)
        if tri_idx[0] != tri_idx[1] and tri_idx[1] != tri_idx[2] and tri_idx[0] != tri_idx[2]:
            indices.extend(tri_idx)

    if len(verts) > 0xFFFF:
        raise ValueError(f'Too many vertices for u16 bob: {len(verts)}')

    tri_count = len(indices) // 3
    out = bytearray()
    out += struct.pack('<IIII', BOB_FILE_ID, MESH_FORMAT_UV16_N8_INDEX16, len(verts), tri_count)
    out += b''.join(verts)
    out += struct.pack(f'<{len(indices)}H', *indices)

    # BOBX trailer (bounds + UV range).
    unpacked = [struct.unpack(_BOB_VERTEX_PACK, v) for v in verts]
    mins = [min(v[a] for v in unpacked) for a in range(3)]
    maxs = [max(v[a] for v in unpacked) for a in range(3)]
    ctr = [(mins[a] + maxs[a]) * 0.5 for a in range(3)]
    rad = _f32_up(
        max(
            math.sqrt(sum((v[a] - ctr[a]) ** 2 for a in range(3)))
            for v in unpacked
        )
    )
    us = [v[3] / 65535.0 for v in unpacked]
    vs = [v[4] / 65535.0 for v in unpacked]
    bounds_payload = struct.pack('<7f', *mins, *maxs, rad)
    uv_payload = struct.pack('<4f', min(us), min(vs), max(us), max(vs))
    out += struct.pack('<I', BOB_TRAILER_MAGIC)
    out += struct.pack('<II', BOB_TRAILER_TAG_BOUNDS, len(bounds_payload)) + bounds_payload
    out += struct.pack('<II', BOB_TRAILER_TAG_UV_RANGE, len(uv_payload)) + uv_payload
    return bytes(out)


def _pack_cob(tris: list[Tri]) -> bytes:
    """Compile triangles into a Ballistica kCobFileID2 (.cob) binary."""
    weld: dict[bytes, int] = {}
    positions: list[bytes] = []
    indices: list[int] = []
    for t in tris:
        if _tri_area2(t) <= 1e-6:
            continue
        tri_idx: list[int] = []
        for p in t:
            pbits = struct.pack('<fff', _f32(p[0]), _f32(p[1]), _f32(p[2]))
            idx = weld.get(pbits)
            if idx is None:
                idx = len(positions)
                weld[pbits] = idx
                positions.append(pbits)
            tri_idx.append(idx)
        if tri_idx[0] != tri_idx[1] and tri_idx[1] != tri_idx[2] and tri_idx[0] != tri_idx[2]:
            indices.extend(tri_idx)

    tri_count = len(indices) // 3
    out = bytearray()
    out += struct.pack('<III', COB_FILE_ID, len(positions), tri_count)
    out += b''.join(positions)
    out += struct.pack(f'<{len(indices)}I', *indices)
    return bytes(out)


# ----------------------------- Island Geometry -----------------------------

def _island_top_y(x: float) -> float:
    """Smooth symmetric amphitheater height profile (x in [-31, +31])."""
    ax = abs(x)
    if ax <= 10.5:
        return 6.0
    if ax <= 18.0:
        t = (ax - 10.5) / 7.5
        return 6.0 + 2.4 * (0.5 - 0.5 * math.cos(math.pi * t))
    if ax <= 29.2:
        return 8.4
    t = min(1.0, (ax - 29.2) / 1.8)
    return 8.4 - 0.65 * (t * t)


def _ring_point(x_frac: float, angle: float) -> tuple[float, float]:
    """Superellipse perimeter mapping in XZ (flat front/back, rounded ends)."""
    # Stretch smoothly toward a stadium-like floating island footprint.
    ca, sa = math.cos(angle), math.sin(angle)
    half_x = 31.0 * x_frac
    half_z = 3.15 * x_frac
    # Superellipse power n=0.62 softens corners while keeping wide flat lanes.
    px = math.copysign(abs(ca) ** 0.58, ca) * half_x
    pz = math.copysign(abs(sa) ** 0.72, sa) * half_z
    return (px, Z_CENTER + pz)


def build_island() -> tuple[list[Tri], list[Tri], list[Tri]]:
    """Return (top_tris, rock_tris, unified_collision_tris)."""
    n_seg = 48
    angles = [2.0 * math.pi * i / n_seg for i in range(n_seg)]

    # Build concentric top rings so the valley + smooth cosine ramps have zero
    # stretching and exact clean curvature along X.
    def _build_top_grid() -> tuple[list[Tri], list[Vec3]]:
        xs = [
            -31.0, -30.2, -29.2, -25.0, -20.5, -18.0, -16.2, -14.2,
            -12.3, -10.5, -5.2, 0.0, 5.2, 10.5, 12.3, 14.2,
            16.2, 18.0, 20.5, 25.0, 29.2, 30.2, 31.0,
        ]
        # Half-width in Z shrinks smoothly at the rounded tips for clean silhouette.
        def hz_at(x: float) -> float:
            ax = abs(x)
            if ax <= 24.5:
                return 3.05
            t = min(1.0, (ax - 24.5) / 6.5)
            return 3.05 * math.sqrt(max(0.14, 1.0 - 0.86 * t * t))

        nx = len(xs)
        nz = 5  # strips across Z
        grid: list[list[Vec3]] = []
        for x in xs:
            hz = hz_at(x)
            ty = _island_top_y(x)
            row: list[Vec3] = []
            for j in range(nz):
                frac = -1.0 + 2.0 * j / (nz - 1)
                z = Z_CENTER + frac * hz
                # Subtle front/back lip drop (0.10m) softens hard box edges.
                y = ty - (0.08 if abs(frac) > 0.99 else 0.0)
                row.append((x, y, z))
            grid.append(row)

        tris: list[Tri] = []
        for i in range(nx - 1):
            for j in range(nz - 1):
                a = grid[i][j]
                b = grid[i + 1][j]
                c = grid[i + 1][j + 1]
                d = grid[i][j + 1]
                # Outward normal +Y (since a->d is +Z, a->b is +X -> cross(+Z, +X)=+Y)
                tris.append((a, d, c))
                tris.append((a, c, b))

        # Ordered CCW perimeter loop (looking down from +Y: +X -> +Z -> -X -> -Z).
        rim: list[Vec3] = []
        for i in range(nx):
            rim.append(grid[i][0])
        for j in range(1, nz):
            rim.append(grid[nx - 1][j])
        for i in range(nx - 2, -1, -1):
            rim.append(grid[i][nz - 1])
        for j in range(nz - 2, 0, -1):
            rim.append(grid[0][j])
        return tris, rim

    top_flat_tris, rim0 = _build_top_grid()
    n_rim = len(rim0)

    def _keel_offset(x: float) -> float:
        # Three smooth sculptural rock roots: deep center + two wing keels.
        center = 6.2 * math.exp(-(x / 11.5) ** 2)
        wings = 3.8 * (
            math.exp(-((x + 21.5) / 8.2) ** 2)
            + math.exp(-((x - 21.5) / 8.2) ** 2)
        )
        return center + wings

    # Grass lip ring (0.55m skirt overhanging rock slightly for lush BombSquad style).
    lip_ring: list[Vec3] = []
    for p in rim0:
        dx = p[0] / 31.0
        dz = (p[2] - Z_CENTER) / 3.05
        lip_ring.append((p[0] + dx * 0.28, p[1] - 0.58, p[2] + dz * 0.22))

    # Build grass lip quads (part of bsm_megasky_top.bob).
    top_tris = list(top_flat_tris)
    for k in range(n_rim):
        kn = (k + 1) % n_rim
        a, b = rim0[k], rim0[kn]
        c, d = lip_ring[kn], lip_ring[k]
        # Verify outward direction: rim0->rim0_next winds CCW around +Y, so
        # (a, b, c) faces outward around the rim!
        top_tris.append((a, b, c))
        top_tris.append((a, c, d))

    # Build rock hull rings tapering smoothly from lip_ring -> mid1 -> mid2 -> keel_ring -> bottom spine.
    def _taper_ring(src: list[Vec3], s_x: float, s_z: float, drop_frac: float, jitter: float) -> list[Vec3]:
        out: list[Vec3] = []
        # Subtle deterministic symmetric stone undulation (100% L/R mirror).
        for idx, p in enumerate(src):
            nx = p[0] * s_x
            dz = (p[2] - Z_CENTER) * s_z
            depth = max(1.9, _keel_offset(nx))
            und = jitter * math.cos(abs(nx) * 0.42) * (1.0 if abs(dz) > 0.5 else 0.3)
            ny = p[1] - depth * drop_frac + und
            out.append((nx, ny, Z_CENTER + dz))
        return out

    # Step gently inward right under the grass lip for a crisp overhang shadow.
    under_lip: list[Vec3] = []
    for p in lip_ring:
        nx = p[0] * 0.985
        dz = (p[2] - Z_CENTER) * 0.91
        under_lip.append((nx, p[1] - 0.08, Z_CENTER + dz))

    r1 = _taper_ring(under_lip, 0.960, 0.84, 0.32, 0.08)
    r2 = _taper_ring(under_lip, 0.880, 0.62, 0.66, 0.10)
    r3 = _taper_ring(under_lip, 0.740, 0.34, 0.95, 0.06)

    rock_tris: list[Tri] = []
    rings = [lip_ring, under_lip, r1, r2, r3]
    for ri in range(len(rings) - 1):
        ra, rb = rings[ri], rings[ri + 1]
        for k in range(n_rim):
            kn = (k + 1) % n_rim
            rock_tris.append((ra[k], ra[kn], rb[kn]))
            rock_tris.append((ra[k], rb[kn], rb[k]))

    # Cap bottom ring cleanly around its centroid so the island is 100% watertight.
    cx = sum(p[0] for p in r3) / n_rim
    cy = min(p[1] for p in r3) - 0.45
    cz = Z_CENTER
    cap_pt: Vec3 = (cx, cy, cz)
    for k in range(n_rim):
        kn = (k + 1) % n_rim
        rock_tris.append((r3[k], r3[kn], cap_pt))

    # Build unified watertight collision mesh and check orientation.
    all_tris = _ensure_outward(top_tris + rock_tris)
    if _signed_volume(top_tris + rock_tris) < 0.0:
        top_tris = [(a, c, b) for a, b, c in top_tris]
        rock_tris = [(a, c, b) for a, b, c in rock_tris]

    _check_watertight(all_tris, 'bsm_megasky_island')
    return top_tris, rock_tris, all_tris


# -------------------------- Beveled Sky Obstacles --------------------------

def _build_beveled_prism(
    cx: float,
    cy: float,
    cz: float,
    w: float,
    h: float,
    d: float,
    bevel_xy: float = 0.38,
    bevel_z: float = 0.32,
) -> list[Tri]:
    """Closed, watertight chamfered rectangular sky stone centered at (cx, cy, cz)."""
    hw, hh, hd = w * 0.5, h * 0.5, d * 0.5
    bx = min(bevel_xy, hw * 0.45)
    by = min(bevel_xy, hh * 0.45)
    bz = min(bevel_z, hd * 0.45)

    # 8-vertex rounded-corner octagon profile in XY, extruded along Z with
    # chamfered front/back caps (4 Z slices: -hd, -hd+bz, +hd-bz, +hd).
    def _oct(sx: float, sy: float) -> list[tuple[float, float]]:
        return [
            (sx - bx, sy),
            (-sx + bx, sy),
            (-sx, sy - by),
            (-sx, -sy + by),
            (-sx + bx, -sy),
            (sx - bx, -sy),
            (sx, -sy + by),
            (sx, sy - by),
        ]

    # CCW in XY when looking from +Z toward -Z.
    slices = [
        (cz - hd, 0.90, 0.88),
        (cz - hd + bz, 1.00, 1.00),
        (cz + hd - bz, 1.00, 1.00),
        (cz + hd, 0.90, 0.88),
    ]
    rings: list[list[Vec3]] = []
    for z, rx, ry in slices:
        prof = _oct(hw * rx, hh * ry)
        rings.append([(cx + px, cy + py, z) for px, py in prof])

    n = len(rings[0])
    tris: list[Tri] = []
    for si in range(len(rings) - 1):
        ra, rb = rings[si], rings[si + 1]
        for k in range(n):
            kn = (k + 1) % n
            # Check normal: along CCW XY (ra[k]->ra[kn]), toward +Z (ra[k]->rb[k])
            # cross(ra_next - ra, rb - ra) points outward!
            tris.append((ra[k], ra[kn], rb[kn]))
            tris.append((ra[k], rb[kn], rb[k]))

    # Back cap (-Z) and front cap (+Z).
    back_c: Vec3 = (cx, cy, cz - hd)
    front_c: Vec3 = (cx, cy, cz + hd)
    for k in range(n):
        kn = (k + 1) % n
        tris.append((rings[0][kn], rings[0][k], back_c))
        tris.append((rings[-1][k], rings[-1][kn], front_c))

    return _ensure_outward(tris)


def build_obstacles() -> list[Tri]:
    """5 clean sculpted floating sky monoliths & platforms (no walls/fences)."""
    specs = [
        # (name, cx, cy, width, height, depth)
        ('crown', 0.0, 20.8, 12.0, 1.8, 3.8),       # High central perch
        ('deck_l', -15.2, 15.6, 7.8, 1.5, 3.8),     # Mid-left sky deck
        ('deck_r', 15.2, 15.6, 7.8, 1.5, 3.8),      # Mid-right sky deck
        ('monolith_l', -23.8, 14.8, 2.4, 4.6, 3.8), # Compact left cover pillar
        ('monolith_r', 23.8, 14.8, 2.4, 4.6, 3.8),  # Compact right cover pillar
    ]
    tris: list[Tri] = []
    for name, cx, cy, w, h, d in specs:
        part = _build_beveled_prism(cx, cy, Z_CENTER, w, h, d)
        _check_watertight(part, f'obs_{name}')
        tris.extend(part)
    return tris


def main() -> None:
    repo = Path(__file__).resolve().parent.parent
    out_dir = repo / 'meshes'
    out_dir.mkdir(parents=True, exist_ok=True)

    print('Building BSM Mega Sky meshes...')
    top_tris, rock_tris, island_col_tris = build_island()
    obs_tris = build_obstacles()

    uv_island = (-32.0, 32.0, -3.0, 10.0)
    uv_obs = (-27.0, 27.0, 10.0, 23.0)

    files = {
        'bsm_megasky_top.bob': _pack_bob(top_tris, smooth_groups=True, uv_bounds=uv_island),
        'bsm_megasky_rock.bob': _pack_bob(rock_tris, smooth_groups=False, uv_bounds=uv_island),
        'bsm_megasky_island.cob': _pack_cob(island_col_tris),
        'bsm_megasky_obs.bob': _pack_bob(obs_tris, smooth_groups=False, uv_bounds=uv_obs),
        'bsm_megasky_obs.cob': _pack_cob(obs_tris),
    }

    total = 0
    for fname, data in files.items():
        path = out_dir / fname
        path.write_bytes(data)
        total += len(data)
        print(f'  wrote {fname:26s} {len(data):7d} B')
    print(f'Total raw mesh assets: {total:,} B')


if __name__ == '__main__':
    main()
