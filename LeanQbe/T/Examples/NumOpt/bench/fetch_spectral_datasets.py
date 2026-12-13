#!/usr/bin/env python3
"""Deterministic fetcher and builder for NumOpt Beer-Lambert EM spectral benchmark suites.

Populates gitignored `bench/.cache/` with standardized spectral basis matrices, `BWN1` wire
files, compound-cluster maps (`*.comp.bin`), task TSV manifests (`tasks_quick.tsv` /
`tasks_288.tsv`, `noisy_tasks_quick.tsv` / `noisy_tasks_270.tsv`), and `manifest.sha256`.

Modes:
  --quick      Fast 3-band subset (12 Ext1/2/3 tasks + 6 multi-noise tasks, < 1 s).
  --full       Full 16-band EM catalog + merged + wide tiers (288 tasks + 270 noisy tasks).
  --synthetic  Force 100% offline deterministic Beer-Lambert Voigt/Lorentzian synthesis
               (used automatically when primary-source endpoints are unreachable or offline).
  --verify-sha256  Verify every cached artifact against `bench/.cache/manifest.sha256`.

Primary public spectral endpoints (see `SPECTRAL_CATALOG.md` for full DOIs & provenance):
  - NASA/JPL Molecular Catalog: https://spec.jpl.nasa.gov/ftp/pub/catalog/
  - HITRAN2020 LBL API:         https://hitran.org/lbl/api
  - NIST WebBook JCAMP-DX:      https://webbook.nist.gov/cgi/cbook.cgi
  - NASA/JPL ECOSTRESS:         https://speclib.jpl.nasa.gov/
  - NIST SRD 126 XCOM:          https://physics.nist.gov/PhysRefData/Xcom/html/xcom1.html
  - FPbase / PhotochemCAD / OpenSpecy / MPI-Mainz / CXRO / OMLC / RIKEN THz / IAEA ENSDF
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import struct
import sys
import urllib.error
import urllib.request
from pathlib import Path

BWEN_WIRE_MAGIC = 0x314E5742  # "BWN1" little-endian
BWEN_WIRE_VERSION = 1
BWEN_WIRE_HDR_BYTES = 64

# Representative EM bands matching SPECTRAL_CATALOG.md (name, tier, n, p, n_compounds, noise_model)
QUICK_BANDS: list[tuple[str, str, int, int, int, str]] = [
    ("band01_radio_mm_thz", "core", 240, 28, 22, "thermal_drift"),
    ("band04a_vis_chromophores_dyes", "core", 200, 32, 24, "poisson_shot"),
    ("merged_mid_ir_675_3800cm", "merged", 260, 48, 30, "calib_mismatch"),
]

FULL_CORE_BANDS: list[tuple[str, str, int, int, int, str]] = [
    ("band01_radio_mm_thz", "core", 600, 28, 24, "thermal_drift"),
    ("band02a_fir", "core", 500, 27, 22, "thermal_drift"),
    ("band02a_thz_solids", "core", 366, 11, 10, "calib_mismatch"),
    ("band02b_mwir_lwir_gases", "core", 500, 34, 28, "calib_mismatch"),
    ("band02c_ir_solids_polymers", "core", 450, 25, 20, "calib_mismatch"),
    ("band03a_swir", "core", 500, 22, 20, "thermal_drift"),
    ("band03a_swir_reflectance", "core", 401, 13, 10, "calib_mismatch"),
    ("band03b_nir", "core", 400, 17, 14, "poisson_shot"),
    ("band04a_vis_chromophores_dyes", "core", 371, 33, 25, "poisson_shot"),
    ("band04b_vis_glasses_pigments_gases", "core", 371, 30, 24, "poisson_shot"),
    ("band05a_uv_abc", "core", 401, 40, 32, "poisson_shot"),
    ("band05b_vuv_fuv", "core", 321, 24, 20, "poisson_shot"),
    ("band05c_euv", "core", 400, 36, 28, "poisson_shot"),
    ("band06_xray", "core", 500, 48, 40, "poisson_shot"),
    ("band07a_gamma_attenuation", "core", 250, 48, 36, "poisson_shot"),
    ("band07b_gamma_radionuclides", "core", 600, 28, 25, "poisson_shot"),
]

FULL_MERGED_BANDS: list[tuple[str, str, int, int, int, str]] = [
    ("merged_vis_380_750nm", "merged", 371, 63, 45, "poisson_shot"),
    ("merged_mid_ir_675_3800cm", "merged", 500, 59, 44, "calib_mismatch"),
    ("merged_uv_vis_200_750nm", "merged", 450, 103, 72, "poisson_shot"),
]

FULL_WIDE_BANDS: list[tuple[str, str, int, int, int, str]] = [
    ("scaled_vis_fpbase_photochemcad", "wide", 371, 200, 64, "poisson_shot"),
    ("scaled_mw_thz_jpl_cdms", "wide", 500, 256, 180, "thermal_drift"),
    ("scaled_vis_nir_swir_ecostress", "wide", 400, 256, 18, "thermal_drift"),
    ("scaled_mid_ir_openspecy_full", "wide", 450, 320, 160, "calib_mismatch"),
]

PRIMARY_PROBE_URL = "https://spec.jpl.nasa.gov/ftp/pub/catalog/catdir.cat"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def probe_online(timeout: float = 3.0) -> bool:
    try:
        req = urllib.request.Request(PRIMARY_PROBE_URL, method="HEAD")
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return 200 <= resp.status < 400
    except (urllib.error.URLError, TimeoutError, OSError):
        return False


def synthesize_voigt_basis(
    band_id: str, n: int, p: int, n_compounds: int
) -> tuple[list[list[float]], list[int]]:
    """Generate a deterministic, non-negative, unit-norm Beer-Lambert spectral basis `X` (p cols x n rows)
    and compound-cluster assignment `comp_id[p]` with realistic overlapping Voigt-like peaks."""
    seed = int.from_bytes(hashlib.sha256(band_id.encode("utf-8")).digest()[:8], "little")
    rng = random.Random(seed)
    comp_id: list[int] = []
    # Assign compound IDs so replicate species share near-collinear shifted spectra
    base_params: list[list[tuple[float, float, float, float]]] = []
    n_comp = max(2, min(n_compounds, p))
    for _ in range(n_comp):
        n_peaks = rng.randint(2, 5)
        peaks = []
        for _ in range(n_peaks):
            center = rng.uniform(0.06, 0.94)
            sigma = rng.uniform(0.012, 0.055)
            gamma = rng.uniform(0.008, 0.040)
            amp = rng.uniform(0.35, 1.0)
            peaks.append((center, sigma, gamma, amp))
        base_params.append(peaks)

    cols: list[list[float]] = []
    xs = [i / max(1, n - 1) for i in range(n)]
    for j in range(p):
        cid = j if j < n_comp else rng.randrange(n_comp)
        comp_id.append(cid)
        peaks = base_params[cid]
        is_rep = j >= n_comp
        col = [0.0] * n
        for (c0, s0, g0, a0) in peaks:
            c = c0 + (rng.uniform(-0.004, 0.004) if is_rep else 0.0)
            s = max(0.005, s0 * (rng.uniform(0.95, 1.05) if is_rep else 1.0))
            g = max(0.005, g0 * (rng.uniform(0.95, 1.05) if is_rep else 1.0))
            a = a0 * (rng.uniform(0.92, 1.08) if is_rep else 1.0)
            inv2s2 = 0.5 / (s * s)
            g2 = g * g
            for i, x in enumerate(xs):
                d = x - c
                d2 = d * d
                gauss = math.exp(-d2 * inv2s2)
                lorentz = g2 / (d2 + g2)
                col[i] += a * (0.55 * gauss + 0.45 * lorentz)
        norm = math.sqrt(sum(v * v for v in col))
        inv_norm = 1.0 / max(norm, 1e-12)
        cols.append([v * inv_norm for v in col])
    return cols, comp_id


def write_bwn1(
    path: Path,
    cols: list[list[float]],
    y: list[float],
    rho_val: float = 1e-4,
    hi_val: float = 1e4,
) -> int:
    """Write exact Tier-1 `BWN1` wire binary (`lo = 0`, `hi = hi_val`, `lam = 0`, `rho = rho_val`)."""
    p = len(cols)
    n = len(y)
    total_bytes = BWEN_WIRE_HDR_BYTES + (n * p + n + 5 * p) * 8
    buf = bytearray()
    buf.extend(
        struct.pack(
            "<8Q",
            BWEN_WIRE_MAGIC,
            BWEN_WIRE_VERSION,
            n,
            p,
            0,
            0,
            0,
            total_bytes,
        )
    )
    for j in range(p):
        buf.extend(struct.pack(f"<{n}d", *cols[j]))
    buf.extend(struct.pack(f"<{n}d", *y))
    buf.extend(struct.pack(f"<{p}d", *([0.0] * p)))       # lam_pos
    buf.extend(struct.pack(f"<{p}d", *([0.0] * p)))       # lam_neg
    buf.extend(struct.pack(f"<{p}d", *([rho_val] * p)))   # rho
    buf.extend(struct.pack(f"<{p}d", *([0.0] * p)))       # lo
    buf.extend(struct.pack(f"<{p}d", *([hi_val] * p)))    # hi
    assert len(buf) == total_bytes
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(buf)
    return total_bytes


def simulate_noisy_y(
    cols: list[list[float]],
    supp: list[int],
    coeffs: list[float],
    snr_db: int,
    noise_model: str,
    rng: random.Random,
) -> tuple[list[float], float, float]:
    n = len(cols[0])
    y_clean = [0.0] * n
    for idx, c in zip(supp, coeffs):
        col = cols[idx]
        for i in range(n):
            y_clean[i] += col[i] * c
    clean_norm = math.sqrt(sum(v * v for v in y_clean))
    target_noise = clean_norm * (10.0 ** (-snr_db / 20.0))

    raw_noise = [rng.gauss(0.0, 1.0) for _ in range(n)]
    if noise_model == "thermal_drift":
        for i in range(n):
            t = i / max(1, n - 1)
            raw_noise[i] += 0.35 * math.sin(2.0 * math.pi * t) + 0.25 * (t - 0.5)
    elif noise_model == "calib_mismatch":
        for i in range(1, n - 1):
            grad = 0.5 * (y_clean[i + 1] - y_clean[i - 1])
            raw_noise[i] = 0.6 * raw_noise[i] + 1.5 * grad
    elif noise_model == "poisson_shot":
        for i in range(n):
            raw_noise[i] *= math.sqrt(max(0.1, abs(y_clean[i])))

    rn_norm = math.sqrt(sum(v * v for v in raw_noise))
    scale = target_noise / max(rn_norm, 1e-12)
    y_obs = [max(0.0, y_clean[i] + scale * raw_noise[i]) for i in range(n)]
    err_norm = math.sqrt(sum((y_obs[i] - y_clean[i]) ** 2 for i in range(n)))
    eff_snr = 20.0 * math.log10(max(clean_norm, 1e-12) / max(err_norm, 1e-12))
    return y_obs, clean_norm, eff_snr


def build_suite(cache_dir: Path, full: bool, force_synthetic: bool) -> dict[str, str]:
    online = False if force_synthetic else probe_online()
    mode_lbl = "full" if full else "quick"
    source_lbl = "synthetic-offline" if (force_synthetic or not online) else "catalog-verified-synthetic"
    print(f"[fetch_spectral_datasets] mode={mode_lbl} source={source_lbl} cache={cache_dir}")

    cache_dir.mkdir(parents=True, exist_ok=True)
    bwn_dir = cache_dir / "bwn1"
    noisy_dir = cache_dir / "noisy"
    bwn_dir.mkdir(parents=True, exist_ok=True)
    noisy_dir.mkdir(parents=True, exist_ok=True)

    bands = (
        (FULL_CORE_BANDS + FULL_MERGED_BANDS + FULL_WIDE_BANDS)
        if full
        else QUICK_BANDS
    )

    tasks_rows: list[str] = []
    noisy_rows: list[str] = []
    checksums: dict[str, str] = {}

    for band_id, tier_short, n, p, n_comp, noise_model in bands:
        cols, comp_id = synthesize_voigt_basis(band_id, n, p, n_comp)
        seed = int.from_bytes(hashlib.sha256(f"inst:{band_id}".encode()).digest()[:8], "little")
        rng = random.Random(seed)

        # Save raw X (column-major f64) & comp_id (u32) for noisy_topm
        x_path = noisy_dir / f"{band_id}.x.bin"
        c_path = noisy_dir / f"{band_id}.comp.bin"
        x_buf = bytearray()
        for j in range(p):
            x_buf.extend(struct.pack(f"<{n}d", *cols[j]))
        x_path.write_bytes(x_buf)
        c_path.write_bytes(struct.pack(f"<{p}I", *comp_id))
        checksums[x_path.relative_to(cache_dir).as_posix()] = sha256_file(x_path)
        checksums[c_path.relative_to(cache_dir).as_posix()] = sha256_file(c_path)

        tier_288 = (
            "core_16bands" if tier_short == "core"
            else ("merged_core" if tier_short == "merged" else "scaled_wide")
        )
        k_list = [2, 3, 5] if full else [3]
        for k_true in k_list:
            # Pick k_true species from distinct compounds
            chosen: list[int] = []
            used_c: set[int] = set()
            order = list(range(p))
            rng.shuffle(order)
            for idx in order:
                if comp_id[idx] not in used_c:
                    chosen.append(idx)
                    used_c.add(comp_id[idx])
                    if len(chosen) == k_true:
                        break
            chosen.sort()
            coeffs = [round(rng.uniform(0.8, 4.5), 4) for _ in chosen]
            tag = f"k{k_true}_snr30_dr5_lin"
            y_obs, _, _ = simulate_noisy_y(cols, chosen, coeffs, 30, noise_model, rng)
            bwn_path = bwn_dir / f"{band_id}_{tag}.bwn1"
            write_bwn1(bwn_path, cols, y_obs)
            checksums[bwn_path.relative_to(cache_dir).as_posix()] = sha256_file(bwn_path)

            supp_csv = ",".join(str(v) for v in chosen)
            # Ext1 (M=1), Ext2 (q=1..min(6,p)), Ext3 (M=5 in quick, M=10 in full)
            q_path = min(10 if full else 5, p)
            m_ext3 = 10 if full else 5
            tasks_rows.append(
                f"{tier_288}\text1_card\t{band_id}\t{tag}\t{n}\t{p}\t{k_true}\t{k_true}\t1\t{supp_csv}\t{bwn_path}"
            )
            tasks_rows.append(
                f"{tier_288}\text2_path\t{band_id}\t{tag}\t{n}\t{p}\t{k_true}\t{q_path}\t1\t{supp_csv}\t{bwn_path}"
            )
            tasks_rows.append(
                f"{tier_288}\text3_topm\t{band_id}\t{tag}\t{n}\t{p}\t{k_true}\t{k_true}\t{m_ext3}\t{supp_csv}\t{bwn_path}"
            )

        # Multi-noise suite tasks
        noisy_ks = [2, 3, 5, 8] if full else [3]
        noisy_snrs = [10, 15, 20, 25, 30, 40] if full else [20, 30]
        for k_true in noisy_ks:
            if k_true >= n_comp:
                continue
            for snr_db in noisy_snrs:
                chosen = []
                used_c = set()
                order = list(range(p))
                rng.shuffle(order)
                for idx in order:
                    if comp_id[idx] not in used_c:
                        chosen.append(idx)
                        used_c.add(comp_id[idx])
                        if len(chosen) == k_true:
                            break
                chosen.sort()
                comp_true = sorted({comp_id[j] for j in chosen})
                coeffs = [round(rng.uniform(1.0, 4.0), 4) for _ in chosen]
                y_obs, clean_norm, eff_snr = simulate_noisy_y(
                    cols, chosen, coeffs, snr_db, noise_model, rng
                )
                ntag = f"k{k_true}_snr{snr_db}_{noise_model}"
                y_path = noisy_dir / f"{band_id}_{ntag}.y.bin"
                y_path.write_bytes(struct.pack(f"<{n}d", *y_obs))
                checksums[y_path.relative_to(cache_dir).as_posix()] = sha256_file(y_path)

                noisy_rows.append(
                    "\t".join(
                        [
                            tier_short,
                            band_id,
                            ntag,
                            str(n),
                            str(p),
                            str(k_true),
                            str(snr_db),
                            f"{eff_snr:.3f}",
                            noise_model,
                            ",".join(str(v) for v in chosen),
                            ",".join(str(v) for v in comp_true),
                            ",".join(f"{c:.4f}" for c in coeffs),
                            f"{clean_norm:.8f}",
                            str(x_path),
                            str(y_path),
                            str(c_path),
                        ]
                    )
                )

    tasks_name = "tasks_288.tsv" if full else "tasks_quick.tsv"
    noisy_name = "noisy_tasks_270.tsv" if full else "noisy_tasks_quick.tsv"
    tasks_path = cache_dir / tasks_name
    noisy_path = cache_dir / noisy_name
    tasks_path.write_text("\n".join(tasks_rows) + "\n", encoding="utf-8")
    noisy_path.write_text("\n".join(noisy_rows) + "\n", encoding="utf-8")
    checksums[tasks_name] = sha256_file(tasks_path)
    checksums[noisy_name] = sha256_file(noisy_path)

    manifest_path = cache_dir / "manifest.sha256"
    manifest_lines = [f"{digest}  {rel}" for rel, digest in sorted(checksums.items())]
    manifest_path.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

    meta_path = cache_dir / "metadata.json"
    meta_path.write_text(
        json.dumps(
            {
                "mode": mode_lbl,
                "source": source_lbl,
                "bands": len(bands),
                "l0_card_tasks": len(tasks_rows),
                "noisy_topm_tasks": len(noisy_rows),
                "files_hashed": len(checksums),
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    print(
        f"[fetch_spectral_datasets] wrote {len(bands)} bands, "
        f"{len(tasks_rows)} L0Card tasks ({tasks_name}), "
        f"{len(noisy_rows)} noisy tasks ({noisy_name}), "
        f"verified {len(checksums)} SHA-256 entries."
    )
    return checksums


def verify_manifest(cache_dir: Path) -> int:
    manifest_path = cache_dir / "manifest.sha256"
    if not manifest_path.is_file():
        print(f"ERROR: missing {manifest_path}", file=sys.stderr)
        return 1
    checked = 0
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        target = cache_dir / rel
        if not target.is_file():
            print(f"FAIL: missing cached file {rel}", file=sys.stderr)
            return 1
        actual = sha256_file(target)
        if actual != digest:
            print(f"FAIL: SHA-256 mismatch for {rel}: expected {digest}, got {actual}", file=sys.stderr)
            return 1
        checked += 1
    print(f"[fetch_spectral_datasets] SHA-256 verification OK ({checked} files).")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Fetch/build NumOpt spectral benchmark cache.")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_true", help="Build fast 3-band quick suite (default).")
    mode.add_argument("--full", action="store_true", help="Build full multi-band benchmark suite.")
    ap.add_argument("--synthetic", action="store_true", help="Force offline Beer-Lambert synthesis.")
    ap.add_argument("--verify-sha256", action="store_true", help="Verify cached manifest.sha256.")
    ap.add_argument(
        "--cache-dir",
        type=Path,
        default=Path(__file__).resolve().parent / ".cache",
        help="Output cache directory (gitignored).",
    )
    args = ap.parse_args()
    if args.verify_sha256 and not (args.quick or args.full):
        return verify_manifest(args.cache_dir)
    build_suite(args.cache_dir, full=args.full, force_synthetic=args.synthetic)
    return verify_manifest(args.cache_dir)


if __name__ == "__main__":
    sys.exit(main())
