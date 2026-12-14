#!/usr/bin/env python3
"""Render high-resolution publication PNGs of all 4 TT27a layouts via KLayout headless LayoutView."""
from __future__ import annotations

import os
from pathlib import Path
import pya

PROJ = Path(__file__).resolve().parent.parent
ART  = Path(os.environ.get("FIG_OUT_DIR", str(PROJ / "docs/img")))
_pdk_root = Path(os.environ.get("PDK_ROOT", Path.home() / ".local/eda/pdks"))
_pdk5l = _pdk_root / "ihp-sg13cmos5l" if (_pdk_root / "ihp-sg13cmos5l/libs.tech").is_dir() else _pdk_root
LYP  = _pdk5l / "libs.tech/klayout/tech/sg13cmos5l.lyp"

_dig_tag = os.environ.get("DIG_RUN_TAG", "v15_rev4")
_dig_run = PROJ / "pnr/dig_backend/runs" / _dig_tag
_dig_gds_list = sorted(_dig_run.glob("*-klayout-streamout/tt_um_tt27a_fast_adc_dig.klayout.gds"))
if not _dig_gds_list:
    raise FileNotFoundError(f"Missing digital backend GDS under {_dig_run}")
_dig_gds = _dig_gds_list[-1]

TARGETS = [
    ("sar_async_slice_1v2",     PROJ / "layout/sar_async_slice_1v2.gds",  2000, 1450),
    ("tt27a_analog_support",    PROJ / "layout/tt27a_analog_support.gds", 1100, 2600),
    ("tt_um_tt27a_fast_adc_dig",_dig_gds,                                 1800, 1750),
    ("tt_um_tt27a_fast_adc_top",PROJ / "layout/tt_um_tt27a_fast_adc.gds", 2800, 1080),
]


def render_one(name: str, gds_path: Path, w: int, h: int):
    if not gds_path.is_file():
        print(f"SKIP missing: {gds_path}")
        return
    lv = pya.LayoutView()
    lv.load_layout(str(gds_path), 0)
    if LYP.is_file():
        lv.load_layer_props(str(LYP))
    lv.max_hier()
    lv.set_config("background-color", "#0f111a")
    lv.set_config("grid-visible", "false")
    lv.set_config("text-visible", "false")
    cv = lv.cellview(0)
    bb = cv.cell.dbbox().enlarged(6.0)
    out_png = ART / f"layout_{name}.png"
    lv.save_image_with_options(str(out_png), w, h, 0, 0, 0, bb, False)
    print(f"Rendered {out_png} ({out_png.stat().st_size // 1024} KB)")


def main():
    for name, gds, w, h in TARGETS:
        render_one(name, gds, w, h)


if __name__ == "__main__":
    main()
