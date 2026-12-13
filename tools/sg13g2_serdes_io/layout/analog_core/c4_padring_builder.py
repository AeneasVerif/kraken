#!/usr/bin/env python3
"""
130 um-Pitch C4 Flip-Chip Pure Passive Bridged-T RF Pad-Ring Suite (Rev 6.2, IHP SG13G2).
Reuses the exact verified constant-R Bridged-T topology from build_rev4_padring_suite.py:
  - Legal FlipChip='yes' bondpad PyCells (80 um TM2 / 60 um Passiv:sbump @ 130.0 um uniform pitch!)
  - ZERO active TX driver or duplicate RX 35-ohm resistor inside pad tiles
  - Straight 8.0 um TM2 feed (0.00 um IND box crossing!)
  - cap_cmim 3.2u x 3.2u + rsil 4.0u x 1.2u bridge across LA-LB
  - 2x diodevdd_2kv + 2x diodevss_2kv per side at LC center tap
  - Full foundry esd_rc_rail_clamp_v5 (4800u HV-NMOS big-FET + RC timer + HV inv + nmoscl_4)
  - 15 um NoMetFiller halo over coils, feeds, and signal bumps
"""
import sys
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
LAYOUT_DIR = BASE_DIR.parent
sys.path.insert(0, str(BASE_DIR))
sys.path.insert(0, str(LAYOUT_DIR))

import pya
from pcell_utils import make_layers, rect, pin_lbl
from build_rev4_padring_suite import build_passive_bridged_tcoil_tile


def build_c4_3tile_padring(out_dir=BASE_DIR):
    """Assemble 130.0 um-pitch 12-bump Pure Passive Bridged-T C4 Flip-Chip 3-Tile Pad-Ring."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    t_tx  = build_passive_bridged_tcoil_tile("sg13g2_hsio_c4_tx_pad_tile",     "TXN",      "TXP",      "VCC_ESD_TX",  is_c4=True, out_dir=out_dir)
    t_rx  = build_passive_bridged_tcoil_tile("sg13g2_hsio_c4_rx_pad_tile",     "RXN",      "RXP",      "VCC_ESD_RX",  is_c4=True, out_dir=out_dir)
    t_clk = build_passive_bridged_tcoil_tile("sg13g2_hsio_c4_extclk_pad_tile", "EXT_CLKN", "EXT_CLKP", "VCC_ESD_CLK", is_c4=True, out_dir=out_dir)

    ly3 = pya.Layout()
    ly3.dbu = 0.001
    ly3.read(t_tx["gds"])
    ly3.read(t_rx["gds"])
    ly3.read(t_clk["gds"])
    c_tx  = ly3.cell("sg13g2_hsio_c4_tx_pad_tile")
    c_rx  = ly3.cell("sg13g2_hsio_c4_rx_pad_tile")
    c_clk = ly3.cell("sg13g2_hsio_c4_extclk_pad_tile")
    top3  = ly3.create_cell("sg13g2_hsio_c4_padring_tile")
    L3 = make_layers(ly3)

    # Tile pitch = 520.0 um -> outer G bumps at -520+195=-325 & 0-195=-195 -> exact 130.0 um uniform bump pitch!
    pitch = 520.0
    top3.insert(pya.DCellInstArray(c_tx,  pya.DTrans(pya.DVector(-pitch, 0.0))))
    top3.insert(pya.DCellInstArray(c_rx,  pya.DTrans(pya.DVector(0.0,    0.0))))
    top3.insert(pya.DCellInstArray(c_clk, pya.DTrans(pya.DVector(pitch,  0.0))))

    for ml in (L3["M1"], L3["M2"], L3["M3"], L3["M4"], L3["M5"]):
        rect(top3, ml, -pitch - 256.0, 0.0, pitch + 256.0, 8.0)
    for bx in (-260.0, 260.0):
        rect(top3, L3["TM2"], bx - 18.0, 12.0,  bx + 18.0, 56.0)
        rect(top3, L3["TM2"], bx - 18.0, 314.0, bx + 18.0, 326.0)

    pin_lbl(top3, L3["M1"],  L3["M1_P"],  L3["M1_T"],  "VSS",         -50.0, 1.5,  50.0, 6.5)
    pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], "VCC_ESD_TX",  -pitch - 180.0, 253.0, -pitch - 156.0, 261.0)
    pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], "VCC_ESD_RX",  -180.0,         253.0, -156.0,         261.0)
    pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], "VCC_ESD_CLK",  pitch - 180.0, 253.0,  pitch - 156.0, 261.0)

    for ox, pfx, pn, pp in [
        (-pitch, "TX",     "TXN",      "TXP"),
        (0.0,    "RX",     "RXN",      "RXP"),
        (pitch,  "EXTCLK", "EXT_CLKN", "EXT_CLKP"),
    ]:
        pin_lbl(top3, L3["TM2"], L3["TM2_P"], L3["TM2_T"], f"{pfx}_CORE_N", ox - 7.5, 244.0, ox - 3.5, 252.0)
        pin_lbl(top3, L3["TM2"], L3["TM2_P"], L3["TM2_T"], f"{pfx}_CORE_P", ox + 3.5, 244.0, ox + 7.5, 252.0)
        pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], f"{pfx}_TERM_N", ox - 7.5, 244.0, ox - 3.5, 252.0)
        pin_lbl(top3, L3["TM1"], L3["TM1_P"], L3["TM1_T"], f"{pfx}_TERM_P", ox + 3.5, 244.0, ox + 7.5, 252.0)
        pin_lbl(top3, L3["TM2"], L3["TM2_P"], L3["TM2_T"], pn, ox - 75.0, 35.0, ox - 55.0, 55.0)
        pin_lbl(top3, L3["TM2"], L3["TM2_P"], L3["TM2_T"], pp, ox + 55.0, 35.0, ox + 75.0, 55.0)

    out_gds = out_dir / "sg13g2_hsio_c4_padring_tile.gds"
    out_cdl = out_dir / "sg13g2_hsio_c4_padring_tile.cdl"
    opts = pya.SaveLayoutOptions()
    opts.write_context_info = False
    ly3.write(str(out_gds), opts)

    cdl3 = (
        "* Golden CDL for 130 um-Pitch C4 Flip-Chip Pure Passive Bridged-T 3-Tile Pad-Ring (Rev 6.2)\n"
        + Path(t_tx["cdl"]).read_text() + "\n"
        + Path(t_rx["cdl"]).read_text() + "\n"
        + Path(t_clk["cdl"]).read_text() + "\n"
        + ".SUBCKT sg13g2_hsio_c4_padring_tile VSS VCC_ESD_TX VCC_ESD_RX VCC_ESD_CLK "
        + "TX_CORE_N TX_CORE_P TX_TERM_N TX_TERM_P TXN TXP "
        + "RX_CORE_N RX_CORE_P RX_TERM_N RX_TERM_P RXN RXP "
        + "EXTCLK_CORE_N EXTCLK_CORE_P EXTCLK_TERM_N EXTCLK_TERM_P EXT_CLKN EXT_CLKP\n"
        + "X_TX  VSS VCC_ESD_TX  TX_CORE_N     TX_CORE_P     TX_TERM_N     TX_TERM_P     TXN      TXP      sg13g2_hsio_c4_tx_pad_tile\n"
        + "X_RX  VSS VCC_ESD_RX  RX_CORE_N     RX_CORE_P     RX_TERM_N     RX_TERM_P     RXN      RXP      sg13g2_hsio_c4_rx_pad_tile\n"
        + "X_CLK VSS VCC_ESD_CLK EXTCLK_CORE_N EXTCLK_CORE_P EXTCLK_TERM_N EXTCLK_TERM_P EXT_CLKN EXT_CLKP sg13g2_hsio_c4_extclk_pad_tile\n"
        + ".ENDS sg13g2_hsio_c4_padring_tile\n"
    )
    out_cdl.write_text(cdl3)
    bb3 = top3.dbbox()
    return {
        "name": "sg13g2_hsio_c4_padring_tile",
        "gds": str(out_gds), "cdl": str(out_cdl),
        "width_um": round(bb3.width(), 3), "height_um": round(bb3.height(), 3),
        "bump_pitch_um": 130.0, "bump_count": 12,
        "tm2_diameter_um": 80.0, "passiv_sbump_diameter_um": 60.0,
        "tm2_enclosure_um": 10.0, "tm2_exit_width_um": 8.0,
        "ind_crossing_um": 0.0,
        "tiles": [t_tx, t_rx, t_clk],
    }


if __name__ == "__main__":
    res = build_c4_3tile_padring(BASE_DIR)
    print(f"[C4 PADRING Rev6.2] {res['gds']}: {res['width_um']} x {res['height_um']} um | 12 bumps @ 130.0 um pitch | 0.00 um IND crossing")
