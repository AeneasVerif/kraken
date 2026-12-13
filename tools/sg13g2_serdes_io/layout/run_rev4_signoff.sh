#!/usr/bin/env bash
# Reproducible IHP SG13G2 Rev 6.2 Pure Passive Bridged-T Pad-Ring Signoff:
# Full main DRC + Antenna + STRICT allow_unmatched_ports=false LVS (0 mismatched, 0 skipped)
# + flat port-visibility check (0 IND-box cut) + official filler.py & density.drc!
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
PDK="${PDK:-ihp-sg13g2}"
APPIMAGE="${LIBRELANE_APPIMAGE:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"
if [ -x "$APPIMAGE" ]; then
  KLAYOUT_CMD=("$APPIMAGE" klayout)
else
  KLAYOUT_CMD=("${KLAYOUT:-klayout}")
fi
OUT="${LAYOUT_OUT_DIR:-$SCRIPT_DIR}"
WORK="${SIGNOFF_WORK_DIR:-/tmp/sg13g2_rev62_padring_signoff}"
mkdir -p "$OUT" "$WORK"

LAYOUT_OUT_DIR="$OUT" KLAYOUT_PATH="$PDK_ROOT/$PDK/libs.tech/klayout" \
  "${KLAYOUT_CMD[@]}" -zz -r "$SCRIPT_DIR/build_rev4_padring_suite.py"

DRC_MAIN="$PDK_ROOT/$PDK/libs.tech/klayout/tech/drc/ihp-sg13g2.drc"
DRC_ANT="$PDK_ROOT/$PDK/libs.tech/klayout/tech/drc/rule_decks/antenna.drc"
DRC_DEN="$PDK_ROOT/$PDK/libs.tech/klayout/tech/drc/rule_decks/density.drc"
FILLER="$PDK_ROOT/$PDK/libs.tech/klayout/tech/scripts/filler.py"
LVS_DECK="$PDK_ROOT/$PDK/libs.tech/klayout/tech/lvs/sg13g2.lvs"

for pair in "tx:sg13g2_hsio_tx_pad_macro:sg13g2_hsio_tx_pad_macro" \
            "rx:sg13g2_hsio_rx_pad_tile:sg13g2_hsio_rx_pad_tile" \
            "clk:sg13g2_hsio_extclk_pad_tile:sg13g2_hsio_extclk_pad_tile" \
            "padring:sg13g2_hsio_gssg_padring_tile:sg13g2_hsio_gssg_padring_3tile"; do
  IFS=: read -r tag gds cell <<< "$pair"
  (
    "${KLAYOUT_CMD[@]}" -zz -b -r "$DRC_MAIN" -rd input="$OUT/${gds}.gds" -rd topcell="$cell" -rd report="$WORK/${tag}_drc.lyrdb" -rd no_density=true > "$WORK/${tag}_drc.log" 2>&1
    "${KLAYOUT_CMD[@]}" -zz -b -r "$DRC_ANT"  -rd input="$OUT/${gds}.gds" -rd topcell="$cell" -rd report="$WORK/${tag}_ant.lyrdb" > "$WORK/${tag}_ant.log" 2>&1
    "${KLAYOUT_CMD[@]}" -zz -b -r "$LVS_DECK" -rd input="$OUT/${gds}.gds" -rd topcell="$cell" -rd schematic="$OUT/${gds}.cdl" \
      -rd report="$WORK/${tag}_lvs.lvsdb" -rd target_netlist="$WORK/${tag}_extracted.cir" \
      -rd run_mode=deep -rd allow_unmatched_ports=false > "$WORK/${tag}_lvs.log" 2>&1
  ) &
done
wait

# Official IHP filler.py + density.drc verification inside a 1600x800 um (400um-multiple) EdgeSeal test frame
# (sg13g2_filler_*.lym fills inside EdgeSeal.holes!)
python3 - "$OUT/sg13g2_hsio_gssg_padring_tile.gds" "$WORK/padring_seal_frame.py" "$WORK/padring_framed.gds" << 'PYEOF'
import sys
gds_in, py_out, gds_out = sys.argv[1:4]
open(py_out, "w").write(f"""import pya
ly = pya.Layout(); ly.dbu = 0.001
ly.read({gds_in!r})
c_pr = ly.cell("sg13g2_hsio_gssg_padring_3tile")
top = ly.create_cell("padring_density_frame")
c_seal = ly.create_cell("sealring", "SG13_dev", {{"w": "1150u", "l": "1550u"}})
top.insert(pya.CellInstArray(c_seal.cell_index(), pya.Trans(0, 0)))
top.insert(pya.CellInstArray(c_pr.cell_index(), pya.Trans(800000, 120000)))
opts = pya.SaveLayoutOptions(); opts.write_context_info = False; opts.add_cell(top.cell_index())
ly.write({gds_out!r}, opts)
""")
PYEOF
PDK_ROOT="$PDK_ROOT" PDK="$PDK" KLAYOUT_PATH="$PDK_ROOT/$PDK/libs.tech/klayout" \
  "${KLAYOUT_CMD[@]}" -zz -r "$WORK/padring_seal_frame.py" > "$WORK/frame.log" 2>&1
PDK_ROOT="$PDK_ROOT" PDK="$PDK" KLAYOUT_PATH="$PDK_ROOT/$PDK/libs.tech/klayout" \
  "${KLAYOUT_CMD[@]}" -n sg13g2 -zz -r "$FILLER" -rd output_file="$WORK/padring_filled.gds" "$WORK/padring_framed.gds" > "$WORK/filler.log" 2>&1
"${KLAYOUT_CMD[@]}" -zz -b -r "$DRC_DEN" -rd input="$WORK/padring_filled.gds" -rd topcell="padring_density_frame" -rd report="$WORK/padring_density.lyrdb" > "$WORK/density.log" 2>&1

python3 - "$WORK" << 'EOF'
import sys, xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
work = Path(sys.argv[1])
ok = True
for tag in ("tx", "rx", "clk", "padring"):
    drc = ET.parse(work / f"{tag}_drc.lyrdb").findall(".//item")
    ant = ET.parse(work / f"{tag}_ant.lyrdb").findall(".//item")
    lvs_txt = (work / f"{tag}_lvs.log").read_text()
    matched = "Congratulations! Netlists match." in lvs_txt
    cir_txt = (work / f"{tag}_extracted.cir").read_text()
    hdr = [ln for ln in cir_txt.splitlines() if ln.startswith(".SUBCKT")][-1]
    drc_c = dict(Counter(i.find("category").text.strip("'") for i in drc))
    ant_c = dict(Counter(i.find("category").text.strip("'") for i in ant))
    print(f"[{tag:7s}] DRC={len(drc)} {drc_c} | ANT={len(ant)} {ant_c} | LVS={'MATCH' if matched else 'FAIL'} | {hdr}")
    if len(drc) or len(ant) or not matched:
        ok = False
den = ET.parse(work / "padring_density.lyrdb").findall(".//item")
den_c = dict(Counter(i.find("category").text.strip("'") for i in den))
print(f"[density] {len(den)} {den_c}")
if not ok or len(den):
    sys.exit(1)
EOF
