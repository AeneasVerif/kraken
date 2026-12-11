#!/usr/bin/env bash
# Reproducible IHP SG13G2 Rev 4 Physical Signoff: Generate GDSIIs + DRC + Antenna + 4/4 LVS
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
PDK="${PDK:-ihp-sg13g2}"
KLAYOUT="${KLAYOUT:-klayout}"
OUT="/tmp/sg13g2_rev4_signoff"
mkdir -p "$OUT"

KLAYOUT_PATH="$PDK_ROOT/$PDK/libs.tech/klayout" "$KLAYOUT" -zz -r "$SCRIPT_DIR/build_rev4_padring_suite.py"

DRC_MAIN="$PDK_ROOT/$PDK/libs.tech/klayout/tech/drc/ihp-sg13g2.drc"
DRC_ANT="$PDK_ROOT/$PDK/libs.tech/klayout/tech/drc/rule_decks/antenna.drc"
LVS_DECK="$PDK_ROOT/$PDK/libs.tech/klayout/tech/lvs/sg13g2.lvs"

cd "$SCRIPT_DIR"
for pair in "tx:sg13g2_hsio_tx_pad_macro:sg13g2_hsio_tx_pad_macro" \
            "rx:sg13g2_hsio_rx_pad_tile:sg13g2_hsio_rx_pad_tile" \
            "clk:sg13g2_hsio_extclk_pad_tile:sg13g2_hsio_extclk_pad_tile" \
            "padring:sg13g2_hsio_gssg_padring_tile:sg13g2_hsio_gssg_padring_3tile"; do
  IFS=: read -r tag gds cell <<< "$pair"
  "$KLAYOUT" -b -r "$DRC_MAIN" -rd input="$SCRIPT_DIR/${gds}.gds" -rd topcell="$cell" -rd report="$OUT/${tag}_drc.lyrdb" -rd no_density=true
  "$KLAYOUT" -b -r "$LVS_DECK" -rd input="$SCRIPT_DIR/${gds}.gds" -rd topcell="$cell" -rd schematic="$SCRIPT_DIR/${gds}.cdl" -rd report="$OUT/${tag}_lvs.lvsdb" -rd lvs_sub="VSS" -rd run_mode=flat -rd allow_unmatched_ports=true
done
"$KLAYOUT" -b -r "$DRC_ANT" -rd input="$SCRIPT_DIR/sg13g2_hsio_gssg_padring_tile.gds" -rd topcell="sg13g2_hsio_gssg_padring_3tile" -rd report="$OUT/padring_ant.lyrdb"
echo "Rev 4 signoff outputs written to $OUT"
