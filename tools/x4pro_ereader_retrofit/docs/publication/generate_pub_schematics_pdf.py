#!/usr/bin/env python3
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from _pub_sch_core import *
from _pub_sch_bao1x import *
from _pub_sch_tt27a_a import *
from _pub_sch_tt27a_b import *

def main():
    ap = argparse.ArgumentParser(description="Generate Publication-Grade Vector Schematics PDFs.")
    ap.add_argument("--board", choices=["bao1x", "tt27a", "all"], default="all")
    ap.add_argument("--base-dir", default="/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb")
    ap.add_argument("--copy-to-brain", default="/usr/local/google/home/andreser/.gemini/jetski/brain/9217836e-79b7-40b9-adeb-a3b602e43eb6")
    args = ap.parse_args()

    pub_dir = os.path.join(args.base_dir, "docs", "publication")
    os.makedirs(pub_dir, exist_ok=True)
    outputs = []

    if args.board in ("bao1x", "all"):
        p1 = os.path.join(pub_dir, "BaoInk_X4P_RevK_Schematics.pdf")
        generate_bao1x_pdf(args.base_dir, p1)
        outputs.append(p1)

    if args.board in ("tt27a", "all"):
        p2 = os.path.join(pub_dir, "TTInk_X4P_RevK_Schematics.pdf")
        generate_tt27a_pdf(args.base_dir, p2)
        outputs.append(p2)

    if args.copy_to_brain and os.path.isdir(args.copy_to_brain):
        for p in outputs:
            dst = os.path.join(args.copy_to_brain, os.path.basename(p))
            shutil.copy2(p, dst)
            print(f"[COPIED] {p} -> {dst} ({os.path.getsize(dst):,} bytes)")


if __name__ == "__main__":
    main()
