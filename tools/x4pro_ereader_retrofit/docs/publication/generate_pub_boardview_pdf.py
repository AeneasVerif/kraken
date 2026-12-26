#!/usr/bin/env python3
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from _pub_boardview_core import *
from _pub_boardview_pages import *

def generate_boardview_pdf(board_dir: Path, pcb_filename: str, out_pdf: Path) -> Dict[str, Any]:
    print(f"[Boardview] Loading {board_dir.name} ({pcb_filename})...")
    bundle = load_board_bundle(board_dir, pcb_filename)
    out_pdf.parent.mkdir(parents=True, exist_ok=True)

    with PdfPages(str(out_pdf)) as pdf:
        d = pdf.infodict()
        d["Title"] = f"{bundle['nl']['board']['name']} {bundle['nl']['board']['rev']} — Vector Boardview & Manufacturing Drawing"
        d["Author"] = "XTEink X4 Pro Hardware Engineering"
        d["Subject"] = "10-Page ANSI B Vector PCB Boardview, 6-Layer CAM Artwork, Stackup, Drill & Panel Drawing"
        d["CreationDate"] = datetime(2026, 12, 25, 0, 0, 0)

        print("  Rendering Page 1 (F.Cu Top Assembly)...")
        render_page1_top_assembly(pdf, bundle)
        print("  Rendering Page 2 (B.Cu Mirrored Bottom + ATE TPs)...")
        render_page2_bottom_tp_map(pdf, bundle)
        for i, lname in enumerate(LAYER_ORDER, start=3):
            print(f"  Rendering Page {i} ({lname} Copper Artwork)...")
            render_copper_layer_page(pdf, bundle, lname, i)
        print("  Rendering Page 9 (Stackup, Drill Schedule & Z-Height Stack)...")
        render_page9_stackup_drills_zheight(pdf, bundle)
        print("  Rendering Page 10 (2x1 SMT Panel & 10x Mouse-Bite Detail)...")
        render_page10_panel_and_mousebite(pdf, bundle)

    pdf_bytes = out_pdf.read_bytes()
    sha = hashlib.sha256(pdf_bytes).hexdigest()
    info = {
        "pdf": str(out_pdf),
        "bytes": len(pdf_bytes),
        "sha256": sha,
        "pages": TOTAL_PAGES,
        "overall_pass": bundle["drc"].get("overall_pass"),
        "netlist_sha256": bundle["nl_sha256"],
    }
    print(f"[Boardview] Wrote {out_pdf} ({len(pdf_bytes):,} bytes, SHA-256={sha[:16]}...)")
    return info


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate Publication-Grade Vector Boardview PDFs")
    ap.add_argument("--board", choices=["b1", "b2", "both"], default="both")
    args = ap.parse_args()

    pub_dir = REPO_ROOT / "docs" / "publication"
    results = []
    if args.board in ("b1", "both"):
        results.append(generate_boardview_pdf(
            REPO_ROOT / "pcb_bao1x_c5",
            "bao1x_c5.kicad_pcb",
            pub_dir / "BaoInk_X4P_RevK_Boardview.pdf",
        ))
    if args.board in ("b2", "both"):
        results.append(generate_boardview_pdf(
            REPO_ROOT / "pcb_tt27a_c5",
            "ttink_x4p_reve.kicad_pcb",
            pub_dir / "TTInk_X4P_RevK_Boardview.pdf",
        ))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
