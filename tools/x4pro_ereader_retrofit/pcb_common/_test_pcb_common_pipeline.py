from pcb_common._test_pcb_common_setup import *

def test_full_pipeline_and_negative_mutations() -> None:
    print("[3/5] Running full multi-layer A* router, real shapely zone filler, teardrops & CAM export...")
    t0 = time.time()
    comps = build_realistic_test_board()
    cfg = RouteConfig(
        board_name="TEST_REVE_X4P",
        rev_str="REV E",
        diff_pairs=[("USBC_P", "USBC_N"), ("USBCONN_P", "USBCONN_N")],
        rf_nets=["RF_2G_FEED", "RF_5G_FEED"],
        power_nets=["VBAT_1S", "VSYS", "VBUS_5V", "VDD_1V25"],
        in3_plane_net="VDD_3V3",
        enable_in3_plane=True,
        wlcsp_refs=["U1"],
    )
    board = route_board(comps, cfg)
    dt_route = time.time() - t0
    print(f"      Routed in {dt_route:.2f}s: {board.route_stats}")
    assert len(board.route_stats["unrouted_nets"]) == 0, f"Unrouted nets: {board.route_stats['unrouted_nets']}"

    SCRATCH_OUT.mkdir(parents=True, exist_ok=True)
    manifest = export_synchronized_cam(board, SCRATCH_OUT, file_prefix="test_reve")
    print(f"      Exported {len(manifest['files'])} synchronized CAM files to {SCRATCH_OUT}")

    # Verify deterministic byte-reproducible Gerbers, cam_manifest.json, & deduplicated netlist.json segment count (R2K8-L5 / R1R8-L6 / R2K8-L1)!
    nl_disk = json.loads((SCRATCH_OUT / "netlist.json").read_text(encoding="utf-8"))
    pcb_seg_cnt = sum(1 for ln in (SCRATCH_OUT / manifest["kicad_pcb"]).read_text(encoding="utf-8").splitlines() if ln.lstrip().startswith("(segment "))
    assert len(nl_disk["segments"]) == nl_disk["route_stats"]["segment_count"] == pcb_seg_cnt, (
        f"Segment count mismatch between netlist.json ({len(nl_disk['segments'])}, stats={nl_disk['route_stats']['segment_count']}) and .kicad_pcb ({pcb_seg_cnt})!"
    )
    fcu_txt_check = (SCRATCH_OUT / "cam" / manifest["gerber_files"]["F.Cu"]).read_text(encoding="utf-8")
    assert "%TF.CreationDate,2026-12-25T00:00:00Z*%" in fcu_txt_check and manifest["timestamp_utc"] == "2026-12-25T00:00:00Z", (
        "Expected deterministic default Rev K CreationDate 2026-12-25T00:00:00Z!"
    )
    repro_dir = SCRATCH_OUT / "repro_run2"
    manifest_repro = export_synchronized_cam(copy.deepcopy(board), repro_dir, file_prefix="test_reve")
    assert (repro_dir / "cam" / "cam_manifest.json").read_bytes() == (SCRATCH_OUT / "cam" / "cam_manifest.json").read_bytes(), (
        "cam_manifest.json is NOT byte-reproducible across runs!"
    )
    for fn_rep in manifest["files"]:
        assert (repro_dir / "cam" / fn_rep).read_bytes() == (SCRATCH_OUT / "cam" / fn_rep).read_bytes(), (
            f"CAM file {fn_rep} is NOT byte-reproducible across runs!"
        )
    old_sde = os.environ.get("SOURCE_DATE_EPOCH")
    try:
        os.environ["SOURCE_DATE_EPOCH"] = "1800000000"
        sde_dir = SCRATCH_OUT / "repro_sde"
        sde_man = export_synchronized_cam(copy.deepcopy(board), sde_dir, file_prefix="test_reve")
        assert sde_man["timestamp_utc"] == "2027-01-15T08:00:00Z", f"SOURCE_DATE_EPOCH failed: {sde_man['timestamp_utc']}"
    finally:
        if old_sde is None:
            os.environ.pop("SOURCE_DATE_EPOCH", None)
        else:
            os.environ["SOURCE_DATE_EPOCH"] = old_sde
        shutil.rmtree(repro_dir, ignore_errors=True)
        shutil.rmtree(SCRATCH_OUT / "repro_sde", ignore_errors=True)

    print("[4/5] Running ZERO-CHEAT full DRC, Gerber read-back, ERC, Oracle, BOM/Z-stack & 132-item checklist...")
    report = run_full_audit(board, SCRATCH_OUT)
    s = report["summary"]
    print(f"      Summary: {s}")
    if not report["overall_pass"]:
        for k in ("connectivity", "physical_drc", "gerber_readback", "erc", "pinout_oracle", "circuit_rules", "bom_cv_zstack"):
            if not report[k]["pass"]:
                print(f"      FAIL in {k}: {report[k]}")
        fails = [r for r in report["checklist_132"] if r["status"] == "FAIL"]
        print(f"      Checklist FAIL items: {fails}")
        raise AssertionError("Clean Rev F test board FAILED full audit!")

    assert s["checklist_total"] == 132
    assert s["checklist_fail"] == 0
    assert s["checklist_na"] >= 10, f"Expected honest N/A items, got {s['checklist_na']}"
    assert s["checklist_prefab_checkpoint"] == 1, f"Expected LAY-22 PRE-FAB_CHECKPOINT, got {s}"
    assert report["erc"]["parsed_from_kicad_sch"] is True and report["erc"]["parsed_pin_count"] > 100
    assert report["gerber_readback"]["kicad_pcb_audit"]["max_cad_to_gerber_divergence_mm"] <= 0.002
    assert report["gerber_readback"]["kicad_pcb_audit"]["parsed_courtyards"] == report["gerber_readback"]["kicad_pcb_audit"]["parsed_footprints"]
    assert report["gerber_readback"]["inter_mask_web_min_f_mm"] is not None and report["gerber_readback"]["inter_mask_web_min_f_mm"] >= 0.075
    assert report["gerber_readback"]["inter_mask_web_min_b_mm"] is not None and report["gerber_readback"]["inter_mask_web_min_b_mm"] >= 0.075
    assert "courtyard_audit" in report["physical_drc"] and report["physical_drc"]["courtyard_audit"]["total_checked_pairs"] > 0
    assert report["gerber_readback"]["isolated_epad_paste_pct"].get("U_RTC.11", 99.0) == 0.0
    # Verify 6-decimal effective_uF for 6.8 pF C0G cap (NEVER 0.0!)
    rtc_c_row = next(r for r in report["bom_cv_zstack"]["mlcc_derating_sample"] if r["ref"] == "C_RTC_C0G")
    assert rtc_c_row["effective_uF"] > 0.0, f"6.8pF C0G rounded to 0.0: {rtc_c_row}"
    # Verify 3 sequential adjacent-layer HDI drill files (L1-L2, L2-L3, L3-L4)!
    uv_files = manifest.get("microvia_drill_files", [])
    uv_names = [u["file"] for u in uv_files]
    assert len(uv_files) == 3, f"Expected 3 sequential HDI drill files (L1-L2, L2-L3, L3-L4), got {uv_files}"
    assert any("microvia_L1_L2.drl" in fn for fn in uv_names)
    assert any("microvia_L2_L3.drl" in fn for fn in uv_names)
    assert any("buried_L3_L4.drl" in fn for fn in uv_names)
    # Verify coupled USB diff pair skew <= 0.35 mm & RF stitch <= 1.25 mm!
    for pk, pm in report["physical_drc"]["diff_pair_audit"].items():
        assert pm["skew_mm"] <= 0.35, f"USB diff pair {pk} skew {pm['skew_mm']} > 0.35 mm: {pm}"
        assert pm["vias_p"] == pm["vias_n"], f"USB diff pair {pk} asymmetric vias: {pm}"
    assert any(s["group"] == "epad_gnd_tie" for s in board.segments), "Expected grounded-EPAD inward GND ties!"
    assert any(s["group"] == "adj_pin_bridge" for s in board.segments), "Expected adjacent same-net pin bridges!"
    # Verify Ring-2/3 sequential HDI vias did NOT punch unnecessary antipads on In4.Cu!
    in1_checked = report["gerber_readback"]["plane_antipads"]["In1.Cu"]["checked_non_net_vias"]
    in4_checked = report["gerber_readback"]["plane_antipads"]["In4.Cu"]["checked_non_net_vias"]
    assert in1_checked > in4_checked, f"Expected In1 ({in1_checked}) > In4 ({in4_checked}) due to sequential HDI vias!"
    # Verify SCH-15 is PASS (JP_RESE present) and SCH-39 is N/A (0 op-amps/comparators)!
    chk_by_id = {r["id"]: r["status"] for r in report["checklist_132"]}
    assert chk_by_id["SCH-15"] == "PASS", f"Expected SCH-15 PASS, got {chk_by_id['SCH-15']}"
    assert chk_by_id["SCH-39"] == "N/A", f"Expected SCH-39 N/A (0 op-amps/comparators), got {chk_by_id['SCH-39']}"
    assert chk_by_id["LAY-22"] == "PRE-FAB_CHECKPOINT", f"Expected LAY-22 PRE-FAB_CHECKPOINT, got {chk_by_id['LAY-22']}"
    print(f"      100% PASS! Checklist: {s['checklist_pass']} PASS, {s['checklist_na']} N/A, {s['checklist_prefab_checkpoint']} PRE-FAB_CHECKPOINT, 0 FAIL (Z_WC={report['bom_cv_zstack']['z_stack']['total_wc_mm']} mm)")
    print(f"      Sequential 2+2+2 HDI drills: {uv_names}; diff_pair_audit={report['physical_drc']['diff_pair_audit']}")
    print(f"      RF CPWG audit={report['physical_drc']['rf_cpwg_audit']}; kicad_pcb pad div={report['gerber_readback']['kicad_pcb_audit']['max_cad_to_gerber_divergence_mm']:.4f} mm")
    print(f"      Courtyard audit: pairs={report['physical_drc']['courtyard_audit']['total_checked_pairs']}, min_crtyd_gap={report['physical_drc']['courtyard_audit']['min_courtyard_gap_mm']} mm; mask webs: F={report['gerber_readback']['inter_mask_web_min_f_mm']} mm, B={report['gerber_readback']['inter_mask_web_min_b_mm']} mm")

    # Verify Rev H / Rev I DRC & Gerber Netlist audit sections
    vip_a = report["physical_drc"]["vip_audit"]
    pth_a = report["physical_drc"]["pth_via_audit"]
    cor_a = report["physical_drc"]["corner_radius_audit"]
    sw_a = report["physical_drc"]["switch_knob_audit"]
    tp_a = report["physical_drc"]["tp_clearance_audit"]
    gnet_a = report["gerber_readback"]["gerber_netlist"]
    assert vip_a["stray_signal_vip_count"] == 0, f"Unexpected stray signal VIPs on clean board: {vip_a}"
    assert vip_a["epad_thermal_vias"] > 0 and vip_a["wlcsp_hdi_vias"] > 0, f"Expected EPAD & WLCSP vias: {vip_a}"
    assert vip_a["epad_non_pofv_paste_ok"] is True and vip_a["requires_ipc4761_type7_wlcsp_vip"] is True and vip_a["zero_pofv_surcharge"] is False, (
        f"WLCSP-71 Type-VII VIP must honestly report zero_pofv_surcharge=False: {vip_a}"
    )
    assert report["gerber_readback"]["paste_over_via_area_mm2"] == 0.0, (
        f"Expected 0.000 mm^2 paste over open thermal vias, got {report['gerber_readback']['paste_over_via_area_mm2']}"
    )
    assert gnet_a["pass"] is True and gnet_a["gerber_shorted_nets"] == [] and gnet_a["gerber_open_nets"] == []
    assert gnet_a["gerber_dangling_vias"] == [] and gnet_a["gerber_orphan_islands"] == [], (
        f"Expected 0 dangling vias & 0 orphan islands, got: {gnet_a}"
    )
    ipc_a = report["gerber_readback"]["ipc_d356_audit"]
    assert ipc_a["pass"] is True and ipc_a["column_error_count"] == 0 and ipc_a["coord_mismatch_count"] == 0 and ipc_a["mask_mismatch_count"] == 0, (
        f"IPC-D-356A audit failed: {ipc_a}"
    )
    assert ipc_a["tented_via_s3_count"] > 0, f"Expected tented vias marked S3 in IPC-D-356A: {ipc_a}"
    assert report["ant1_min_plane_clearance_mm"] >= 2.80, (
        f"Expected ANT1 min plane clearance >= 2.80 mm, got {report['ant1_min_plane_clearance_mm']}"
    )
    assert gnet_a["gerber_min_diff_net_clearance_mm"] >= 0.095, f"Gerber min diff-net clearance < 0.095mm: {gnet_a}"
    assert gnet_a["gerber_min_copper_to_edge_mm"] >= 0.20, f"Gerber min copper-to-edge < 0.20mm: {gnet_a}"
    assert sw_a["pass"] is True and sw_a["inward_facing_count"] == 0, f"Switch knob audit failed: {sw_a}"
    assert tp_a["pass"] is True and tp_a["min_tp_to_tp_edge_to_edge_mm"] >= 1.25 and tp_a["min_tp_to_tp_center_to_edge_mm"] >= 1.75, (
        f"TP clearance audit failed: {tp_a}"
    )
    assert (SCRATCH_OUT / "cam" / manifest["ipc356_file"]).exists(), "Missing IPC-D-356A bare-board test netlist!"
    for z_name, z_par in report["gerber_readback"]["kicad_pcb_audit"]["zone_parity"].items():
        assert (
            z_par["foreign_via_hits"] == 0
            and z_par["area_diff_mm2"] <= 0.50
            and z_par["kicad_poly_count"] == z_par["expected_poly_count"]
        ), f"Zone parity failed for {z_name}: {z_par}"
    assert pth_a["non_wlcsp_min_pth_drill_mm"] >= 0.20 - 1e-4, f"Sub-0.20mm non-WLCSP drill: {pth_a}"
    assert pth_a["non_wlcsp_min_pth_pad_mm"] >= 0.40 - 1e-4, f"Sub-0.40mm non-WLCSP pad: {pth_a}"
    assert pth_a["non_wlcsp_min_pth_annular_ring_mm"] >= 0.10 - 1e-4, f"Sub-0.10mm annular ring: {pth_a}"
    assert pth_a["non_wlcsp_count_under_0p40_pad"] == 0, f"Unexpected sub-0.40mm non-WLCSP PTH vias: {pth_a}"
    assert cor_a["magsafe_arc_fillet_r_mm"] >= 0.80 and cor_a["pass"] is True, f"Corner radius audit failed: {cor_a}"
    print(f"      Rev I Audits: 6L Gerber Netlist PASS (0 shorts, 0 opens, min_clr={gnet_a['gerber_min_diff_net_clearance_mm']}mm, edge_clr={gnet_a['gerber_min_copper_to_edge_mm']}mm, paste_over_via=0.0mm^2); IPC-D-356A={manifest['ipc356_file']}")

    # Verify Rev I Standardized 2x1 SMT Assembly Panel Exporter (8 outward tabs, 0.000mm^2 Cu cut, stepped HDI drills!)
    panel_dir = SCRATCH_OUT / "cam_panel"
    p_manifest = export_smt_assembly_panel(board, panel_dir)
    req_panel_files = [
        "panel-Edge_Cuts.gm1", "panel-NPTH_MouseBites.drl", "panel-PTH.drl",
        "panel-microvia_L1_L2.drl", "panel-microvia_L2_L3.drl", "panel-buried_L3_L4.drl",
        "panel-F_Cu.gtl", "panel-B_Cu.gbl", "panel-F_Mask.gts", "panel-B_Mask.gbs",
        "panel-F_Paste.gtp", "panel-B_Paste.gbp", "panel-F_SilkS.gto", "panel-B_SilkS.gbo",
        "cpl_panel.csv", "panel_manifest.json", "panel_preview.svg",
    ]
    for rfn in req_panel_files:
        fp = panel_dir / rfn
        assert fp.exists() and fp.stat().st_size > 0, f"Missing/empty panel file: {rfn}"
    assert p_manifest["tab_clearance_audit_pass"] is True, f"Panel tab audit failed: {p_manifest}"
    assert p_manifest["boards_per_panel"] == 2 and len(p_manifest["tooling_holes"]) == 4
    assert p_manifest["global_fiducials"]["asymmetry_audit"]["asymmetric"] is True
    assert len(p_manifest["mouse_bite_tabs"]) == 8, f"Expected 8 outward mouse-bite tabs, got {len(p_manifest['mouse_bite_tabs'])}"
    assert len(p_manifest["microvia_drill_files"]) == 3, f"Expected 3 stepped HDI drill files in panel, got {p_manifest['microvia_drill_files']}"
    assert p_manifest["min_tab_forbidden_clearance_mm"] >= 2.0
    assert p_manifest["min_tab_pad_clearance_mm"] >= 1.20
    assert p_manifest["board_copper_cut_area_mm2"] == 0.0
    # Re-run 6L Gerber netlist extractor WITH panel_dir present to prove 0.000mm^2 mouse-bite copper cut & 0 opens!
    gnet_panel = extract_and_verify_gerber_netlist(SCRATCH_OUT / "cam", board, panel_dir=panel_dir)
    assert gnet_panel["pass"] is True and gnet_panel["panel_mousebite_checked"] is True
    assert gnet_panel["panel_npth_copper_cut_area_mm2"] == 0.0 and gnet_panel["panel_post_mousebite_open_nets"] == []
    # Read back NPTH drill file from disk & verify 4x O2.0mm tooling + 40x O0.50mm outward mouse-bites!
    panel_h_mm = p_manifest["panel_size_mm"]["height"]
    npth_hits = parse_excellon(panel_dir / "panel-NPTH_MouseBites.drl", board_h=panel_h_mm)
    th_hits = [h for h in npth_hits if abs(h["drill"] - 2.0) < 1e-3]
    mb_hits = [h for h in npth_hits if abs(h["drill"] - 0.5) < 1e-3]
    assert len(th_hits) == 4 and len(mb_hits) == 40, f"Unexpected NPTH holes: tooling={len(th_hits)}, mousebites={len(mb_hits)}"
    # Verify stepped CPL excludes J_BAT/J_DBG/JP_RESE/DNP & has exact B1_U1 & B2_U1 rows shifted by dy=47.5 mm
    with (panel_dir / "cpl_panel.csv").open(encoding="utf-8") as cf:
        cpl_rows = list(csv.DictReader(cf))
    assert not any(r["Designator"].endswith(("_J_BAT", "_J_DBG", "_JP_RESE", "_J_TT_BREAKOUT")) for r in cpl_rows)
    b1_u1 = next(r for r in cpl_rows if r["Designator"] == "B1_U1")
    b2_u1 = next(r for r in cpl_rows if r["Designator"] == "B2_U1")
    assert b1_u1["Mid X"] == b2_u1["Mid X"]
    dy_cpl = abs(float(b1_u1["Mid Y"].rstrip("mm")) - float(b2_u1["Mid Y"].rstrip("mm")))
    assert abs(dy_cpl - 47.5) < 1e-3, f"Unexpected B1/B2 CPL Y-step: {dy_cpl}"
    print(f"      SMT Panel 2x1 ({p_manifest['panel_size_mm']['width']}x{panel_h_mm} mm): 8 outward tabs (0.35mm out, 0.000mm^2 Cu cut), 3 stepped HDI .drl files, min pad clr={p_manifest['min_tab_pad_clearance_mm']}mm, min forb clr={p_manifest['min_tab_forbidden_clearance_mm']}mm PASS!")

    # Verify Rev H Universal Triple-Fab BOM & bom_pcba.csv Exporter (strict dedup, copper pads, custom silicon, sourcing JSON!)
    bom_test_comps: List[CompDef] = [
        CompDef("U1", "Baochip-1x", "WLCSP-71_9x8_4.062x3.762mm", "BAOCHIP-1X-WLCSP71", "DK/Mouser", 31.4, 21.2, height_mm=0.65, category="ic", unit_usd=6.50),
        CompDef("U_TT", "TTIHP27a", "QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm", "TTIHP27A-QFN64-TV0BIO", "DK/Mouser", 31.4, 21.2, height_mm=0.90, category="ic", unit_usd=5.00),
        CompDef("U_EPD_BUF", "SN74LVC1G125DCKR", "SC-70-5", "SN74LVC1G125DCKR", "C7828", 24.0, 27.0, height_mm=1.10, category="ic", unit_usd=0.08),
        CompDef("J_DBG", "DBG_2x5", "PinHeader_2x05", "TP-DBG-2X5-ENIG", "DK/Mouser", 31.4, 34.0, layer="B.Cu", height_mm=0.05, category="conn", paste_exempt=True),
        CompDef("J_BAT", "J_BAT_3P", "J_BAT_SolderPads_3P", "TW236257-SOLDER3P", "DK/Mouser", 57.0, 41.5, height_mm=0.10, category="conn"),
        CompDef("J_C5_JTAG", "C5_JTAG", "PinHeader_1x06", "ENIG-PAD-1X06", "DK/Mouser", 24.6, 34.2, layer="B.Cu", height_mm=0.05, category="conn", paste_exempt=True),
        CompDef("C_RF2G_SH1", "DNP_SHUNT", "0402", "DNP_0402", "", 16.0, 12.0, height_mm=0.55, category="cap", dnp=True),
        CompDef("U_IOEXP_1", "TCA6408A", "UQFN-16_1.8x2.6mm_P0.4mm", "TCA6408ARSVR", "C130040", 36.5, 14.0, height_mm=0.55, category="ic", unit_usd=0.65),
        CompDef("U_IOEXP_2", "TCA6408A", "UQFN-16_1.8x2.6mm_P0.4mm", "TCA6408ARSVR", "C130040", 39.5, 14.0, height_mm=0.55, category="ic", unit_usd=0.65),
    ]
    for sref, sval in (("SW_PWR", "SW_PWR"), ("SW_RST", "SW_RST"), ("SW_PROG", "SW_PROG_SE0"), ("SW_UP_LEFT", "SW_UP_LEFT"), ("SW_DN_RIGHT", "SW_DN_RIGHT")):
        bom_test_comps.append(CompDef(sref, sval, "SW_Side_Tactile", "EVQ-P7A01P", "DK/Mouser", 55.0, 2.5, height_mm=1.15, category="sw", unit_usd=0.22))
    for k in range(31):
        wv = (1.25, 1.80, 3.32, 4.35, 5.00)[k % 5]
        bom_test_comps.append(CompDef(
            f"C_LP_{k+1:02d}", "1.0uF 10V X5R LP", "0402", "GRM153R61A105ME95D", "DK/Mouser",
            20.0, 20.0, layer="B.Cu", height_mm=0.33, category="cap",
            rated_v=10.0, working_v=wv, dielectric="X5R", nom_cap_uf=1.0, unit_usd=0.03,
        ))
    mock_src = SCRATCH_OUT / "mock_verified_bom_sourcing.json"
    mock_src.write_text(json.dumps({
        "parts": {
            "EVQ-P7A01P": {"manufacturer": "Panasonic", "lcsc_pn": "C2681585", "lcsc_tier": "LCSC_EXTENDED", "digikey_pn": "P16780CT-ND", "alt_mpn": "EVQ-P7J01P", "sourcing_tier": "TRIPLE_FAB_VERIFIED", "unit_usd": 0.24},
            "GRM153R61A105ME95D": {"manufacturer": "Murata", "lcsc_pn": "C307331", "lcsc_tier": "LCSC_EXTENDED", "digikey_pn": "490-10467-1-ND", "sourcing_tier": "TRIPLE_FAB_VERIFIED", "unit_usd": 0.03},
            "SN74LVC1G125DCKR": {"manufacturer": "Texas Instruments", "lcsc_pn": "C7828", "lcsc_tier": "LCSC_BASIC", "digikey_pn": "296-11938-1-ND", "sourcing_tier": "TRIPLE_FAB_VERIFIED", "unit_usd": 0.08},
        }
    }, indent=2), encoding="utf-8")
    bom_out_dir = SCRATCH_OUT / "bom_test"
    bom_res = export_triple_fab_boms(bom_test_comps, bom_out_dir, sourcing_json_path=mock_src, board_tag="rev_h_test")
    assert bom_res["sourcing_json_loaded"] is True
    assert bom_res["duplicate_mpn_footprint_status_rows"] == 0
    assert set(bom_res["non_bom_copper_pad_refs"]) == {"J_BAT", "J_C5_JTAG", "J_DBG"}
    with (bom_out_dir / "bom.csv").open(encoding="utf-8") as bf:
        bom_reader = csv.DictReader(bf)
        assert bom_reader.fieldnames == [
            "Item", "Designators", "Qty", "Populate", "Value", "Package",
            "Manufacturer", "MPN", "LCSC_PN", "LCSC_Tier", "DigiKey_PN", "Alt_MPN",
            "Sourcing_Tier", "Layer(s)", "Height_mm", "Rated_V", "Working_V",
            "Dielectric", "Empirical_C_eff", "Unit_USD", "Ext_USD", "Notes",
        ], f"Unexpected bom.csv header: {bom_reader.fieldnames}"
        brows = list(bom_reader)
    by_mpn_bom = {(r["MPN"], r["Package"], r["Populate"]): r for r in brows}
    assert len(by_mpn_bom) == len(brows), "Duplicate (MPN, Package, Populate) rows in bom.csv!"
    assert int(by_mpn_bom[("EVQ-P7A01P", "SW_Side_Tactile", "YES")]["Qty"]) == 5
    assert int(by_mpn_bom[("GRM153R61A105ME95D", "0402", "YES")]["Qty"]) == 31
    assert int(by_mpn_bom[("TCA6408ARSVR", "UQFN-16_1.8x2.6mm_P0.4mm", "YES")]["Qty"]) == 2
    assert by_mpn_bom[("BAOCHIP-1X-WLCSP71", "WLCSP-71_9x8_4.062x3.762mm", "YES")]["Populate"] == "YES"
    assert by_mpn_bom[("TTIHP27A-QFN64-TV0BIO", "QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm", "YES")]["Populate"] == "YES"
    for r in brows:
        if any(ref in r["Designators"] for ref in ("J_DBG", "J_BAT", "J_C5_JTAG")):
            assert r["Populate"] == "NO" and r["Sourcing_Tier"] == "NON_BOM_COPPER_PAD", r
    with (bom_out_dir / "bom_pcba.csv").open(encoding="utf-8") as pf:
        pcba_reader = csv.DictReader(pf)
        assert pcba_reader.fieldnames == [
            "Comment", "Designator", "Footprint", "MPN", "LCSC Part #", "DigiKey PN", "Qty", "Populate",
        ], f"Unexpected bom_pcba.csv header: {pcba_reader.fieldnames}"
        prows = list(pcba_reader)
    prows_by_mpn = {r["MPN"]: r for r in prows}
    assert not any(ref in r["Designator"] for r in prows for ref in ("J_DBG", "J_BAT", "J_C5_JTAG")), "NON_BOM copper pads leaked into bom_pcba.csv!"
    assert prows_by_mpn["BAOCHIP-1X-WLCSP71"]["Populate"] == "CONSIGNED_YES"
    assert prows_by_mpn["TTIHP27A-QFN64-TV0BIO"]["Populate"] == "CONSIGNED_YES"
    assert prows_by_mpn["DNP_0402"]["Populate"] == "DNP"
    assert int(prows_by_mpn["EVQ-P7A01P"]["Qty"]) == 5 and prows_by_mpn["EVQ-P7A01P"]["LCSC Part #"] == "C2681585"
    assert int(prows_by_mpn["GRM153R61A105ME95D"]["Qty"]) == 31
    # Also verify fallback when sourcing_json_path does not exist
    bom_fb = export_triple_fab_boms(bom_test_comps, SCRATCH_OUT / "bom_fb", sourcing_json_path=SCRATCH_OUT / "nonexistent.json", board_tag="fb")
    assert bom_fb["sourcing_json_loaded"] is False and bom_fb["total_bom_lines"] == bom_res["total_bom_lines"]
    print(f"      Triple-Fab BOMs: {bom_res['total_bom_lines']} eng lines / {bom_res['total_pcba_lines']} PCBA lines (5x EVQ-P7, 31x GRM153, 2x TCA6408A merged; 3 copper pads excluded; custom silicon CONSIGNED_YES) PASS!")

    # Verify Rev G new IC pinout oracle entries (SN74LVC74ABQAR + SN74LVC1G19DCKR) & JP_RESE-absent P16 rule
    b_revg = copy.deepcopy(board)
    b_revg.comps = [c for c in b_revg.comps if c.ref != "JP_RESE"]
    b_revg.comps.extend([
        CompDef(
            "U_LATCH_G", "SN74LVC74ABQAR", "WQFN-14-1EP_3x2.5mm_P0.5mm", "SN74LVC74ABQAR", "C_74LVC74A",
            55.0, 30.0, height_mm=0.80, body_w=2.5, body_h=3.0, category="ic",
            pins=[
                PinDef("1", "1CLR#", "RST_N", "input"), PinDef("2", "1D", "D1_IN", "input"),
                PinDef("3", "1CLK", "CLK1", "input"), PinDef("4", "1PRE#", "VDD_3V3", "input"),
                PinDef("5", "1Q", "Q1_OUT", "output"), PinDef("6", "1Q#", "NC_Q1N", "no_connect"),
                PinDef("7", "GND", "GND", "power_in"), PinDef("8", "2Q#", "NC_Q2N", "no_connect"),
                PinDef("9", "2Q", "Q2_OUT", "output"), PinDef("10", "2PRE#", "VDD_3V3", "input"),
                PinDef("11", "2CLK", "CLK2", "input"), PinDef("12", "2D", "D2_IN", "input"),
                PinDef("13", "2CLR#", "RST_N", "input"), PinDef("14", "VCC", "VDD_3V3", "power_in"),
                PinDef("15", "EPAD", "GND", "power_in"),
            ],
        ),
        CompDef(
            "U_DEC_G", "SN74LVC1G19DCKR", "SC-70-6", "SN74LVC1G19DCKR", "C_1G19",
            55.0, 35.0, height_mm=1.10, body_w=2.0, body_h=1.25, category="ic",
            pins=[
                PinDef("1", "A", "SEL_A", "input"), PinDef("2", "GND", "GND", "power_in"),
                PinDef("3", "E#", "GND", "input"), PinDef("4", "Y1#", "CS1_N", "output"),
                PinDef("5", "VCC", "VDD_3V3", "power_in"), PinDef("6", "Y0#", "CS0_N", "output"),
            ],
        ),
        CompDef(
            "R_ESE_SSD", "2.2", "0402", "RC0402FR-072R2L", "C_2R2",
            25.0, 34.0, height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
            pins=[PinDef("1", "1", "EPD_RESE", "passive"), PinDef("2", "2", "GND", "passive")],
        ),
        CompDef(
            "U_EPD_BUF_H", "SN74LVC1G125DCKR", "SC-70-5", "SN74LVC1G125DCKR", "C7828",
            24.0, 27.0, height_mm=1.10, body_w=2.0, body_h=1.25, category="ic",
            pins=[
                PinDef("1", "OE#", "EPD_CS_N", "input"),
                PinDef("2", "A",   "EPD_SDA_RD", "input"),
                PinDef("3", "GND", "GND", "power_in"),
                PinDef("4", "Y",   "TT_QSPI_SD1", "output"),
                PinDef("5", "VCC", "VDD_3V3", "power_in"),
            ],
        ),
        CompDef(
            "Y_C5_H", "48MHz", "Crystal_2016_4Pin", "X201648MSB4SI", "C_X2016",
            18.0, 15.0, height_mm=0.55, body_w=2.0, body_h=1.6, category="xtal",
            pins=[
                PinDef("1", "X1", "C5_XTAL_P", "passive"),
                PinDef("2", "GND1", "GND", "power_in"),
                PinDef("3", "X2", "C5_XTAL_N", "passive"),
                PinDef("4", "GND2", "GND", "power_in"),
            ],
        ),
        CompDef(
            "SW_EVQ_H", "EVQP7A01P", "SW_Side_Tactile", "EVQP7A01P", "C79167",
            60.6, 13.0, rot=90.0, height_mm=1.35, body_w=3.5, body_h=2.9, category="sw",
            pins=[
                PinDef("1", "1", "BTN_TEST_N", "passive"),
                PinDef("1B", "1'", "BTN_TEST_N", "passive"),
                PinDef("2", "2", "GND", "passive"),
                PinDef("2B", "2'", "GND", "passive"),
            ],
        ),
        CompDef(
            "U_DEC_NEX", "74LVC1G19GW,125", "SC-70-6", "74LVC1G19GW,125", "C148208",
            55.0, 38.0, height_mm=1.10, body_w=2.0, body_h=1.25, category="ic",
            pins=[
                PinDef("1", "A", "SEL_A", "input"), PinDef("2", "GND", "GND", "power_in"),
                PinDef("3", "E#", "GND", "input"), PinDef("4", "2Y#", "CS1_N", "output"),
                PinDef("5", "VCC", "VDD_3V3", "power_in"), PinDef("6", "1Y#", "CS0_N", "output"),
            ],
        ),
        CompDef(
            "Q_DUAL_I", "2N7002DW-7-F", "SOT-363", "2N7002DW-7-F", "C83571",
            50.0, 35.0, height_mm=1.10, body_w=2.0, body_h=1.25, category="fet",
            pins=[
                PinDef("1", "S1", "GND", "passive"), PinDef("2", "G1", "SEL_A", "input"),
                PinDef("3", "D2", "CS1_N", "passive"), PinDef("4", "S2", "GND", "passive"),
                PinDef("5", "G2", "SEL_A", "input"), PinDef("6", "D1", "CS0_N", "passive"),
            ],
        ),
        CompDef(
            "Q_ESD_I", "2N7002K-T1-GE3", "SOT-23", "2N7002K-T1-GE3", "C81445",
            50.0, 38.5, height_mm=1.12, body_w=2.9, body_h=1.3, category="fet",
            pins=[
                PinDef("1", "G", "SEL_A", "input"),
                PinDef("2", "S", "GND", "passive"),
                PinDef("3", "D", "CS0_N", "passive"),
            ],
        ),
    ])
    b_revg.net_conns["EPD_RESE"] = [
        {"ref": "R_ESE_SSD", "pin": "1", "pin_name": "1", "etype": "passive", "dnp": False, "category": "res"},
    ]
    ora_revg = verify_against_pinout_oracle(b_revg)
    assert ora_revg["pass"], f"Rev G/H SN74LVC74ABQAR / SN74LVC1G19DCKR / SN74LVC1G125DCKR / X201648MSB4SI / EVQ-P7A01P oracle check failed: {ora_revg}"
    # Verify wrong footprint on SN74LVC1G125DCKR is rejected by oracle
    b_revh_bad = copy.deepcopy(b_revg)
    for c in b_revh_bad.comps:
        if c.ref == "U_EPD_BUF_H":
            c.footprint = "X2SON-5_0.8x0.8mm"
    assert not verify_against_pinout_oracle(b_revh_bad)["pass"], "Oracle failed to reject SN74LVC1G125DCKR on wrong footprint!"
    d_revg = run_physical_drc(b_revg)
    assert d_revg["violation_counts"].get("missing_solder_jumper_bridge", 0) == 0
    assert d_revg["violation_counts"].get("missing_r_ese_shunt", 0) == 0

    # =========================================================================
    # ADVERSARIAL NEGATIVE MUTATION TESTS (PROVE ZERO CHEATS!)
    # =========================================================================
    print("[5/5] Running 31 adversarial negative mutation tests to prove DRC/Gerber-Netlist/KiCad/ERC/Circuit catches EVERY defect...")

    # Mutation 1A: Delete one signal net's segments & vias -> connectivity BFS MUST catch completely unrouted!
    b1 = copy.deepcopy(board)
    b1.segments = [seg for seg in b1.segments if seg["net"] != "C5_UART_TX"]
    b1.vias = [v for v in b1.vias if v["net"] != "C5_UART_TX"]
    c1 = verify_copper_connectivity(b1)
    assert not c1["pass"] and "C5_UART_TX" in c1["completely_unrouted_nets"], f"Mutation 1A failed: {c1}"

    # Mutation 1B: Delete a single segment of a net -> connectivity BFS MUST catch partially unrouted & floating ends!
    b1b = copy.deepcopy(board)
    rm_idx = next(i for i, seg in enumerate(b1b.segments) if seg["net"] == "C5_UART_TX")
    b1b.segments.pop(rm_idx)
    c1b = verify_copper_connectivity(b1b)
    assert not c1b["pass"] and ("C5_UART_TX" in c1b["partially_unrouted_nets"] or c1b["floating_endpoint_count"] > 0), (
        f"Mutation 1B failed: {c1b}"
    )

    # Mutation 2: Inject a same-layer crossing short between two diff nets -> physical DRC MUST fail!
    b2 = copy.deepcopy(board)
    s_ref = next(seg for seg in b2.segments if seg["net"] == "C5_UART_TX")
    mx, my = (s_ref["x1"] + s_ref["x2"]) / 2.0, (s_ref["y1"] + s_ref["y2"]) / 2.0
    b2.segments.append({
        "net": "C5_UART_RX", "net_id": b2.net_ids["C5_UART_RX"],
        "x1": mx - 0.5, "y1": my - 0.5, "x2": mx + 0.5, "y2": my + 0.5,
        "width": 0.14, "layer": s_ref["layer"], "group": "injected_short",
    })
    d2 = run_physical_drc(b2)
    assert not d2["pass"] and d2["violation_counts"].get("segment_diff_net_clearance", 0) > 0, "Mutation 2 failed to catch crossing short!"

    # Mutation 3: Strip %LPC*% antipads from In1_GND.g1 on disk -> Gerber read-back MUST fail!
    in1_path = SCRATCH_OUT / "cam" / manifest["gerber_files"]["In1.Cu"]
    orig_in1 = in1_path.read_text(encoding="utf-8")
    try:
        in1_path.write_text(orig_in1.replace("%LPC*%", "G04 STRIPPED*"), encoding="utf-8")
        g3 = verify_gerbers_from_disk(board, SCRATCH_OUT)
        assert not g3["pass"] and g3["issue_counts"].get("missing_gerber_lpc_antipad", 0) > 0, "Mutation 3 failed to catch stripped LPC antipads!"
    finally:
        in1_path.write_text(orig_in1, encoding="utf-8")

    # Mutation 4: Inject silkscreen line over a copper pad in F_SilkS.gto -> Gerber read-back MUST fail!
    fsilk_path = SCRATCH_OUT / "cam" / manifest["gerber_files"]["F.SilkS"]
    orig_fsilk = fsilk_path.read_text(encoding="utf-8")
    try:
        u1_pad = next(bp for bp in board.pads if bp.ref == "U1" and not bp.is_paste_window)
        gx = int(round(u1_pad.bx * 1_000_000))
        gy = int(round((45.5 - u1_pad.by) * 1_000_000))
        injected = f"D10*\nX{gx-500000}Y{gy}D02*\nX{gx+500000}Y{gy}D01*\nM02*\n"
        fsilk_path.write_text(orig_fsilk.replace("M02*", injected), encoding="utf-8")
        g4 = verify_gerbers_from_disk(board, SCRATCH_OUT)
        assert not g4["pass"] and g4["issue_counts"].get("gerber_silk_pad_hits", 0) > 0, "Mutation 4 failed to catch silk-on-pad hit!"
    finally:
        fsilk_path.write_text(orig_fsilk, encoding="utf-8")

    # Mutation 5: Inject banned ESP32-C5-NR4 MPN -> Oracle check MUST fail!
    b5 = copy.deepcopy(board)
    for c in b5.comps:
        if c.ref == "U_WIFI":
            c.mpn = "ESP32-C5-NR4"
    o5 = verify_against_pinout_oracle(b5)
    assert not o5["pass"] and o5["error_count"] > 0, "Mutation 5 failed to catch banned MPN!"

    # Mutation 6: Remove GND PWR_FLAG -> ERC matrix MUST fail!
    b6 = copy.deepcopy(board)
    b6.net_conns["GND"] = [cn for cn in b6.net_conns["GND"] if cn["etype"] != "power_out"]
    e6 = run_erc_matrix(b6)
    assert not e6["pass"] and any(er["rule"] == "power_pin_not_driven" for er in e6["errors"]), "Mutation 6 failed to catch undriven power pin!"

    # Mutation 7: Inject illegal blind via OFF a WLCSP-71 ball center -> DRC MUST reject invalid_blind_buried_via!
    b7 = copy.deepcopy(board)
    b7.vias.append({
        "net": "VDD_3V3", "net_id": b7.net_ids["VDD_3V3"],
        "x": 45.0, "y": 30.0, "drill": 0.10, "size": 0.20,
        "layers": ["F.Cu", "In1.Cu"], "kind": "illegal_blind",
    })
    d7 = run_physical_drc(b7)
    assert not d7["pass"] and d7["violation_counts"].get("invalid_blind_buried_via", 0) > 0, "Mutation 7 failed to reject off-WLCSP blind via!"

    # Mutation 8 (NEW-CRIT-01): Strip pad rotation angle from rotated footprint in .kicad_pcb -> S-exp parser MUST fail!
    pcb_path = SCRATCH_OUT / manifest["kicad_pcb"]
    orig_pcb = pcb_path.read_text(encoding="utf-8")
    try:
        # Strip ` 90.0` from pad `(at lx ly 90.0)` lines inside .kicad_pcb (reproducing the exact Rev E NEW-CRIT-01 bug!)
        mut_pcb = re.sub(r'(\(pad "[^"]+" [^\n]+\(at -?[0-9.]+ -?[0-9.]+) 90\.0(\))', r'\1\2', orig_pcb)
        assert mut_pcb != orig_pcb, "Expected 90.0 deg rotated pads in .kicad_pcb!"
        pcb_path.write_text(mut_pcb, encoding="utf-8")
        k8 = verify_kicad_pcb_from_disk(board, pcb_path)
        assert (
            not k8["pass"]
            and k8["issue_counts"].get("kicad_pcb_pad_rotation_divergence", 0) > 0
            and k8["issue_counts"].get("kicad_pcb_intra_pad_overlap", 0) > 0
        ), f"Mutation 8 failed to catch stripped .kicad_pcb pad rotation & intra-pad shorts: {k8}"
    finally:
        pcb_path.write_text(orig_pcb, encoding="utf-8")

    # Mutation 9 (REV2-C05): Invert Y-axis sign on global_labels in .kicad_sch -> disk ERC parser MUST fail!
    sch_path = SCRATCH_OUT / manifest["kicad_sch"]
    orig_sch = sch_path.read_text(encoding="utf-8")
    try:
        # Shift one global_label Y by +5.08 mm (mimicking Y-axis inversion on a multi-pin symbol!)
        m_lbl = re.search(r'\(global_label "([^"]+)" \(shape bidirectional\) \(at ([0-9.-]+) ([0-9.-]+) 180\)', orig_sch)
        assert m_lbl is not None
        bad_y = round(float(m_lbl.group(3)) + 5.08, 2)
        mut_sch = orig_sch[:m_lbl.start(3)] + f"{bad_y:.2f}" + orig_sch[m_lbl.end(3):]
        sch_path.write_text(mut_sch, encoding="utf-8")
        e9 = run_erc_matrix(board, sch_path=sch_path)
        assert not e9["pass"] and any(
            er["rule"] in ("sch_unconnected_pin", "sch_dangling_label", "sch_net_parity_mismatch")
            for er in e9["errors"]
        ), f"Mutation 9 failed to catch Y-inverted .kicad_sch label: {e9}"
    finally:
        sch_path.write_text(orig_sch, encoding="utf-8")

    # Mutation 10 (NEW-CRIT-02): Inject single-drill skip blind via F.Cu->In3.Cu ON a U1 WLCSP ball -> MUST reject invalid_skip_via!
    b10 = copy.deepcopy(board)
    u1_c3 = next(bp for bp in b10.pads if bp.ref == "U1" and bp.num == "C3")
    b10.vias.append({
        "net": u1_c3.net, "net_id": u1_c3.net_id,
        "x": u1_c3.bx, "y": u1_c3.by, "drill": 0.10, "size": 0.20,
        "layers": ["F.Cu", "In3.Cu"], "kind": "illegal_skip_F_In3",
    })
    d10 = run_physical_drc(b10)
    assert not d10["pass"] and d10["violation_counts"].get("invalid_skip_via", 0) > 0, (
        f"Mutation 10 failed to reject F.Cu->In3.Cu skip blind via: {d10['violation_counts']}"
    )

    # Mutation 11 (NEW-HIGH-01): Inject USB differential pair skew > 0.60 mm -> MUST reject diff_pair_skew_exceeded!
    b11 = copy.deepcopy(board)
    b11.segments.append({
        "net": "USBC_P", "net_id": b11.net_ids["USBC_P"],
        "x1": 31.0, "y1": 21.0, "x2": 32.5, "y2": 21.0,
        "width": 0.14, "layer": "In2.Cu", "group": "usb_diff_90r",
    })
    d11 = run_physical_drc(b11)
    assert not d11["pass"] and d11["violation_counts"].get("diff_pair_skew_exceeded", 0) > 0, (
        f"Mutation 11 failed to reject USB skew > 0.60 mm: {d11['violation_counts']}"
    )

    # Mutation 12 (REV2-C06): Swap TPS62825 L_B33 to 2.2 uH & C_B33_FF to 22 pF -> circuit audit MUST fail!
    b12 = copy.deepcopy(board)
    for c in b12.comps:
        if c.ref == "L_B33":
            c.value, c.mpn = "2.2uH", "DFE252012F-2R2M"
        elif c.ref == "C_B33_FF":
            c.value, c.nom_cap_uf = "22pF", 0.000022
    ck12 = verify_schematic_circuit_rules(b12)
    rules12 = {e["rule"] for e in ck12["errors"]}
    assert not ck12["pass"] and "tps62825_invalid_inductor" in rules12 and "tps62825_invalid_cff" in rules12, (
        f"Mutation 12 failed to catch bad TPS62825 inductor/C_FF: {ck12}"
    )

    # Mutation 13 (REV2-C01): Inject unisolated 0V switched-domain IC (VDD_3V3_PSRAM) wired to AON VDD_3V3 pull-up -> MUST fail!
    b13 = copy.deepcopy(board)
    b13.comps.append(CompDef(
        "U_PSRAM_BAD", "APS6404L", "USON-8-1EP_3x2mm_P0.5mm", "APS6404L-3SQR-ZR", "C3040877",
        28.0, 28.0, category="ic",
        pins=[
            PinDef("4", "VSS", "GND", "power_in"),
            PinDef("8", "VDD", "VDD_3V3_PSRAM", "power_in"),
            PinDef("2", "SO", "I2C0_SDA", "bidirectional"),  # Directly shares AON VDD_3V3-pulled-up net!
        ],
    ))
    ck13 = verify_schematic_circuit_rules(b13)
    rules13 = {e["rule"] for e in ck13["errors"]}
    assert not ck13["pass"] and ("power_domain_backfeed_pullup" in rules13 or "power_domain_backfeed_direct_io" in rules13), (
        f"Mutation 13 failed to catch 0V power-domain back-feed: {ck13}"
    )

    # Mutation 14 (LAY-42): Rotate a populated MLCC perpendicular (> 23 deg) to nearest edge -> MUST reject mlcc_edge_orientation!
    b14 = copy.deepcopy(board)
    for c in b14.comps:
        if c.ref == "C_HV_BULK":
            c.rot = (c.rot + 90.0) % 180.0
    d14 = run_physical_drc(b14)
    assert not d14["pass"] and d14["violation_counts"].get("mlcc_edge_orientation", 0) > 0, (
        f"Mutation 14 failed to reject non-parallel MLCC orientation: {d14['violation_counts']}"
    )

    # Mutation 15 (Non-WLCSP board): On a board with wlcsp_refs=[], even an adjacent L1-L2 microvia MUST be rejected!
    b15 = copy.deepcopy(board)
    b15.config.wlcsp_refs = []
    d15 = run_physical_drc(b15)
    assert not d15["pass"] and d15["violation_counts"].get("invalid_blind_buried_via", 0) > 0, (
        f"Mutation 15 failed to reject microvias on non-WLCSP board: {d15['violation_counts']}"
    )

    # Mutation 16 (Rev G IPC-7351B Courtyard Gate): With enforce_ipc7351b_courtyards=True,
    # two 0402 parts whose pads do NOT collide (gap=+0.12 mm) but whose Level B courtyards overlap (-0.18 mm) MUST FAIL!
    b16 = copy.deepcopy(board)
    b16.config.enforce_ipc7351b_courtyards = True
    b16.comps.append(CompDef(
        "R_CRTYD_A", "10k", "0402", "RC0402FR-0710KL", "C60490",
        10.0, 20.0, rot=0.0, layer="B.Cu", height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "VDD_3V3", "passive"), PinDef("2", "2", "GND", "passive")],
    ))
    b16.comps.append(CompDef(
        "R_CRTYD_B", "10k", "0402", "RC0402FR-0710KL", "C60490",
        11.60, 20.0, rot=0.0, layer="B.Cu", height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "VDD_3V3", "passive"), PinDef("2", "2", "GND", "passive")],
    ))
    d16 = run_physical_drc(b16)
    crtyd_ov = d16["violations_sample"].get("ipc7351b_courtyard_overlap", [])
    assert not d16["pass"] and d16["violation_counts"].get("ipc7351b_courtyard_overlap", 0) > 0 and any(
        {v["ref1"], v["ref2"]} == {"R_CRTYD_A", "R_CRTYD_B"} and v["crtyd_gap_mm"] < -0.15
        for v in crtyd_ov
    ), f"Mutation 16 failed to catch IPC-7351B courtyard overlap: {d16['violation_counts']} {crtyd_ov}"

    # Mutation 17 (Board 1 Rev G P08): TPS22919DCKR on Board 1 (U1 Baochip-1x present) with 3.3 kOhm PD (> 1.5 kOhm)
    # on U_WIFI_SW.3 (ON) MUST be caught by verify_schematic_circuit_rules(); swapping to 1.0 kOhm MUST pass!
    b17 = copy.deepcopy(board)
    b17.comps.append(CompDef(
        "U_WIFI_SW", "TPS22919DCKR", "SC-70-6", "TPS22919DCKR", "C_TPS22919",
        25.0, 17.0, height_mm=1.10, body_w=2.0, body_h=1.25, category="ic",
        pins=[
            PinDef("1", "IN", "VDD_3V3", "power_in"),
            PinDef("2", "GND", "GND", "power_in"),
            PinDef("3", "ON", "WIFI_SW_ON", "input"),
            PinDef("4", "NC", "NC_WIFISW4", "no_connect"),
            PinDef("5", "QOD", "VDD_3V3_WIFI", "passive"),
            PinDef("6", "VOUT", "VDD_3V3_WIFI", "power_out"),
        ],
    ))
    b17.comps.append(CompDef(
        "R_WIFI_ON_PD", "3.3k", "0402", "RC0402FR-073K3L", "C_3K3",
        25.0, 19.0, height_mm=0.35, body_w=1.0, body_h=0.5, category="res",
        pins=[PinDef("1", "1", "WIFI_SW_ON", "passive"), PinDef("2", "2", "GND", "passive")],
    ))
    ck17_bad = verify_schematic_circuit_rules(b17)
    rules17 = {e["rule"] for e in ck17_bad["errors"]}
    assert not ck17_bad["pass"] and "tps22919_baochip_por_pulldown_too_high" in rules17, (
        f"Mutation 17 failed to catch 3.3 kOhm TPS22919 PD on Board 1: {ck17_bad}"
    )
    # Fix pulldown to 1.0 kOhm -> MUST pass!
    for c in b17.comps:
        if c.ref == "R_WIFI_ON_PD":
            c.value = "1.0k"
    ck17_good = verify_schematic_circuit_rules(b17)
    assert ck17_good["pass"], f"Mutation 17 valid 1.0 kOhm PD unexpectedly failed: {ck17_good}"

    # Mutation 18 (Rev H Zero-Signal-VIP Gate): Inject a stray same-net via touching a signal pad
    # -> prove enforce_zero_signal_vip=True catches stray_signal_via_in_pad as a HARD physical_drc error!
    b18 = copy.deepcopy(board)
    b18.config.enforce_zero_signal_vip = True
    sig_pad = next(bp for bp in b18.pads if bp.ref == "R_SCL_PU" and bp.num == "2" and not bp.is_paste_window)
    b18.vias.append({
        "net": sig_pad.net, "net_id": sig_pad.net_id,
        "x": round(sig_pad.bx + 0.15, 4), "y": sig_pad.by,
        "drill": 0.20, "size": 0.40,
        "layers": ["F.Cu", "B.Cu"], "kind": "injected_stray_vip",
    })
    d18 = run_physical_drc(b18)
    assert (
        not d18["pass"]
        and d18["violation_counts"].get("stray_signal_via_in_pad", 0) > 0
        and d18["vip_audit"]["stray_signal_vip_count"] > 0
        and any(v["pad"] == "R_SCL_PU.2" for v in d18["vip_audit"]["stray_signal_vips"])
    ), f"Mutation 18 failed to catch stray_signal_via_in_pad: {d18['violation_counts']} {d18['vip_audit']}"

    # Mutation 19 (Rev H Triple-Fab PTH Via-Size Gate): Inject a 0.15/0.30 mm non-WLCSP PTH via
    # -> prove min_pth_drill_mm=0.20, min_pth_pad_mm=0.40, min_pth_annular_ring_mm=0.10 catches it!
    b19 = copy.deepcopy(board)
    b19.config.min_pth_drill_mm = 0.20
    b19.config.min_pth_pad_mm = 0.40
    b19.config.min_pth_annular_ring_mm = 0.10
    b19.vias.append({
        "net": "VDD_3V3", "net_id": b19.net_ids["VDD_3V3"],
        "x": 52.0, "y": 21.2,
        "drill": 0.15, "size": 0.30,
        "layers": ["F.Cu", "B.Cu"], "kind": "injected_sub_0p20_0p40_pth",
    })
    d19 = run_physical_drc(b19)
    assert (
        not d19["pass"]
        and d19["violation_counts"].get("pth_via_size_violation", 0) > 0
        and d19["pth_via_audit"]["non_wlcsp_count_under_0p40_pad"] > 0
        and d19["pth_via_audit"]["non_wlcsp_min_pth_drill_mm"] <= 0.15 + 1e-4
        and d19["pth_via_audit"]["non_wlcsp_min_pth_pad_mm"] <= 0.30 + 1e-4
    ), f"Mutation 19 failed to catch 0.15/0.30 mm PTH via: {d19['violation_counts']} {d19['pth_via_audit']}"

    # Mutation 20 (R1-C01 / R2-C1): Inject a post-%LPC% %LPD*% thermal-spoke draw in F_Cu.gtl
    # bridging U_WIFI.2 (GND) onto U_WIFI.1 (VDD_3V3) -> 6L Gerber polygon netlist extractor MUST catch short!
    fcu_path = SCRATCH_OUT / "cam" / manifest["gerber_files"]["F.Cu"]
    orig_fcu = fcu_path.read_text(encoding="utf-8")
    try:
        p_gnd = next(bp for bp in board.pads if bp.ref == "U_WIFI" and bp.num == "2" and not bp.is_paste_window)
        p_vdd = next(bp for bp in board.pads if bp.ref == "U_WIFI" and bp.num == "1" and not bp.is_paste_window)
        gx1, gy1 = int(round(p_gnd.bx * 1_000_000)), int(round((45.5 - p_gnd.by) * 1_000_000))
        gx2, gy2 = int(round(p_vdd.bx * 1_000_000)), int(round((45.5 - p_vdd.by) * 1_000_000))
        # Find an existing circular aperture D-code (e.g. D10*) to stroke the blind post-%LPC% spoke
        m_ap = re.search(r"%ADD(\d+)C,", orig_fcu)
        ap_d = m_ap.group(1) if m_ap else "10"
        spoke_inj = f"%LPD*%\nD{ap_d}*\nX{gx1}Y{gy1}D02*\nX{gx2}Y{gy2}D01*\nM02*"
        fcu_path.write_text(orig_fcu.replace("M02*", spoke_inj), encoding="utf-8")
        gn20 = extract_and_verify_gerber_netlist(SCRATCH_OUT / "cam", board)
        assert (
            not gn20["pass"]
            and any("GND" in grp and "VDD_3V3" in grp for grp in gn20["gerber_shorted_nets"])
        ), f"Mutation 20 failed to catch post-%LPC% Gerber thermal-spoke short: {gn20}"
    finally:
        fcu_path.write_text(orig_fcu, encoding="utf-8")

    # Mutation 21 (R1-H04 / R2-H1): Inject a 0.040 mm teardrop clearance violation on F_Cu.gtl
    # (G36/G37 %LPD*% copper triangle attached to U_WIFI.11 C5_SPI_MISO encroaching to 0.040 mm of U_WIFI.12 C5_SPI_MOSI)
    # -> 6L Gerber polygon netlist extractor MUST catch gerber_min_diff_net_clearance_mm < 0.095 mm!
    try:
        p_a = next(bp for bp in board.pads if bp.ref == "U_WIFI" and bp.num == "11" and not bp.is_paste_window)
        p_b = next(bp for bp in board.pads if bp.ref == "U_WIFI" and bp.num == "12" and not bp.is_paste_window)
        # U_WIFI left edge: p_a and p_b are at identical X, separated vertically by 0.40 mm pitch (0.20 mm pad height -> 0.20 mm gap).
        # Extend a teardrop triangle from p_a's center toward p_b stopping 0.040 mm short of p_b's copper edge!
        dir_y = 1.0 if p_b.by > p_a.by else -1.0
        tip_y = p_b.by - dir_y * (p_b.h / 2.0 + 0.040)
        pts_td21 = [
            (p_a.bx - 0.12, p_a.by),
            (p_a.bx + 0.12, p_a.by),
            (p_a.bx, tip_y),
        ]
        g36_lines = ["%LPD*%", "G36*"]
        for idx_pt, (tx, ty) in enumerate(pts_td21 + [pts_td21[0]]):
            gx_t = int(round(tx * 1_000_000))
            gy_t = int(round((45.5 - ty) * 1_000_000))
            op_t = "D02*" if idx_pt == 0 else "D01*"
            g36_lines.append(f"X{gx_t}Y{gy_t}{op_t}")
        g36_lines.extend(["G37*", "M02*"])
        fcu_path.write_text(orig_fcu.replace("M02*", "\n".join(g36_lines)), encoding="utf-8")
        gn21 = extract_and_verify_gerber_netlist(SCRATCH_OUT / "cam", board)
        assert (
            not gn21["pass"]
            and len(gn21["gerber_shorted_nets"]) == 0
            and gn21["gerber_min_diff_net_clearance_mm"] is not None
            and 0.030 <= gn21["gerber_min_diff_net_clearance_mm"] <= 0.050
        ), f"Mutation 21 failed to catch 0.040 mm Gerber teardrop clearance violation: {gn21}"
    finally:
        fcu_path.write_text(orig_fcu, encoding="utf-8")

    # Mutation 22 (R2-H4): Rotate SW_PWR inward (`rot=0.0` at (55.0, 2.5), pointing +y into board interior!)
    # -> `switch_knob_audit` in `run_physical_drc()` MUST catch `switch_actuator_facing_inward`!
    b22 = copy.deepcopy(board)
    for c in b22.comps:
        if c.ref == "SW_PWR":
            c.rot = 0.0
    d22 = run_physical_drc(b22)
    assert (
        not d22["pass"]
        and d22["violation_counts"].get("switch_actuator_facing_inward", 0) > 0
        and not d22["switch_knob_audit"]["pass"]
        and any(sw["ref"] == "SW_PWR" and sw["t_edge_mm"] > 2.60 for sw in d22["switch_knob_audit"]["switches"])
    ), f"Mutation 22 failed to catch inward-facing SW_PWR actuator: {d22['violation_counts']} {d22['switch_knob_audit']}"

    # Mutation 23 (Rev J Dangling Stub Via & Orphan Copper Island Gate):
    # (a) Inject an isolated dangling `VDD_3V3` stub via in an empty board area + an unpadded orphan copper
    #     island in `F_Cu.gtl` -> `extract_and_verify_gerber_netlist()` MUST catch BOTH `gerber_dangling_vias`
    #     AND `gerber_orphan_islands`!
    # (b) Run `prune_dangling_plane_vias_and_islands()` on the mutated board and verify it prunes the dangling stub via!
    try:
        b23 = copy.deepcopy(board)
        b23.vias.append({
            "net": "VDD_3V3", "net_id": b23.net_ids["VDD_3V3"],
            "x": 16.0, "y": 28.0,
            "drill": 0.20, "size": 0.40,
            "layers": ["F.Cu", "B.Cu"], "kind": "injected_dangling_stub_via",
        })
        # Inject an unanchored 0.36 mm^2 (0.60 x 0.60 mm) orphan copper square in F_Cu.gtl at (16.0, 31.0) inside GT911 COF F.Cu clear area!
        ox0, oy0, ox1, oy1 = 15.70, 30.70, 16.30, 31.30
        orphan_pts = [(ox0, oy0), (ox1, oy0), (ox1, oy1), (ox0, oy1), (ox0, oy0)]
        g36_orphan = ["%LPD*%", "G36*"]
        for idx_o, (px_o, py_o) in enumerate(orphan_pts):
            gxo = int(round(px_o * 1_000_000))
            gyo = int(round((45.5 - py_o) * 1_000_000))
            g36_orphan.append(f"X{gxo}Y{gyo}{'D02*' if idx_o == 0 else 'D01*'}")
        g36_orphan.extend(["G37*", "M02*"])
        fcu_path.write_text(orig_fcu.replace("M02*", "\n".join(g36_orphan)), encoding="utf-8")
        gn23 = extract_and_verify_gerber_netlist(SCRATCH_OUT / "cam", b23)
        assert (
            not gn23["pass"]
            and len(gn23["gerber_dangling_vias"]) > 0
            and any(abs(dv["x"] - 16.0) < 0.05 and abs(dv["y"] - 28.0) < 0.05 for dv in gn23["gerber_dangling_vias"])
            and len(gn23["gerber_orphan_islands"]) > 0
            and any(oi["layer"] == "F.Cu" and 0.30 <= oi["area_mm2"] <= 0.42 for oi in gn23["gerber_orphan_islands"])
        ), f"Mutation 23 failed to catch dangling stub via & orphan copper island: {gn23}"
        pstats23 = prune_dangling_plane_vias_and_islands(b23)
        assert pstats23["pruned_dangling_vias"] >= 1 and not any(
            abs(v["x"] - 16.0) < 0.05 and abs(v["y"] - 28.0) < 0.05 for v in b23.vias
        ), f"prune_dangling_plane_vias_and_islands failed to remove dangling stub via: {pstats23}"
    finally:
        fcu_path.write_text(orig_fcu, encoding="utf-8")

    # Mutation 24 (Rev J Strict 80-Column IPC-D-356A Column-Shift & True Soldermask S3 Gate):
    # Corrupt `IPC-D-356.ipc` on disk with (1) a 7-char shifted `VIA    -` record AND (2) wrong `S2` code
    # on a standard tented `S3` routing via -> `verify_ipc_d_356a_from_disk()` & `verify_gerbers_from_disk()`
    # MUST catch BOTH `column_error_count > 0` AND `mask_mismatch_count > 0`!
    ipc_path_24 = SCRATCH_OUT / "cam" / manifest["ipc356_file"]
    orig_ipc_24 = ipc_path_24.read_text(encoding="utf-8")
    try:
        ipc_lines_24 = orig_ipc_24.splitlines()
        shifted_done = False
        wrong_s2_done = False
        mut_lines_24 = []
        for ln24 in ipc_lines_24:
            if not shifted_done and ln24.startswith("317") and ln24[20:27] == "VIA   -":
                # Shift column 27 dash by +1 char ("VIA    -"), corrupting 75-col fixed-column alignment!
                ln24 = ln24[:20] + "VIA    -" + ln24[28:]
                shifted_done = True
            elif not wrong_s2_done and ln24.startswith("317") and ln24[20:27] == "VIA   -" and ln24.endswith(" S3"):
                # Flip tented via S3 -> S2 (falsely claiming top soldermask opening!)
                ln24 = ln24[:-3] + " S2"
                wrong_s2_done = True
            mut_lines_24.append(ln24)
        assert shifted_done and wrong_s2_done, "Could not locate two tented VIA records in IPC-D-356.ipc for Mutation 24!"
        ipc_path_24.write_text("\n".join(mut_lines_24) + "\n", encoding="utf-8")
        parsed_g24 = {
            mlay: parse_gerber(SCRATCH_OUT / "cam" / manifest["gerber_files"][mlay])
            for mlay in ("F.Mask", "B.Mask")
        }
        ipc_res_24 = verify_ipc_d_356a_from_disk(board, ipc_path_24, parsed_g24)
        assert (
            not ipc_res_24["pass"]
            and ipc_res_24["column_error_count"] >= 1
            and ipc_res_24["mask_mismatch_count"] >= 1
        ), f"Mutation 24 failed to catch shifted VIA column & wrong S2-on-tented-via code: {ipc_res_24}"
        g24 = verify_gerbers_from_disk(board, SCRATCH_OUT)
        assert not g24["pass"] and g24["issue_counts"].get("invalid_ipc356_netlist", 0) >= 1, (
            f"verify_gerbers_from_disk failed to reject corrupted IPC-D-356A: {g24['issue_counts']}"
        )
    finally:
        ipc_path_24.write_text(orig_ipc_24, encoding="utf-8")

    # Mutation 25 (Rev K Official 65-Pin QFN_TT_IHP_REV25A U_TT Oracle & R1-L16 Single-Layer Stub PTH Via Pruner Gate):
    # (a) Construct a valid 65-pin QFN_TT_IHP_REV25A U_TT component -> verify_against_pinout_oracle() MUST pass (0 errors).
    # (b) Put VDD_3V3 on Pin 8 (internal IOVSS tie TT_PAD_NC = IOPadIOVss!) -> oracle MUST catch & reject Pin 8 != GND!
    # (c) Float Pin 4 (ctl[3] unused CMOS IOPadIn -> NC_UTT_4!) -> oracle MUST catch & reject floating CMOS input Pin 4!
    # (d) Short two analog pins (19 & 20) to same NC net OR put VDD_3V3 on Pin 30 (VDD_Core 1.25V) -> oracle MUST reject!
    # (e) Inject a single-layer-only stub PTH via + dead-end In2.Cu segment (R1-L16) -> prune_dangling_plane_vias_and_islands()
    #     MUST prune BOTH the single-layer stub PTH via AND its dead-end stub segment cleanly!
    utt_valid_pins = [
        PinDef("1",  "CTRL_ENA",       "TT_CTRL_ENA",     "input"),
        PinDef("2",  "CTRL_SEL_INC",   "TT_SEL_INC",      "input"),
        PinDef("3",  "CTRL_SEL_RST_N", "TT_SEL_RST_N",    "input"),
        PinDef("4",  "CTL3_GND",       "GND",             "input"),
        PinDef("5",  "CTL4_GND",       "GND",             "input"),
        PinDef("6",  "CTL5_GND",       "GND",             "input"),
        PinDef("7",  "IOVSS_7",        "GND",             "power_in"),
        PinDef("8",  "IOVSS_8",        "GND",             "power_in"),
        PinDef("9",  "UO_OUT0",        "TT_EPD_DC_N",     "output"),
        PinDef("10", "UO_OUT1",        "TT_EPD_RST_N",    "output"),
        PinDef("11", "UO_OUT2",        "TT_I2C_SCL_DRV",  "output"),
        PinDef("12", "UO_OUT3",        "TT_I2C_SDA_DRV",  "output"),
        PinDef("13", "UO_OUT4",        "TT_UART_TX",      "output"),
        PinDef("14", "UO_OUT5",        "TT_SPI_DEV_SEL",  "output"),
        PinDef("15", "UO_OUT6",        "NC_TT_UO6",       "no_connect"),
        PinDef("16", "UO_OUT7",        "TT_FL_DAC_PWM",   "output"),
        PinDef("17", "VDD_IO_17",      "VDD_3V3",         "power_in"),
        PinDef("18", "GND_IO_18",      "GND",             "power_in"),
        PinDef("19", "ANALOG_0",       "NC_UTT_19",       "no_connect"),
        PinDef("20", "ANALOG_1",       "NC_UTT_20",       "no_connect"),
        PinDef("21", "ANALOG_2",       "NC_UTT_21",       "no_connect"),
        PinDef("22", "ANALOG_3",       "NC_UTT_22",       "no_connect"),
        PinDef("23", "VAA_ANALOG_23",  "VDD_3V3",         "power_in"),
        PinDef("24", "GND_ANALOG_24",  "GND",             "power_in"),
        PinDef("25", "ANALOG_4",       "NC_UTT_25",       "no_connect"),
        PinDef("26", "ANALOG_5",       "NC_UTT_26",       "no_connect"),
        PinDef("27", "ANALOG_6",       "NC_UTT_27",       "no_connect"),
        PinDef("28", "ANALOG_7",       "NC_UTT_28",       "no_connect"),
        PinDef("29", "GND_CORE_29",    "GND",             "power_in"),
        PinDef("30", "VDD_CORE_30",    "VDD_1V25_TT",     "power_in"),
        PinDef("31", "GND_IO_31",      "GND",             "power_in"),
        PinDef("32", "VDD_IO_32",      "VDD_3V3",         "power_in"),
        PinDef("33", "UIO0",           "TT_FLASH_CS0_N",  "bidirectional"),
        PinDef("34", "UIO1",           "TT_QSPI_SD0_IC",  "bidirectional"),
        PinDef("35", "UIO2",           "TT_QSPI_SD1_IC",  "bidirectional"),
        PinDef("36", "UIO3",           "TT_QSPI_SCK_IC",  "bidirectional"),
        PinDef("37", "UIO4",           "TT_QSPI_SD2_IC",  "bidirectional"),
        PinDef("38", "UIO5",           "TT_QSPI_SD3_IC",  "bidirectional"),
        PinDef("39", "UIO6",           "TT_PSRAM_CS1_N",  "bidirectional"),
        PinDef("40", "UIO7",           "TT_RAW_CS2_N",    "bidirectional"),
        PinDef("41", "UI_IN0",         "EPD_BUSY",        "input"),
        PinDef("42", "UI_IN1",         "I2C0_SDA",        "input"),
        PinDef("43", "UI_IN2",         "GND",             "input"),
        PinDef("44", "UI_IN3",         "TT_WAKE_INT_N",   "input"),
        PinDef("45", "UI_IN4",         "TT_UART_RX",      "input"),
        PinDef("46", "UI_IN5",         "TT_SYS_FAULT_IN", "input"),
        PinDef("47", "UI_IN6",         "GND",             "input"),
        PinDef("48", "UI_IN7",         "GND",             "input"),
        PinDef("49", "U_RST_N",        "TT_RST_N",        "input"),
        PinDef("50", "U_CLK",          "TT_CLK_48M",      "input"),
        PinDef("51", "GND_IO_51",      "GND",             "power_in"),
        PinDef("52", "VDD_IO_52",      "VDD_3V3",         "power_in"),
        PinDef("53", "ANALOG_8",       "NC_UTT_53",       "no_connect"),
        PinDef("54", "ANALOG_9",       "NC_UTT_54",       "no_connect"),
        PinDef("55", "ANALOG_10",      "NC_UTT_55",       "no_connect"),
        PinDef("56", "ANALOG_11",      "NC_UTT_56",       "no_connect"),
        PinDef("57", "GND_ANALOG_57",  "GND",             "power_in"),
        PinDef("58", "VAA_ANALOG_58",  "VDD_3V3",         "power_in"),
        PinDef("59", "ANALOG_12",      "NC_UTT_59",       "no_connect"),
        PinDef("60", "ANALOG_13",      "NC_UTT_60",       "no_connect"),
        PinDef("61", "ANALOG_14",      "NC_UTT_61",       "no_connect"),
        PinDef("62", "ANALOG_15",      "NC_UTT_62",       "no_connect"),
        PinDef("63", "GND_CORE_63",    "GND",             "power_in"),
        PinDef("64", "VDD_CORE_64",    "VDD_1V25_TT",     "power_in"),
        PinDef("65", "SUB_EPAD",       "GND",             "power_in"),
    ]
    b25_base = copy.deepcopy(board)
    b25_base.comps.append(CompDef(
        "U_TT", "TTIHP27a_TV0Bio", "QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm",
        "TTIHP27A-QFN64-TV0BIO", "", 37.4, 21.4, height_mm=0.90, body_w=9.2, body_h=9.2,
        category="ic", pins=copy.deepcopy(utt_valid_pins),
    ))
    o25_ok = verify_against_pinout_oracle(b25_base)
    assert o25_ok["pass"] and o25_ok["error_count"] == 0, f"Valid 65-pin QFN_TT_IHP_REV25A U_TT failed oracle: {o25_ok}"

    # (b) Put VDD_3V3 on Pin 8 (IOVSS tie) -> MUST fail!
    b25_pin8 = copy.deepcopy(b25_base)
    utt_p8 = next(c for c in b25_pin8.comps if c.ref == "U_TT")
    next(p for p in utt_p8.pins if p.number == "8").net = "VDD_3V3"
    o25_pin8 = verify_against_pinout_oracle(b25_pin8)
    assert (
        not o25_pin8["pass"]
        and any(er.get("ref") == "U_TT" and er.get("pin") == "8" for er in o25_pin8["errors"])
    ), f"Mutation 25b failed to reject VDD_3V3 on Pin 8 (IOVSS): {o25_pin8}"

    # (c) Float Pin 4 (ctl[3] -> NC_UTT_4) -> MUST fail!
    b25_pin4 = copy.deepcopy(b25_base)
    utt_p4 = next(c for c in b25_pin4.comps if c.ref == "U_TT")
    next(p for p in utt_p4.pins if p.number == "4").net = "NC_UTT_4"
    o25_pin4 = verify_against_pinout_oracle(b25_pin4)
    assert (
        not o25_pin4["pass"]
        and any(er.get("ref") == "U_TT" and er.get("pin") == "4" for er in o25_pin4["errors"])
    ), f"Mutation 25c failed to reject floating Pin 4 (ctl[3]): {o25_pin4}"

    # (d) Short two analog pins (19 & 20) AND put VDD_3V3 on Pin 30 (VDD_Core) -> MUST fail both!
    b25_ana_core = copy.deepcopy(b25_base)
    utt_ac = next(c for c in b25_ana_core.comps if c.ref == "U_TT")
    next(p for p in utt_ac.pins if p.number == "20").net = "NC_UTT_19"
    next(p for p in utt_ac.pins if p.number == "30").net = "VDD_3V3"
    o25_ac = verify_against_pinout_oracle(b25_ana_core)
    assert (
        not o25_ac["pass"]
        and any(er.get("ref") == "U_TT" and er.get("pin") == "20" for er in o25_ac["errors"])
        and any(er.get("ref") == "U_TT" and er.get("pin") == "30" for er in o25_ac["errors"])
    ), f"Mutation 25d failed to reject shorted analog pins / 3.3V on VDD_Core Pin 30: {o25_ac}"

    # (e) R1-L16: Single-layer-only stub PTH via at end of an In2.Cu stub segment (touching 0 zones/pads on all other layers!)
    b25_stub = copy.deepcopy(board)
    stub_anchor_pad = next(bp for bp in b25_stub.pads if bp.net == "I2C0_SDA" and bp.layer == "F.Cu" and not bp.is_paste_window)
    # Add valid F.Cu->In2.Cu via at pad + dead-end In2.Cu stub segment out to (16.0, 29.0) + single-layer-only PTH via at (16.0, 29.0)
    b25_stub.vias.append({
        "net": "I2C0_SDA", "net_id": b25_stub.net_ids["I2C0_SDA"],
        "x": stub_anchor_pad.bx, "y": stub_anchor_pad.by,
        "drill": 0.20, "size": 0.40, "layers": ["F.Cu", "B.Cu"], "kind": "anchor_via",
    })
    b25_stub.segments.append({
        "net": "I2C0_SDA", "net_id": b25_stub.net_ids["I2C0_SDA"],
        "x1": stub_anchor_pad.bx, "y1": stub_anchor_pad.by,
        "x2": 16.0, "y2": 29.0, "width": 0.10, "layer": "In2.Cu", "group": "plane_stitch_locked",
    })
    b25_stub.vias.append({
        "net": "I2C0_SDA", "net_id": b25_stub.net_ids["I2C0_SDA"],
        "x": 16.0, "y": 29.0,
        "drill": 0.20, "size": 0.40, "layers": ["F.Cu", "B.Cu"], "kind": "single_layer_stub_via",
    })
    pstats25 = prune_dangling_plane_vias_and_islands(b25_stub)
    assert (
        pstats25["pruned_dangling_vias"] >= 1
        and pstats25.get("pruned_stub_segments", 0) >= 1
        and not any(abs(v["x"] - 16.0) < 0.05 and abs(v["y"] - 29.0) < 0.05 for v in b25_stub.vias)
    ), f"Mutation 25e (R1-L16) failed to prune single-layer stub PTH via & dead-end segment: {pstats25}"

    # Mutation 26..30 (Rev K Primary Datasheet Oracle & Circuit Rules for PCAL6416AHF, SN74AXC4T774RSVR,
    # RX8130CE, SN74LVC1G74DCUR, SN74AUP1G17DBVR, and 4x TPS22919DCKR POR Pulldowns):
    b_revk = copy.deepcopy(board)
    b_revk.config.wlcsp_refs = []
    b_revk.comps = [c for c in b_revk.comps if c.ref != "U1"]
    pcal_valid_pins = [
        PinDef("1",  "P0_0",    "PERIPH_PWR_EN", "output"),
        PinDef("2",  "P0_1",    "SD_PWR_EN",     "output"),
        PinDef("3",  "P0_2",    "TOUCH_PWR_EN",  "output"),
        PinDef("4",  "P0_3",    "WIFI_PWR_EN",   "output"),
        PinDef("5",  "P0_4",    "EPD_RST_N",     "output"),
        PinDef("6",  "P0_5",    "TOUCH_RST_N",   "output"),
        PinDef("7",  "P0_6",    "FL_MUX_SEL",    "output"),
        PinDef("8",  "P0_7",    "FL_BOOST_EN",   "output"),
        PinDef("9",  "VSS",     "GND",           "power_in"),
        PinDef("10", "P1_0",    "BTN_UP_N",      "input"),
        PinDef("11", "P1_1",    "BTN_DN_N",      "input"),
        PinDef("12", "P1_2",    "BTN_PWR_N",     "input"),
        PinDef("13", "P1_3",    "SD_CD_N",       "input"),
        PinDef("14", "P1_4",    "CHG_STAT1_N",   "input"),
        PinDef("15", "P1_5",    "CW_ALRT_N",     "input"),
        PinDef("16", "P1_6",    "RTC_IRQ_N",     "input"),
        PinDef("17", "P1_7",    "TT_C5_WAKE_N",  "input"),
        PinDef("18", "ADDR",    "GND",           "input"),
        PinDef("19", "SCL",     "I2C0_SCL",      "input"),
        PinDef("20", "SDA",     "I2C0_SDA",      "bidirectional"),
        PinDef("21", "VDD_P",   "VDD_3V3",       "power_in"),
        PinDef("22", "INT#",    "TT_WAKE_INT_N", "open_collector"),
        PinDef("23", "VDD_I2C", "VDD_3V3",       "power_in"),
        PinDef("24", "RESET#",  "SYS_RST_N",     "input"),
        PinDef("25", "EPAD",    "GND",           "power_in"),
    ]
    axc_valid_pins = [
        PinDef("1",  "A1",   "TT_UART_TX",        "input"),
        PinDef("2",  "A2",   "TT_UART_RX_LVL",    "output"),
        PinDef("3",  "A3",   "TT_UART_RTS_N",     "input"),
        PinDef("4",  "A4",   "TT_C5_WAKE_N",      "output"),
        PinDef("5",  "DIR3", "VDD_3V3",           "input"),
        PinDef("6",  "DIR4", "GND",               "input"),
        PinDef("7",  "OE#",  "GND",               "input"),
        PinDef("8",  "GND",  "GND",               "power_in"),
        PinDef("9",  "B4",   "C5_WAKE_TT_N",      "input"),
        PinDef("10", "B3",   "C5_UART0_CTS",      "output"),
        PinDef("11", "B2",   "C5_UART0_TX",       "input"),
        PinDef("12", "B1",   "C5_UART0_RX",       "output"),
        PinDef("13", "VCCB", "VDD_3V3_WIFI",      "power_in"),
        PinDef("14", "VCCA", "VDD_3V3",           "power_in"),
        PinDef("15", "DIR1", "VDD_3V3",           "input"),
        PinDef("16", "DIR2", "GND",               "input"),
    ]
    rx8130_valid_pins = [
        PinDef("1",  "VIO",  "VDD_3V3",       "power_in"),
        PinDef("2",  "SCL",  "I2C0_SCL",      "input"),
        PinDef("3",  "SDA",  "I2C0_SDA",      "bidirectional"),
        PinDef("4",  "FOUT", "RTC_FOUT_32K",  "output"),
        PinDef("5",  "/RST", "NC_RTC_RST",    "no_connect"),
        PinDef("6",  "/IRQ", "RTC_IRQ_N",     "open_collector"),
        PinDef("7",  "GND",  "GND",           "power_in"),
        PinDef("8",  "VDD",  "VDD_3V3",       "power_in"),
        PinDef("9",  "VOUT", "RTC_VOUT_1U",   "passive"),
        PinDef("10", "VBAT", "VDD_3V3",       "power_in"),
    ]
    lvc1g74_valid_pins = [
        PinDef("1", "CLK",  "SLP_CLK_SCHMITT", "input"),
        PinDef("2", "D",    "VDD_3V3",         "input"),
        PinDef("3", "Q#",   "TT_Y_OE",         "output"),
        PinDef("4", "GND",  "GND",             "power_in"),
        PinDef("5", "Q",    "NC_YTT_FF_Q",     "no_connect"),
        PinDef("6", "CLR#", "Y_TT_CLR_N",      "input"),
        PinDef("7", "PRE#", "VDD_3V3",         "input"),
        PinDef("8", "VCC",  "VDD_3V3",         "power_in"),
    ]
    aup1g17_valid_pins = [
        PinDef("1", "NC",  "NC_1G17_1",       "no_connect"),
        PinDef("2", "A",   "SLP_STROBE_RC",   "input"),
        PinDef("3", "GND", "GND",             "power_in"),
        PinDef("4", "Y",   "SLP_CLK_SCHMITT", "output"),
        PinDef("5", "VCC", "VDD_3V3",         "power_in"),
    ]
    # Also test Rev K U_TT with uo[6]=TT_UART_RTS_N & ui[2]=TOUCH_INT!
    utt_revk_pins = copy.deepcopy(utt_valid_pins)
    next(p for p in utt_revk_pins if p.number == "10").net = "TT_SLEEP_STROBE"
    next(p for p in utt_revk_pins if p.number == "15").net = "TT_UART_RTS_N"
    next(p for p in utt_revk_pins if p.number == "43").net = "TOUCH_INT"
    b_revk.comps.extend([
        CompDef("U_TT", "TTIHP27a", "QFN_TT_IHP_REV25A", "TTIHP27A-QFN64-TV0BIO", "",
                37.4, 21.4, height_mm=0.90, body_w=9.0, body_h=9.0, category="ic", pins=utt_revk_pins),
        CompDef("U_IOEXP_K", "PCAL6416AHF,128", "HWQFN-24_4x4mm_P0.5mm_EP", "PCAL6416AHF,128", "C2652287",
                33.0, 14.0, height_mm=0.80, body_w=4.0, body_h=4.0, category="ic", pins=pcal_valid_pins),
        CompDef("R_PCAL_INT_PU", "10k", "0402", "0402WGF1002TCE", "C25744",
                33.0, 16.5, height_mm=0.40, category="res",
                pins=[PinDef("1", "1", "TT_WAKE_INT_N"), PinDef("2", "2", "VDD_3V3")]),
        CompDef("U_WIFI_LVL", "SN74AXC4T774RSVR", "UQFN-16_1.8x2.6mm_P0.4mm_RSV", "SN74AXC4T774RSVR", "C1849454",
                27.5, 16.0, height_mm=0.55, body_w=1.8, body_h=2.6, category="ic", pins=axc_valid_pins),
        CompDef("U_RTC_K", "RX8130CE", "SON-10_3.2x2.5mm_RX8130CE", "RX8130CE B6", "C5879784",
                42.8, 13.0, height_mm=1.00, body_w=2.5, body_h=3.2, category="ic", pins=rx8130_valid_pins),
        CompDef("C_RTC_VOUT", "1.0uF", "0402", "CL05A105KA5NQNC", "C52923",
                44.5, 13.0, height_mm=0.55, category="cap", nom_cap_uf=1.0, rated_v=25.0, working_v=3.3, dielectric="X5R",
                pins=[PinDef("1", "1", "RTC_VOUT_1U"), PinDef("2", "2", "GND")]),
        CompDef("U_YTT_FF", "SN74LVC1G74DCUR", "VSSOP-8_2.3x2mm_P0.5mm", "SN74LVC1G74DCUR", "C70285",
                36.0, 12.0, height_mm=0.90, body_w=2.0, body_h=2.3, category="ic", pins=lvc1g74_valid_pins),
        CompDef("U_YTT_BUF", "SN74AUP1G17DBVR", "SOT-23-5", "SN74AUP1G17DBVR", "C183012",
                39.0, 12.0, height_mm=1.45, body_w=1.6, body_h=2.9, category="ic", pins=aup1g17_valid_pins),
        CompDef("U_PERIPH_SW", "TPS22919DCKR", "SC-70-6", "TPS22919DCKR", "C2149796",
                41.5, 39.0, height_mm=1.10, category="ic",
                pins=[
                    PinDef("1", "IN", "VDD_3V3", "power_in"), PinDef("2", "GND", "GND", "power_in"),
                    PinDef("3", "ON", "PERIPH_PWR_EN", "input"), PinDef("4", "NC", "NC_PSW4", "no_connect"),
                    PinDef("5", "QOD", "VDD_3V3_PERIPH", "passive"), PinDef("6", "VOUT", "VDD_3V3_PERIPH", "power_out"),
                ]),
        CompDef("R_PERIPH_EN_PD", "100k", "0402", "0402WGF1003TCE", "C25741",
                41.5, 40.5, height_mm=0.40, category="res",
                pins=[PinDef("1", "1", "PERIPH_PWR_EN"), PinDef("2", "2", "GND")]),
        CompDef("R_TT_URX_ISO", "470R", "0402", "0402WGF4700TCE", "C25117",
                29.0, 16.0, height_mm=0.40, category="res",
                pins=[PinDef("1", "1", "TT_UART_RX_LVL"), PinDef("2", "2", "TT_UART_RX")]),
        CompDef("Y_TT", "SG-210STF_48M_25ppm", "Osc_SG210STF_2520_4Pin", "SG-210STF 48.0000MS3", "",
                37.35, 14.20, height_mm=0.80, body_w=2.5, body_h=2.0, category="xtal",
                pins=[
                    PinDef("1", "ST#", "TT_Y_OE",    "input"),
                    PinDef("2", "GND", "GND",        "power_in"),
                    PinDef("3", "OUT", "TT_CLK_RAW", "output"),
                    PinDef("4", "VCC", "VDD_3V3",    "power_in"),
                ]),
        CompDef("D_YTT_CLR", "BAT54AW", "SOT-323", "BAT54AW-7-F", "C134404",
                56.0, 26.0, height_mm=1.10, body_w=2.1, body_h=1.3, category="diode",
                pins=[
                    PinDef("1", "K1",    "SYS_RST_N",     "passive"),
                    PinDef("2", "K2",    "TT_WAKE_INT_N", "passive"),
                    PinDef("3", "A_COM", "Y_TT_CLR_N",    "passive"),
                ]),
        CompDef("R_YTT_BYP", "0R", "0402", "0402WGF0000TCE", "C17168",
                37.2, 14.0, layer="B.Cu", height_mm=0.40, category="res", dnp=True,
                pins=[PinDef("1", "1", "Y_TT_CLR_N"), PinDef("2", "2", "GND")]),
    ])
    for c_jd in b_revk.comps:
        if c_jd.ref == "J_DBG":
            c_jd.pins = [
                PinDef("1", "VDD", "VDD_3V3",     "passive"),
                PinDef("2", "TX",  "TT_UART_TX",  "passive"),
                PinDef("3", "RX",  "TT_UART_RX",  "passive"),
                PinDef("4", "RST", "TT_RST_N",    "passive"),
                PinDef("5", "ENA", "TT_CTRL_ENA", "passive"),
                PinDef("6", "GND", "GND",         "passive"),
            ]
    ora_revk = verify_against_pinout_oracle(b_revk)
    ckt_revk = verify_schematic_circuit_rules(b_revk)
    assert ora_revk["pass"], f"Valid Rev K ICs failed pinout oracle: {ora_revk}"
    assert ckt_revk["pass"], f"Valid Rev K ICs failed circuit rules: {ckt_revk}"

    # Mutation 26: PCAL6416AHF TSSOP-24 vs HWQFN-24 3-pin shift (putting GND on Pin 12 & INT# on Pin 1 instead of Pin 9=VSS & Pin 22=INT#!)
    b26 = copy.deepcopy(b_revk)
    pcal_bad = next(c for c in b26.comps if c.ref == "U_IOEXP_K")
    next(p for p in pcal_bad.pins if p.number == "9").net = "TOUCH_RST_N"   # TSSOP24 Pin 9 is P0_5, NOT VSS!
    next(p for p in pcal_bad.pins if p.number == "12").net = "GND"          # TSSOP24 Pin 12 is VSS!
    next(p for p in pcal_bad.pins if p.number == "24").net = "NC_PCAL_RST"  # Floating RESET#!
    o26 = verify_against_pinout_oracle(b26)
    assert (
        not o26["pass"]
        and any(er.get("ref") == "U_IOEXP_K" and er.get("pin") == "9" for er in o26["errors"])
        and any(er.get("ref") == "U_IOEXP_K" and er.get("pin") == "24" for er in o26["errors"])
    ), f"Mutation 26 failed to catch PCAL6416AHF QFN-vs-TSSOP pin shift & floating RESET#: {o26}"

    # Mutation 27: SN74AXC4T774RSVR DIR1 tied to VCCB (VDD_3V3_WIFI) instead of VCCA (VDD_3V3) -> MUST FAIL BOTH oracle & circuit rules!
    b27 = copy.deepcopy(b_revk)
    axc_bad = next(c for c in b27.comps if c.ref == "U_WIFI_LVL")
    next(p for p in axc_bad.pins if p.number == "15").net = "VDD_3V3_WIFI"  # Illegal: DIR1 tied to VCCB!
    o27 = verify_against_pinout_oracle(b27)
    ck27 = verify_schematic_circuit_rules(b27)
    assert (
        not o27["pass"]
        and any(er.get("ref") == "U_WIFI_LVL" and er.get("pin") == "15" for er in o27["errors"])
        and not ck27["pass"]
        and any(er.get("rule") == "sn74axc4t774_ctrl_referenced_to_vccb" for er in ck27["errors"])
    ), f"Mutation 27 failed to catch SN74AXC4T774 DIR1 tied to VCCB: {o27} / {ck27}"

    # Mutation 28: RX8130CE wrong 8-pin SON-8 hallucination / VOUT (Pin 9) shorted to VDD_3V3 & missing 1 uF smoothing cap -> MUST FAIL!
    b28 = copy.deepcopy(b_revk)
    rx_bad = next(c for c in b28.comps if c.ref == "U_RTC_K")
    next(p for p in rx_bad.pins if p.number == "9").net = "VDD_3V3"  # Illegal: VOUT shorted to VDD_3V3!
    rx_bad.pins = [p for p in rx_bad.pins if p.number not in ("9", "10")]  # 8-pin SON-8 hallucination!
    b28.comps = [c for c in b28.comps if c.ref != "C_RTC_VOUT"]
    o28 = verify_against_pinout_oracle(b28)
    assert not o28["pass"] and any(er.get("ref") == "U_RTC_K" for er in o28["errors"]), (
        f"Mutation 28a failed to catch 8-pin RX8130CE hallucination: {o28}"
    )
    b28b = copy.deepcopy(b_revk)
    b28b.comps = [c for c in b28b.comps if c.ref != "C_RTC_VOUT"]
    ck28b = verify_schematic_circuit_rules(b28b)
    assert not ck28b["pass"] and any(er.get("rule") == "rx8130ce_vout_smoothing_cap_missing" for er in ck28b["errors"]), (
        f"Mutation 28b failed to catch missing RX8130CE Pin 9 VOUT 1.0uF smoothing cap: {ck28b}"
    )

    # Mutation 29: SN74LVC1G74DCUR floating PRE# / CLR# (and nonstable PRE#=GND & CLR#=GND) + SN74AUP1G17DBVR Pin 1 non-NC -> MUST FAIL!
    b29 = copy.deepcopy(b_revk)
    ff_bad = next(c for c in b29.comps if c.ref == "U_YTT_FF")
    next(p for p in ff_bad.pins if p.number == "7").net = "NC_FLOAT_PRE"
    buf_bad = next(c for c in b29.comps if c.ref == "U_YTT_BUF")
    next(p for p in buf_bad.pins if p.number == "1").net = "GND"
    o29 = verify_against_pinout_oracle(b29)
    assert (
        not o29["pass"]
        and any(er.get("ref") == "U_YTT_FF" and er.get("pin") == "7" for er in o29["errors"])
        and any(er.get("ref") == "U_YTT_BUF" and er.get("pin") == "1" for er in o29["errors"])
    ), f"Mutation 29 failed to catch floating SN74LVC1G74 PRE# & non-NC SN74AUP1G17 Pin 1: {o29}"

    # Mutation 30: Remove POR pulldown R_PERIPH_EN_PD from PCAL6416A-driven TPS22919DCKR U_PERIPH_SW -> circuit rules MUST FAIL!
    b30 = copy.deepcopy(b_revk)
    b30.comps = [c for c in b30.comps if c.ref != "R_PERIPH_EN_PD"]
    ck30 = verify_schematic_circuit_rules(b30)
    assert not ck30["pass"] and any(er.get("rule") == "tps22919_ioexp_por_pulldown_missing" for er in ck30["errors"]), (
        f"Mutation 30 failed to catch missing POR pulldown on PCAL6416A-driven TPS22919DCKR: {ck30}"
    )

    # Mutation 31 (Round-8b SG-210STF / BAT54AW Oracle, R_YTT_BYP Q# Short Guard, J_DBG vs SN74AXC4T774 Contention Guard,
    # Non-HDI LAY-05 PASS & RX8130CE Checklist Hygiene):
    # (31a) Corrupt Y_TT (SG-210STF Pin 4 VCC=VSYS & Pin 1 ST#=GND) and D_YTT_CLR (BAT54AW on SOT-23 & Pin 3 A_COM=VDD_3V3) -> Oracle MUST FAIL!
    b31a = copy.deepcopy(b_revk)
    ytt_bad = next(c for c in b31a.comps if c.ref == "Y_TT")
    next(p for p in ytt_bad.pins if p.number == "1").net = "GND"
    next(p for p in ytt_bad.pins if p.number == "4").net = "VSYS"
    dytt_bad = next(c for c in b31a.comps if c.ref == "D_YTT_CLR")
    dytt_bad.footprint = "SOT-23"
    next(p for p in dytt_bad.pins if p.number == "3").net = "VDD_3V3"
    o31a = verify_against_pinout_oracle(b31a)
    assert (
        not o31a["pass"]
        and any(er.get("ref") == "Y_TT" for er in o31a["errors"])
        and any(er.get("ref") == "D_YTT_CLR" for er in o31a["errors"])
    ), f"Mutation 31a failed to catch SG-210STF / BAT54AW pinout & package violations: {o31a}"

    # (31b) Rewire DNP 0R R_YTT_BYP between TT_Y_OE (U_YTT_FF.3 Q#) and VDD_3V3 (R3-M1 / R1R8-M3 / R2K8-M4) -> circuit rules MUST FAIL!
    b31b = copy.deepcopy(b_revk)
    rbyp_bad = next(c for c in b31b.comps if c.ref == "R_YTT_BYP")
    rbyp_bad.pins = [PinDef("1", "1", "TT_Y_OE"), PinDef("2", "2", "VDD_3V3")]
    ck31b = verify_schematic_circuit_rules(b31b)
    assert not ck31b["pass"] and any(er.get("rule") == "r_ytt_byp_push_pull_rail_short" for er in ck31b["errors"]), (
        f"Mutation 31b failed to catch DNP 0R R_YTT_BYP shorting U_YTT_FF.3 Q# to VDD_3V3: {ck31b}"
    )

    # (31c) Remove >= 330 Ohm series resistor on SN74AXC4T774 push-pull UART outputs joining J_DBG (both B2 direct & B1 pass-FET topologies, R2K8-M3)!
    b31c_b2 = copy.deepcopy(b_revk)
    b31c_b2.comps = [c for c in b31c_b2.comps if c.ref != "R_TT_URX_ISO"]
    next(p for p in next(c for c in b31c_b2.comps if c.ref == "U_WIFI_LVL").pins if p.number == "2").net = "TT_UART_RX"
    ck31c_b2 = verify_schematic_circuit_rules(b31c_b2)
    assert not ck31c_b2["pass"] and any(er.get("rule") == "sn74axc4t774_jdbg_uart_push_pull_contention" for er in ck31c_b2["errors"]), (
        f"Mutation 31c (Board 2 direct J_DBG.3 contention) failed: {ck31c_b2}"
    )

    b31c_b1 = copy.deepcopy(b_revk)
    next(c for c in b31c_b1.comps if c.ref == "J_DBG").pins.append(PinDef("7", "ESP_TX", "DBG_ESP_TX", "passive"))
    b31c_b1.comps.append(CompDef(
        "Q_ESP_UART_ISO", "2N7002DW", "SOT-363", "2N7002DW-7-F", "C83571",
        27.8, 13.2, height_mm=1.10, category="fet",
        pins=[
            PinDef("1", "S1", "C5_UART0_RX",  "passive"),
            PinDef("2", "G1", "VDD_3V3_WIFI", "passive"),
            PinDef("3", "D2", "DBG_ESP_RX",   "passive"),
            PinDef("4", "S2", "C5_UART0_TX",  "passive"),
            PinDef("5", "G2", "VDD_3V3_WIFI", "passive"),
            PinDef("6", "D1", "DBG_ESP_TX",   "passive"),
        ],
    ))
    ck31c_b1_bad = verify_schematic_circuit_rules(b31c_b1)
    assert not ck31c_b1_bad["pass"] and any(
        er.get("rule") == "sn74axc4t774_jdbg_uart_push_pull_contention" and er.get("pin") == "12"
        for er in ck31c_b1_bad["errors"]
    ), f"Mutation 31c (Board 1 pass-FET Q_ESP_UART_ISO contention on B1 Pin 12) failed: {ck31c_b1_bad}"
    # Insert 470 Ohm series resistor at U_WIFI_LVL.12 (B1) -> MUST PASS!
    next(p for p in next(c for c in b31c_b1.comps if c.ref == "U_WIFI_LVL").pins if p.number == "12").net = "C5_UART0_RX_LVL"
    b31c_b1.comps.append(CompDef(
        "R_ESP_UTX_ISO", "470R", "0402", "0402WGF4700TCE", "C25117",
        29.5, 16.0, height_mm=0.40, category="res",
        pins=[PinDef("1", "1", "C5_UART0_RX_LVL"), PinDef("2", "2", "C5_UART0_RX")],
    ))
    ck31c_b1_ok = verify_schematic_circuit_rules(b31c_b1)
    assert ck31c_b1_ok["pass"], f"Valid 470 Ohm series-isolated Board 1 J_DBG pass-FET topology unexpectedly failed: {ck31c_b1_ok}"

    # (31d) Pure Non-HDI 6-Layer RX8130CE + TPS22919 Board Checklist Audit
    #       (R2K8-L3 LAY-05 == PASS, R3-L2 zero legacy PCF8563BS text, R5-L04 24 Ohm TPS22919 QOD text):
    from collections import Counter

    nonhdi_rx_pins = [
        PinDef("1",  "VIO",  "VDD_3V3",     "power_in"),
        PinDef("2",  "SCL",  "I2C0_SCL",    "input"),
        PinDef("3",  "SDA",  "I2C0_SDA",    "bidirectional"),
        PinDef("4",  "FOUT", "NC_RTC_FOUT", "no_connect"),
        PinDef("5",  "/RST", "NC_RTC_RST",  "no_connect"),
        PinDef("6",  "/IRQ", "RTC_INT_N",   "open_collector"),
        PinDef("7",  "GND",  "GND",         "power_in"),
        PinDef("8",  "VDD",  "VDD_3V3",     "power_in"),
        PinDef("9",  "VOUT", "RTC_VOUT_1U", "passive"),
        PinDef("10", "VBAT", "VDD_3V3",     "power_in"),
    ]
    nonhdi_comps = [c for c in build_realistic_test_board() if c.ref not in ("U1", "U_RTC", "C_RTC_C0G", "U_BUF")]
    nonhdi_comps.extend([
        CompDef(
            "U_RTC", "RX8130CE", "SON-10_3.2x2.5mm_RX8130CE", "RX8130CE B6", "C5879784",
            40.5, 16.5, height_mm=1.00, body_w=2.5, body_h=3.2, category="ic",
            pins=nonhdi_rx_pins,
        ),
        CompDef(
            "C_RTC_VOUT", "1.0uF", "0402", "CL05A105KA5NQNC", "C52923",
            40.5, 13.2, rot=snap_angle_parallel_to_edge(nearest_edge_angle_deg(40.5, 13.2)),
            height_mm=0.55, body_w=1.0, body_h=0.5, category="cap",
            rated_v=25.0, working_v=3.3, dielectric="X5R", nom_cap_uf=1.0,
            pins=[PinDef("1", "1", "RTC_VOUT_1U", "passive"), PinDef("2", "2", "GND", "passive")],
        ),
        CompDef(
            "U_PERIPH_SW", "TPS22919DCKR", "SC-70-6", "TPS22919DCKR", "C2149796",
            24.0, 27.0, height_mm=1.10, body_w=2.0, body_h=1.25, category="ic",
            pins=[
                PinDef("1", "IN",   "VDD_3V3",    "power_in"),
                PinDef("2", "GND",  "GND",        "power_in"),
                PinDef("3", "ON",   "BTN_PWR_N",  "input"),
                PinDef("4", "NC",   "NC_PSW_4",   "no_connect"),
                PinDef("5", "QOD",  "EPD_CS_BUF", "passive"),
                PinDef("6", "VOUT", "EPD_CS_BUF", "power_out"),
            ],
        ),
    ])
    nh_net_cnt = Counter(
        p.net for c in nonhdi_comps if not c.dnp for p in c.pins if p.net and not p.net.startswith("NC_")
    )
    for c_nh in nonhdi_comps:
        for p_nh in c_nh.pins:
            if p_nh.net and not p_nh.net.startswith("NC_") and nh_net_cnt[p_nh.net] < 2:
                p_nh.net = f"NC_{c_nh.ref}_{p_nh.number}"
                p_nh.etype = "no_connect"
    nh_drv_types = {"output", "bidirectional", "tri_state", "passive", "open_collector", "power_out"}
    nh_nets_with_drv = {p.net for c in nonhdi_comps if not c.dnp for p in c.pins if p.etype in nh_drv_types}
    for c_nh in nonhdi_comps:
        for p_nh in c_nh.pins:
            if p_nh.net and not p_nh.net.startswith("NC_") and p_nh.net not in nh_nets_with_drv:
                p_nh.net = f"NC_{c_nh.ref}_{p_nh.number}"
                p_nh.etype = "no_connect"

    cfg_nonhdi = RouteConfig(
        board_name="TEST_NONHDI_6L_B2",
        rev_str="REV K",
        diff_pairs=[("USBCONN_P", "USBCONN_N")],
        rf_nets=["RF_2G_FEED", "RF_5G_FEED"],
        power_nets=["VBAT_1S", "VSYS", "VBUS_5V", "VDD_1V25"],
        in3_plane_net="VDD_3V3",
        enable_in3_plane=True,
        wlcsp_refs=[],
    )
    board_nonhdi = route_board(nonhdi_comps, cfg_nonhdi)
    nonhdi_dir = SCRATCH_OUT / "nonhdi_b2_audit"
    export_synchronized_cam(board_nonhdi, nonhdi_dir, file_prefix="test_nonhdi")
    rep_nonhdi = run_full_audit(board_nonhdi, nonhdi_dir)
    assert rep_nonhdi["overall_pass"], (
        f"Non-HDI 6L RX8130CE board failed audit: {rep_nonhdi['summary']} "
        f"erc={rep_nonhdi['erc']} drc={rep_nonhdi['physical_drc']['violation_counts']} "
        f"gerb={rep_nonhdi['gerber_readback']['issue_counts']}"
    )
    chk_nh = {r["id"]: r for r in rep_nonhdi["checklist_132"]}
    assert chk_nh["LAY-05"]["status"] == "PASS", f"R2K8-L3: Non-HDI 6L LAY-05 must be PASS (not N/A!): {chk_nh['LAY-05']}"
    assert "0.095 mm" in chk_nh["LAY-05"]["evidence"] and "0.200 mm" in chk_nh["LAY-05"]["evidence"], chk_nh["LAY-05"]
    assert "24 Ohm typ" in chk_nh["SCH-12"]["evidence"], f"R5-L04: Expected 24 Ohm TPS22919 QOD in SCH-12: {chk_nh['SCH-12']}"
    for cid_r3l2 in ("SCH-04", "SCH-25", "SCH-41", "LAY-58"):
        ev_txt = chk_nh[cid_r3l2]["evidence"]
        assert "RX8130CE" in ev_txt and "PCF8563" not in ev_txt and "C_OSCO" not in ev_txt, (
            f"R3-L2: Stale PCF8563/C_OSCO text in {cid_r3l2}: {ev_txt}"
        )

    print("      ALL 31 adversarial negative mutation tests PASSED (every single injected defect caught)!")

__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
