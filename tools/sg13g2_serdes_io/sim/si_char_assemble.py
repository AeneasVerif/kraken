#!/usr/bin/env python3
"""Assemble & audit SiGeLink-Ultra Wave 2C SI Characterization Master Summary JSON.

Merges all per-figure numerical outputs (Figs 1-7) into sim/results/si_characterization_summary.json
(strictly <= 100 KiB, 0 NaN/Inf), and verifies all 7 PNG figures + script portability hygiene.
"""
import argparse
import json
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from si_char_common import FIG_DIR, RES_DIR, SIM_DIR, WORK_DIR, assert_no_nan, save_json

EXPECTED_FIGS = [
    "fig_si_1_tdr_sparam_erl.png",
    "fig_si_2_persistence_eyes_ber.png",
    "fig_si_3_jitter_hist_bathtub.png",
    "fig_si_4_tx_ffe_presets_swing.png",
    "fig_si_5_pulse_vco_pi_jtol.png",
    "fig_si_6_shmoo_overload_xtalk.png",
    "fig_si_7_acq_psrr_mc_fec_esd.png",
]


def load_j(path: Path) -> dict:
    with open(path, "r") as fp:
        return json.load(fp)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--art-dir", type=str, default=os.environ.get("SI_ART_DIR", ""))
    args = ap.parse_args()

    f1 = load_j(WORK_DIR / "fig1_tdr_sparam" / "fig1_summary.json")
    f23 = load_j(WORK_DIR / "fig2_3_eyes_jitter" / "fig2_3_summary.json")
    f4 = load_j(WORK_DIR / "fig4_tx_ffe" / "fig4_summary.json")
    f5 = load_j(WORK_DIR / "fig5_pulse_vco_pi_jtol" / "fig5_summary.json")
    f6 = load_j(WORK_DIR / "fig6_shmoo_xtalk" / "fig6_summary.json")
    f7 = load_j(WORK_DIR / "fig7_acq_psrr_mc_fec_esd" / "fig7_summary.json")
    r63 = load_j(RES_DIR / "rev63_si_polish.json") if (RES_DIR / "rev63_si_polish.json").is_file() else {}

    # Compute consolidated IEEE Standards FOM rollup table (SNDR, COM, VEC, ERL)
    p4_eye = f23["persistence_eyes_6modes"]["m6_53g_pam4"]
    nrz_eye = f23["persistence_eyes_6modes"]["m3_32g_skinf"]
    fom_rollup = {
        "tdr_c4_settled_typ_ohm": f1["tdr_and_erl"]["tcoil_c4_typ"]["z_diff_settled_ohm"],
        "tdr_c4_res_pvt_ohm": [
            f1["tdr_and_erl"]["tcoil_c4_bcs"]["z_diff_settled_ohm"],
            f1["tdr_and_erl"]["tcoil_c4_wcs"]["z_diff_settled_ohm"],
        ],
        "erl_c4_32g_nrz_dB": f1["tdr_and_erl"]["tcoil_c4_typ"]["erl_32g_nrz_dB"],
        "erl_c4_53g_pam4_dB": f1["tdr_and_erl"]["tcoil_c4_typ"]["erl_53g_pam4_dB"],
        "erl_cob_250pH_32g_nrz_dB": f1["tdr_and_erl"]["tcoil_cob"]["erl_32g_nrz_dB"],
        "erl_cob_dual_150pH_32g_nrz_dB": f1["tdr_and_erl"]["tcoil_cob_dual"]["erl_32g_nrz_dB"],
        "erl_uncomp_c4_32g_dB": f1["tdr_and_erl"]["uncomp_c4"]["erl_32g_nrz_dB"],
        "erl_qfn64_10p3g_dB": f1["tdr_and_erl"]["tcoil_qfn64"]["erl_10p3g_nrz_dB"],
        "pam4_53g_tx_sndr_flat_dB": f4["pam4_53g_multi_preset"]["flat_0dB"]["sndr_dB"],
        "pam4_53g_tx_sndr_de6_dB": f4["pam4_53g_multi_preset"]["de_6p0dB"]["sndr_dB"],
        "pam4_53g_rx_sndr_dB": p4_eye["sndr_dB"],
        "pam4_53g_rx_vec_dB": p4_eye["vec_dB"],
        "pam4_53g_rx_com_dB": p4_eye["com_dB"],
        "pam4_53g_rx_rlm": p4_eye["rlm"],
        "rx_lin_hi_ip1db_mVppd": f6["rx_overload_am_to_am"]["ip1db_lin_hi_mVppd"],
        "rx_lin_hi_rlm_800mVppd": f6["rx_overload_am_to_am"]["rlm_800mVppd_lin_hi"],
        "nrz_32g_skinf_eh_1e12_mV": nrz_eye["eh_1e12_mV"],
        "nrz_32g_skinf_ew_1e12_UI": nrz_eye["ew_1e12_UI"],
        "pi_128code_max_dnl_lsb": f5["pi_128code_16g"]["max_abs_dnl_lsb"],
        "pi_128code_max_inl_lsb": f5["pi_128code_16g"]["max_abs_inl_lsb"],
        "fracn_pll_3rd_rc_rj_fs": f5["vco_5bit_multiband"]["phase_noise_mid_13p3G"]["closed_loop_frac_n_rev63_3rd_rc_rj_fs_rms"],
        "tx_scd21_16G_rms_dB": f1["scd21_mismatch"]["scd21_rms_16G_dB"],
    }

    master = {
        "schema_version": "2.0-wave2c-rev63-si-jssc-characterization",
        "technology": "IHP SG13G2 130nm SiGe:C BiCMOS (Rev 6.3 surgical SI polish: 99.9-ohm trimmed rterm, 2-bit slew_cfg, <0.71 LSB PI, dcc_hr_v5 + CH-LA trim, lin_hi CTLE, 3rd-RC PLL, Nx=1 LP DFE)",
        "standards_fom_summary": fom_rollup,
        "rev63_si_polish_ref": {
            "source": "sim/results/rev63_si_polish.json",
            "rterm_pad_tdr_typ_ohm": r63.get("rterm_tdr", {}).get("typical_diff_tdr_ohm"),
            "slew_tr_20_80_c4_ps": r63.get("slew", {}).get("tr_20_80_c4_ps"),
            "soft_ramp_worst_vce_V": r63.get("soft_ramp", {}).get("worst_soft_ramp_vce_V"),
            "pmux_notch_reduction_pct": r63.get("pmux_notch", {}).get("notch_reduction_pct"),
            "rx_tj_signoff_after_ps": r63.get("rx_tj", {}).get("rx_slicer_tj_1e12_after_ps"),
            "dcc_max_residual_dcd_ps": r63.get("rx_tj", {}).get("dcc_max_residual_dcd_ps"),
            "rx_lin_hi_ip1db_bare_mVppd": r63.get("rx_lin", {}).get("ip1db_lin_hi_mVppd"),
            "rx_lin_hi_rlm_800mV_bare": r63.get("rx_lin", {}).get("pam4_rlm_at_800mVppd"),
            "lp_dfe_power_saved_mW": r63.get("lp_dfe", {}).get("power_saved_mW"),
            "ldo_guard_decision": r63.get("ldo_guard", {}).get("decision"),
        },
        "cat1_tdr_sparam_erl": f1,
        "cat2_persistence_eyes_and_noise": {
            "rx_3corner_noise": f23["rx_3corner_noise"],
            "persistence_eyes_6modes": f23["persistence_eyes_6modes"],
        },
        "cat3_jitter_4mech_and_bathtub": f23["jitter_4mech_32g_skinf"],
        "cat4_tx_ffe_dac_presets": f4,
        "cat5_to_8_pulse_vco_pi_jtol": f5,
        "cat9_10_shmoo_overload_xtalk_power_em": f6,
        "cat11_12_acq_psrr_mc_fec_esd": f7,
        "figures": EXPECTED_FIGS,
    }

    out_json = RES_DIR / "si_characterization_summary.json"
    assert_no_nan(master)
    save_json(out_json, master)
    sz_kb = out_json.stat().st_size / 1024.0
    assert sz_kb <= 100.0, f"si_characterization_summary.json too large: {sz_kb:.1f} KiB > 100 KiB!"

    # Audit scripts and figures (generic home-path & UUID check — zero hardcoded user paths!)
    bad_pat = re.compile(
        r"/usr/local/google/" + r"home/"
        r"|/google/src/" + r"cloud/"
        r"|[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"
    )
    for pyf in sorted(SIM_DIR.glob("si_char_*.py")):
        f_kb = pyf.stat().st_size / 1024.0
        txt = pyf.read_text()
        assert f_kb <= 100.0, f"{pyf.name} exceeds 100 KiB ({f_kb:.1f} KiB)"
        assert txt.startswith("#!/usr/bin/env python3"), f"{pyf.name} missing line-1 shebang"
        assert not bad_pat.search(txt), f"{pyf.name} contains hardcoded user path or UUID!"

    for fn in EXPECTED_FIGS:
        assert (FIG_DIR / fn).is_file(), f"Missing docs figure: {fn}"
        if args.art_dir:
            assert (Path(args.art_dir) / fn).is_file(), f"Missing artifact figure: {fn}"

    print(f"AUDIT PASS: {out_json} ({sz_kb:.1f} KiB, 0 NaN/Inf), 7/7 PNGs verified, all si_char_*.py clean!")
    print(json.dumps(fom_rollup, indent=2))


if __name__ == "__main__":
    main()
