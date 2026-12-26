import sys
from pathlib import Path
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from _bao1x_c5_reve_pins import *
from _bao1x_c5_reve_comps import build_bao1x_c5_reve_components



# =============================================================================
# 5. BOM CSV & THERMAL/POWER/EMPIRICAL MLCC DERATING JSON WRITERS
# =============================================================================
def write_bom_csv(comps: List[CompDef], out_path: Path) -> Dict[str, float]:
    """Write grouped 1:1 unique LCSC production BOM with empirical Murata/Samsung/TDK MLCC C_eff."""
    grouped: Dict[Tuple, List[CompDef]] = {}
    for c in comps:
        if c.category in ("pwr_flag", "mh", "fiducial", "tp"):
            continue
        key = (c.mpn, c.lcsc, resolve_footprint_name(c.footprint), c.value, c.dnp)
        grouped.setdefault(key, []).append(c)

    total_usd = 0.0
    pop_count = 0
    dnp_count = 0
    rows = []
    for (mpn, lcsc, fpk, val, dnp), clist in sorted(grouped.items(), key=lambda kv: (kv[0][4], kv[1][0].subsystem, kv[1][0].ref)):
        c0 = clist[0]
        qty = len(clist)
        if dnp:
            dnp_count += qty
        else:
            pop_count += qty
            total_usd += qty * c0.unit_usd
        c_eff = ""
        if c0.category == "cap" and c0.nom_cap_uf > 0:
            ret = empirical_mlcc_retention(fpk, c0.nom_cap_uf, c0.rated_v, c0.dielectric, c0.working_v)
            c_eff = f"{c0.nom_cap_uf * ret:.4g}uF ({ret*100:.0f}%)"
        rows.append([
            ",".join(sorted(x.ref for x in clist)),
            qty,
            "DNP" if dnp else "POP",
            val,
            fpk,
            mpn,
            lcsc if lcsc else "DK/Mouser",
            c0.subsystem,
            f"{c0.height_mm:.2f}",
            f"{c0.rated_v:.1f}" if c0.rated_v else "",
            f"{c0.working_v:.2f}" if c0.working_v else "",
            c0.dielectric,
            c_eff,
            f"{c0.unit_usd:.2f}",
            f"{(0.0 if dnp else qty * c0.unit_usd):.2f}",
            c0.notes,
        ])

    with out_path.open("w", newline="", encoding="utf-8") as f:
        wr = csv.writer(f)
        wr.writerow([
            "Designators", "Qty", "Populate", "Value", "Package", "MPN", "LCSC_PN",
            "Subsystem", "Height_Max_mm", "Rated_V", "Working_V", "Dielectric",
            "Empirical_C_eff", "Unit_USD", "Ext_USD", "Notes",
        ])
        wr.writerows(rows)

    return {"pop_count": pop_count, "dnp_count": dnp_count, "line_items": len(rows), "total_usd": round(total_usd, 2)}


def build_thermal_power_budget(comps: List[CompDef], audit_report: dict) -> dict:
    """Build Rev G power, honest Dabao Power-Down (~519.8 uA = ~88.2 days), thermal (<=0.60W BQ25185!), empirical MLCC & Z-stack budget."""
    z = audit_report["bom_cv_zstack"]["z_stack"]
    mlccs = []
    for c in comps:
        if c.category == "cap" and not c.dnp and c.nom_cap_uf > 0:
            fpk = resolve_footprint_name(c.footprint)
            ret = empirical_mlcc_retention(fpk, c.nom_cap_uf, c.rated_v, c.dielectric, c.working_v)
            mlccs.append({
                "ref": c.ref, "pkg": fpk, "mpn": c.mpn, "lcsc": c.lcsc,
                "nom_uF": c.nom_cap_uf, "rated_V": c.rated_v, "working_V": c.working_v,
                "v_margin_x": round(c.rated_v / max(0.01, c.working_v), 2),
                "dielectric": c.dielectric, "empirical_retention": ret,
                "effective_uF": round(c.nom_cap_uf * ret, 7),
            })

    vbus_caps_uf = round(sum(c.nom_cap_uf for c in comps if c.category == "cap" and not c.dnp and any(p.net == "VBUS_5V" for p in c.pins)), 2)

    return {
        "board": "BaoInk-X4P Rev K (Standalone Baochip-1x + ESP32-C5HF4-V1.2)",
        "solder_mask_color": "Green",
        "battery": {"model": "TW 236257", "capacity_mah": 1100, "energy_wh": 4.18, "v_nom": 3.80, "v_max": 4.35, "v_min": 3.00},
        "vbus_inrush_capacitance_uF": vbus_caps_uf,
        "vbus_inrush_limit_uF": 10.0,
        "power_modes_ma": {
            "deep_sleep_uA": {
                "BQ25185DLHR_bat_only": 4.0,
                "TPS62825DMQR_3V3_PSM": 4.0,
                "TPS62825DMQR_0V86_PSM_ON_BUCK_EN": 4.0,
                "Baochip1x_Dabao_PowerDown_PMU_PDAR_with_Y2_AO_RTC": 500.0,
                "CW2017BAAD_sleep": 0.6,
                "4x_TPS22919DCKR_PERIPH_SD_TOUCH_WIFI_gated_off": 0.4,
                "4x_R_EN_PD_1k0_all_rails_off_PA2_PC9_PB0_PB15_0V": 0.0,
                "2x_SN74AXC4T774RSVR_Ioff_VCCB_0V_and_71k_PD_at_0V": 1.0,
                "PESD5V0S1BA_VBAT_ESD": 0.05,
                "Q_VSENSE_level_shifted_4V35_off": 0.01,
                "Q_FL_PWR_dual_TPS61165_highside_off": 0.01,
                "pullups_and_leakage_margin": 5.68,
                "total_deep_sleep_uA": 519.75,
                "standby_days_on_1100mAh": 88.2,
                "target_budget_uA": 600.0,
                "margin_uA": 80.25,
                "esp32c5_itwt_radio_with_Y_C5_32K_uA": 350.0,
                "R_WIFI_EN_PD_1k0_active_uA": 3318.0,
                "wifi6_itwt_active_push_sync_standby_uA": 4187.75,
                "wifi6_itwt_active_push_sync_standby_mA": 4.19,
                "wifi6_itwt_standby_days_on_1100mAh": 10.9,
                "note": (
                    "Deep sleep (all 4 switched rails OFF, PA2/PC9/PB0/PB15=0 with GPIOPU=0 -> 0.00 uA in 4x 1.0 kOhm POR PDs and "
                    "0.00 uA in SN74AXC4T774 71 kOhm PDs with R_BAO_ESPRX_PU on B2/VDD_3V3_WIFI): 519.75 uA (~88.2 days on 1,100 mAh). "
                    "Wi-Fi 6 iTWT active push-listen standby (R1R8-M2 / R2K8-M1): 519.75 uA base + 350.0 uA ESP32-C5 iTWT radio "
                    "(Y_C5_32K reduces ESP32-C5 radio module own iTWT draw from >1.5 mA to ~350 uA) + 3,318.0 uA (3.318 V / 1.0 kOhm) "
                    "in Board-1 R_WIFI_EN_PD whenever PB15 holds U_WIFI_SW ON (PB15 AON retention verified under checkpoint BOOT-CHAIN / B1-ITWT) "
                    "= 4,187.75 uA (4.19 mA, ~10.9 days continuous Wi-Fi 6 iTWT push-listen on 1,100 mAh)."
                ),
            },
            "active_reading_base_soc_and_gt911_mA": 18.50,
            "active_reading_R_TOUCH_EN_PD_1k0_mA": 3.32,
            "active_reading_epd_idle_mA": 21.82,
            "per_enabled_1k0_rail_por_pd_mA": 3.32,
            "active_reading_note": (
                "21.82 mA active reading with EPD idle (18.50 mA SoC + GT911 + 3.32 mA in 1.0 kOhm R_TOUCH_EN_PD while TOUCH rail is "
                "enabled during active reading; +3.32 mA transient per rail in R_PERIPH_EN_PD / R_SD_EN_PD during PERIPH/SD bursts)."
            ),
            "epd_refresh_peak_mA": 82.0,
            "frontlight_dual_tps61165_40mA_max_mA_at_VSYS": 240.0,
            "wifi6_tx_burst_peak_mA_at_3V3": 340.0,
            "tps62825_3v3_rating_mA": 2000.0,
            "tps62825_3v3_peak_utilization_pct": 19.5,
        },
        "thermal_enclosed_45C_ambient": {
            "ambient_C": 45.0,
            "U_CHG_BQ25185DLHR": {
                "r_iset_ohm": 1000,
                "i_chg_mA": 300.0,
                "v_in_max_V": 5.00,
                "v_bat_min_cc_V": 3.00,
                "p_diss_worst_W": 0.60,
                "theta_ja_enclosed_C_per_W": 65.0,
                "tj_worst_C": 84.0,
                "tj_limit_C": 125.0,
                "margin_C": 41.0,
            },
            "U_WIFI_ESP32_C5HF4": {
                "p_avg_tx_W": 0.65,
                "theta_ja_C_per_W": 34.0,
                "tj_C": 67.1,
                "tj_limit_C": 125.0,
                "margin_C": 57.9,
            },
            "U_WIFI_SW_TPS22919DCKR": {
                "package": "SC-70-6 (1.10 mm max)",
                "r_on_max_ohm": 0.125,
                "i_avg_tx_A": 0.34,
                "p_diss_W": 0.014,
                "theta_ja_C_per_W": 195.0,
                "tj_C": 47.8,
                "tj_limit_C": 105.0,
                "margin_C": 57.2,
            },
            "U1_Baochip1x": {
                "p_active_W": 0.16,
                "theta_ja_C_per_W": 48.0,
                "tj_C": 52.7,
                "tj_limit_C": 105.0,
                "margin_C": 52.3,
            },
            "U_FL_COOL_WARM_Dual_TPS61165DRVR": {
                "p_diss_each_W": 0.06,
                "theta_ja_C_per_W": 74.0,
                "tj_C": 49.4,
                "tj_limit_C": 125.0,
                "margin_C": 75.6,
            },
        },
        "z_stack_mm": {
            "fcu_max_mm": z["fcu_max_mm"],
            "fcu_tallest": z["fcu_tallest"],
            "bcu_max_mm": z["bcu_max_mm"],
            "bcu_tallest": z["bcu_tallest"],
            "fixed_structure_and_tolerances_wc_mm": z["fixed_structure_and_tolerances_wc_mm"],
            "z_nom_mm": 5.30,
            "z_wc_mm": z["total_wc_mm"],
            "enclosure_limit_mm": ENCLOSURE_Z,
            "wc_margin_mm": z["wc_margin_mm"],
        },
        "empirical_mlcc_derating": mlccs,
    }
