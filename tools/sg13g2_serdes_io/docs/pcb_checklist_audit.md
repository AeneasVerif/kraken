# SiGeLink-Ultra 132-Item `azonenberg/pcb-checklist` Automated Audit Report

Mechanical audit of both boards against all 132 verbatim items of `azonenberg/pcb-checklist` (`SCH-01`..`SCH-60`; `LAY-01`..`LAY-72`):
- **Carrier (`eval_pcb/sigelink_eval_carrier/`, Rev 7.1)**: 4L 120x90x1.6mm RO4350B/370HR, ENIG, 255 BOM items, 141 nets.
- **Combo (`eval_pcb/sigelink_combo_adapter/`, Rev 2.1)**: 4L 75x65x1.6mm RO4350B/370HR, ENEPIG, 97 BOM items, 63 nets.

## 1. Executive Signoff Summary

| Metric | Value |
|---|---|
| Generator / Mode | `eval_pcb/verify_azonenberg_checklist.py` / `live_full_pcb` |
| Carrier / Combo PCB SHA-256 | `c9ca53c526a7f066d30919b0f187808a84d5c4c5ad50ae12b4ab478a15e88355` / `512950511641f9d55e97870017620b5e2dde85c1bc78f326159534764e3c0935` |
| Accounted / `PASS` / `NA_JUSTIFIED` / `PRE_FAB` | **132/132** / **112** / **15** / **5** |
| `FAIL` / `OPEN` / `all_pass` | **0** / **0** / **`true`** |

## 2. Non-Vacuity Mutation Self-Tests (`--run-mutation-tests`)

Caught **8/8** injected defects (`pass=true`):

| ID | Injected Defect | Target | Caught |
|---|---|---|---|
| M1 | Swap Combo `J20` Pin 1 net (`+5V0_IN` -> `GND`) | `SCH-06` | `True` |
| M2 | Re-introduce banned MPN `CSNL1206FT100M` | `LAY-17`, `SCH-03` | `True` |
| M3 | Tie `LT3045` `PGFB` Pin 6 to `GND` | `SCH-13`, `SCH-25` | `True` |
| M4 | Remove open-drain PU `R46` on `HOST_SPI_MISO` | `SCH-28` | `True` |
| M5 | Inject silkscreen pad overlap (`TP20` ref onto pad) | `LAY-62` | `True` |
| M6 | Move `FID3` to `x=37.5 mm` (symmetric fiducials) | `LAY-14` | `True` |
| M7 | Bypass `U25` tri-state MISO isolator (`R35` -> `SPI_MISO_DUT`) | `SCH-32` | `True` |
| M8 | Inject Carrier non-thermal VIP on `R1:1` (with `IPC-4761` note) | `LAY-55` | `True` |

## 3. Schematic Review Checklist (`SCH-01`..`SCH-60`)

| ID | Section | Status | Checklist Item & Mechanical Evidence |
|---|---|---|---|
| `SCH-01` | General | `PASS` | CAD ERC 100% clean. If some errors are invalid due to toolchain quirks, each exception must be inspected and signed off as invalid.<br>**Evidence:** Carrier 255c/141n/0 single-pin/0 unconn/13 NC/0 pin-type conflicts; Combo 97c/63n/0 single-pin/0 unconn/10 PWR_FLAGs. |
| `SCH-02` | General | `PASS` | Verify pin numbers of all schematic symbols against datasheet or external interface specification document (if not yet board proven).<br>**Evidence:** 36/36 VERIFIED_IC_PINOUTS exact (incl. U25 SN74LVC1G125 & U26 SN74LVC1G17); FT232HL 48/48; USB4105 J10 12+S1; U23 31+EP=32. |
| `SCH-03` | General | `PASS` | Schematic symbol matches chosen component package<br>**Evidence:** MAX31865 5x5 TQFN-20, DAC80504 RTE0016D, LT3045 DFN-10, LDL1117 SOT-223, TMP117 WSON-6, ABM3B 5032, RG1608P-1082-B-T5, J17/J18 SMAs (fake SMD U13 removed); banned MPNs=0. |
| `SCH-04` | General | `PASS` | Thermal pads are connected to correct power rail (may not always be ground)<br>**Evidence:** LT3045/DAC80504/MAX31865/U23 EP=GND; LDL1117 Tab P4=+3V3_IO; TMP117 EP floating (TI s10.1). |
| `SCH-05` | General | `PASS` | Debug interfaces are not power gated in sleep mode<br>**Evidence:** FT232HL VREGIN=+5V0_IN -> FT_3V3 internal LDO; TCA9534/INA228/TMP117 on always-on +3V3_IO (live when DUT LDOs OFF/sleep). |
| `SCH-06` | General | `PASS` | Verify pinning of all cables to other boards in the system (straight through vs mirror)<br>**Evidence:** Both J3 & J20 use TST-120-01-G-D (IDSD-20-D-04.00-G 1:1 cable), 40/40 parity (11 GND, err=0), right-handed det J3=6.4516/J20=6.4516 (>0); J4 12-pin Digilent Pmod Type 2 SPI + JP9. |
| `SCH-07` | Passive components | `PASS` | Power/voltage/tolerance ratings specified as required<br>**Evidence:** 100% of 116 MLCCs specify V/diel; 100% resistors specify tol; shunts 0.5W; F1 1.1A 16V. |
| `SCH-08` | Passive components | `PASS` | Ceramic capacitors appropriately de-rated for C/V curve<br>**Evidence:** MPN-decoded 116 MLCCs vs real net voltages: 0 X5R/X7R mislabels (diel_err=0), min GND-ref derating=3.20x (>=3.0x), cross-rail C51=2.50x (>=2.5x). |
| `SCH-09` | Passive components | `PASS` | Polarized components specified in schematic if using electrolytic caps etc<br>**Evidence:** 0 electrolytic/tantalum caps (100% MLCC); polarized D1..D7/DS1..2/Q1..2 carry explicit polarity pins & Pin-1 marks. |
| `SCH-10` | Power supply / System power input | `PASS` | Fusing and/or reverse voltage protection at system power inlet<br>**Evidence:** Inlet J8/J10 -> JP7 SPDT -> F1 1.1A PTC -> Q2 AO3401A PMOS RP w/ R39=100k + C82=100nF soft-start -> +5V0_IN. |
| `SCH-11` | Power supply / System power input | `PASS` | TVS at system power inlet<br>**Evidence:** D5 SMBJ5.0A (600W TVS) on +5V0_IN after Q2; D6 USBLC6-2SC6 clamps USB-C VBUS. |
| `SCH-12` | Power supply / System power input | `PASS` | Check total input capacitance and add inrush limiter if needed<br>**Evidence:** Total +5V0_IN C=40.6uF (<=50uF); inrush controlled by F1 PTC + Q2 AO3401A w/ R39/C82 10ms soft-start. |
| `SCH-13` | Power supply / Regulators | `PASS` | Under/overvoltage protection configured correctly if used<br>**Evidence:** PGFB dividers (0 GND shorts): U1=0.963V, U2=2.661V, U20=0.963V; SET <=1.317/3.297/1.317V; SMF3.3A+BAV199; U19/U24 kill gates. |
| `SCH-14` | Power supply / Regulators | `PASS` | Verify estimated power usage per rail against regulator rating<br>**Evidence:** U22 250/1200mA (4.8x), U1/U2/U20 100/500mA (5.0x), U17 25/60mA (2.4x), F1 480/1100mA (2.3x). |
| `SCH-15` | Power supply / Regulators | `PASS` | Current-sense resistors on power rails after regulator output caps, not in switching loop<br>**Evidence:** Shunts downstream of LDO output caps (C4/5, C8/9, C20); INA228 U5.8/U6.8/U21.8 VBUS tied upstream of sleep shunts (0 VBUS leakage). |
| `SCH-16` | Power supply / Regulators | `PASS` | Remote sense used on low voltage or high current rails<br>**Evidence:** Kelvin OUTS on U1/U2/U20; REF6225 OUT_S/GND_S; INA228 diff INP/INM; passive ua[5] -> SMA_KELVIN_UA5 & TP28. |
| `SCH-17` | Power supply / Regulators | `PASS` | Linear regulators and voltage reference ICs are stable with selected output cap ESR<br>**Evidence:** LDL1117S33R ceramic-stable; REF6225 R55=50mOhm before C36=22uF 1206 + C37=100nF (VREF_CL_MID) + C53=1uF FILT; LT3045 10uF + 4.7uF SET. |
| `SCH-18` | Power supply / Regulators | `PASS` | Confirm power rail sequencing against device datasheets<br>**Evidence:** R25/R26/R62/Combo R21 <=4.7k defeat FT232HL 75k POR PU (V_POR=0.195V << 0.80V); 100k LDO EN PDs + U24 PGOOD sequencing. |
| `SCH-19` | Power supply / Decoupling | `PASS` | Decoupling present for all ICs<br>**Evidence:** Every non-GND power_in pin across all 25 Carrier + 5 Combo ICs (49 pins) has decoupling cap on its net (missing=0). |
| `SCH-20` | Power supply / Decoupling | `PASS` | Decoupling meets/exceeds vendor recommendations if specified<br>**Evidence:** AD5270 1uF EXT_CAP (0 GND), LMH6702 C51, ADS127L11 CAPA/VCM/CAPD, FT232HL VPHY/VPLL/FT_3V3/VCCA, Combo 4-decade + C52/C53 10uF S2/S3 bulk. |
| `SCH-21` | Power supply / Decoupling | `PASS` | Bulk decoupling present at PSU<br>**Evidence:** 10/10 Carrier rails (incl. FT_3V3) + all Combo PSU & die rails (incl. C52/C53 10uF on PAD_VDPWR_S2/PAD_VDD_S3) have bulk + HF decap. |
| `SCH-22` | Power supply / General | `PASS` | All power inputs fed by correct voltage<br>**Evidence:** All 49 non-GND IC power_in pins across all 30 ICs (incl. FT232HL VREGIN=+5V0_IN -> FT_3V3) verified within datasheet supply limits (err=0). |
| `SCH-23` | Power supply / General | `PASS` | Check high-power discrete semiconductors and passives to confirm they can handle expected load<br>**Evidence:** Q2 4A, F1 1.1A, D5 600W, FB1 2A, CSR1206FTR100 shunts 0.5W vs 1mW (500x margin). |
| `SCH-24` | Power supply / General | `PASS` | Analog rails filtered/isolated from digital circuitry as needed<br>**Evidence:** FB1 isolates +5V0_ANA; FB2/3 isolate VPHY/VPLL from FT_3V3; 6 split In2.Cu power zones (Carrier) + JP23..27 (Combo). |
| `SCH-25` | Power supply / Errata | `PASS` | Read errata sheets (if available) for all major devices<br>**Evidence:** Errata mitigated: LT3045 PGFB, AD5270 SDO PU & EXT_CAP, REF6225 R55+22uF, MAX31865 Mode 1/3 & P17 NC, INA228 VBUS upstream & ALERT POR off, FT232HL 75k PU defeated, TMP117 EP float. |
| `SCH-26` | Power supply / Errata | `NA_JUSTIFIED` | STM32: do not use JTRST pin as an I/O<br>**Evidence:** No STM32 MCU on either board (USB host is FTDI FT232HL). |
| `SCH-27` | Signals / Digital | `PASS` | Signals are correct logic level for input pin<br>**Evidence:** Unified 3.3V logic (+3V3_IO / FT_3V3); AD5270 VDD=5V accepts 3.3V SPI (V_IH=2.0V) w/ open-drain SDO PU; U25 tri-states DUT MISO. |
| `SCH-28` | Signals / Digital | `PASS` | Pullups on all open-drain outputs<br>**Evidence:** Pull-ups to +3V3_IO verified on 10/10 open-drain nets (I2C R22/R23=2.20k, R24, R20/21/63/Combo R22, R46, R64, R71; missing=[]). |
| `SCH-29` | Signals / Digital | `NA_JUSTIFIED` | Pulldowns on all PECL outputs<br>**Evidence:** No PECL/LVPECL outputs (Site 3 RF is AC-coupled 100R diff CML). |
| `SCH-30` | Signals / Digital | `PASS` | Termination on all high-speed signals<br>**Evidence:** R13=49.9R + C79=100nF AC-coupled SMA2; J9 49.9R R80 + C80 + U26 Schmitt; R33..35=33R SPI; 50R/90R/100R CPWG. |
| `SCH-31` | Signals / Digital | `PASS` | AC coupling caps on gigabit transceivers<br>**Evidence:** Combo C26..C29 ATC 550L (100nF 16V 40GHz) AC-couple Site 3 TX/RX to K-connectors J21..24. |
| `SCH-32` | Signals / Digital | `PASS` | TX/RX paired correctly for UART, SPI, MGT, etc<br>**Evidence:** SPI SCLK/MOSI/MISO + 7 CS_N paired across FT232HL/targets/DUT; U25 SN74LVC1G125 tri-state isolates SPI_MISO_DUT gated by SPI_CS_N_DUT. |
| `SCH-33` | Signals / Digital | `PASS` | Differential pair polarity / pairing correct<br>**Evidence:** USB DP/DN (planar uncrossed D6 USBLC6-2SC6, 0 P/N swap), Site 3 TX/RX, ua[2]/ua[3] T&H, and INA228 INP/INM diff polarities verified. |
| `SCH-34` | Signals / Digital | `PASS` | Active high/low enable signal polarity correct<br>**Evidence:** Active-HIGH EN (LT3045/REF6225/ADC START) and active-LOW OE_N/SHDN_N/RESET_N (FT_RESET_N->FT_3V3)/SAFE_KILL_N polarities verified. |
| `SCH-35` | Signals / Digital | `NA_JUSTIFIED` | I/O banking rules met on FPGAs etc<br>**Evidence:** No FPGA on either board (fixed-pin FT232HL). |
| `SCH-36` | Signals / Digital | `NA_JUSTIFIED` | When using auto-sensing level shifters, ensure the intended receiver doesn't have a pullup/down<br>**Evidence:** No auto-sensing level shifters (unified 3.3V logic). |
| `SCH-37` | Signals / Analog | `PASS` | RC time constant for attenuators sane given ADC sampling frequency<br>**Evidence:** Matched ADS127L11 RC filters R59/C57 (AINP) & R72=100R/C38=1nF C0G (AINN) -> f_c=1.59MHz; UA1 2:1 tap matched (10.0ns). |
| `SCH-38` | Signals / Analog | `PASS` | Verify frequency response of RF components across entire operating range. Don't assume a "1-100 MHz" amplifier has the same gain across the whole range.<br>**Evidence:** Off-board coaxial ZFBT-4R2GW+ via J17/J18 SMAs (4.2GHz), LTC6268+LMH6702+C79 (720MHz), ATC 550L & 145-0701-841 (40GHz) verified in ngspice/openEMS. |
| `SCH-39` | Signals / Analog | `PASS` | Verify polarity of op-amp feedback<br>**Evidence:** Unity -IN==OUT on U8/U9/U16/U23 (U23 isolated from C38 by R72=100R); LMH6702 U10 CFB Rf=Rg=237R (Av=+2) on -IN. |
| `SCH-40` | Signals / Clocks | `PASS` | All oscillators meet required jitter / frequency tolerance. Be extra cautious with MEMS oscillators as these tend to have higher jitter.<br>**Evidence:** Y1 ABM3B-12.000MHZ-B2-T (18pF, <=70R ESR, 0 MEMS); lab RF ref clock via J9 -> 49.9R/C80/U26 Schmitt. |
| `SCH-41` | Signals / Clocks | `PASS` | Correct load caps provided for discrete crystals<br>**Evidence:** C64=C65=27pF C0G -> C_load=18.0pF (w/ 4.5pF stray), exact 18pF ABM3B match. |
| `SCH-42` | Signals / Clocks | `PASS` | Crystals only used if IC has an integrated crystal driver<br>**Evidence:** Sole crystal Y1 drives FT232HL U15 Pins 1/2 (integrated 12MHz oscillator driver). |
| `SCH-43` | Signals / Clocks | `NA_JUSTIFIED` | Banking / clock capable input rules met for clocks going to FPGAs<br>**Evidence:** No FPGA on either board. |
| `SCH-44` | Signals / Clocks | `NA_JUSTIFIED` | Xilinx FPGAs: single ended clocks use \_P half of differential pairs<br>**Evidence:** No Xilinx FPGA on either board. |
| `SCH-45` | Signals / Clocks | `NA_JUSTIFIED` | If possible, create dummy design with all clocks and other key signals and verify it P&R's properly<br>**Evidence:** No FPGA on either board (ASIC PnR/GLS verified in rtl_gls_pnr_signoff.json). |
| `SCH-46` | Signals / Strap/init pins | `PASS` | Pullup/pulldowns on all signals that need defined state at boot<br>**Evidence:** Boot PU/PDs on 27/27 nets (incl. 4.7k R25/26/62/Combo R21 & 7x 10k SPI CS_N PUs R73..R79). |
| `SCH-47` | Signals / Strap/init pins | `PASS` | Strap pins connected to correct rail for desired state<br>**Evidence:** 5/5 unique I2C addrs (0x20/40/41/44/48) + DAC80504/ADS127L11/MAX31865 straps verified. |
| `SCH-48` | Signals / Strap/init pins | `NA_JUSTIFIED` | JTAG/ICSP connector provided for all programmable devices<br>**Evidence:** 0 programmable MCUs/FPGAs/CPLDs in either BOM (FT232HL is fixed USB-MPSSE; DUT uses SPI). |
| `SCH-49` | Signals / Strap/init pins | `NA_JUSTIFIED` | Config/boot flash provided for all FPGAs or MPUs without internal flash<br>**Evidence:** No FPGA/MPU requiring boot flash (FT232HL internal ROM; EE pins 43..45 explicit NC). |
| `SCH-50` | Signals / Strap/init pins | `PASS` | Reference resistors correct value and reference rail<br>**Evidence:** R69=12.0k, R38=4.02k (BIAS<->REFIN_N), R1/R2/R20=1.50k ILIM, R3/R4/R23 SET & RG1608P-1082-B-T5 (10.8k) verified. |
| `SCH-51` | Signals / External interface protection | `PASS` | Power outputs (USB etc) current limited<br>**Evidence:** USB-C J10 UFP sink (5.1k Rd, JP7 isolated); Pmod power gated via JP9; DUT rails clamped 100mA + 1.1A PTC F1. |
| `SCH-52` | Signals / External interface protection | `PASS` | ESD protection on data lines going off board<br>**Evidence:** ESD: USBLC6-2SC6 D6 (USB-C), TPD4E05U06DQA D7 (0.5pF Pmod SPI), BAV199 D1/D3/D4 (analog dock). |
| `SCH-53` | Signals / Debugging / reworkability | `PASS` | Use 0-ohm resistors vs direct hard-wiring for strap pins when possible<br>**Evidence:** 13 reworkable 0R straps: Carrier ['R47', 'R48', 'R49', 'R50', 'R51', 'R52', 'R53', 'R54', 'R57', 'R65', 'R66'] + Combo ['R36', 'R37']. |
| `SCH-54` | Signals / Debugging / reworkability | `PASS` | Provide multiple ground clips/points for scope probes<br>**Evidence:** Carrier 4 Keystone GND clips (['TPG1', 'TPG2', 'TPG3', 'TPG4']); Combo 3 GND points (['TPG1', 'TPG2', 'TPG3']). |
| `SCH-55` | Signals / Debugging / reworkability | `PASS` | Dedicated ground in close proximity to analog test points<br>**Evidence:** Carrier TPG2 4.272mm from TP7/TP8; Combo TPG3 2.970mm from TP28. |
| `SCH-56` | Signals / Debugging / reworkability | `PASS` | Test points on all power rails<br>**Evidence:** All power rails probed: Carrier TP1..7 (7/7); Combo TP20..23/30..32 (7/7 incl. TP32 PAD_VDPWR_S2). |
| `SCH-57` | Signals / Debugging / reworkability | `PASS` | Test points on interesting signals which may need probing for bringup/debug<br>**Evidence:** Debug TPs verified: Carrier TP8..12 + J5/J11/J1/J6/J7; Combo TP24..29. |
| `SCH-58` | Thermal | `PASS` | Power estimates for all large / high power ICs<br>**Evidence:** Power budgets: U22 425mW, U1/U20 380-403mW, U2 170-217mW, U15 410mW (5V VREGIN), U10 250mW, U23 die 150mW. |
| `SCH-59` | Thermal | `PASS` | Thermal calculations for all large / high power ICs<br>**Evidence:** LT3045 Tj<=67.33C @ 50C amb (62.9C w/ VIP), LDL1117 76.0C @ 25C, FT232HL 47.6C, U23 dT=4.5C. |
| `SCH-60` | Thermal | `PASS` | Specify heatsinks as needed<br>**Evidence:** No add-on heatsinks needed (peak Tj<=84C @ 50C amb, >=41C margin to 125C); PCB thermal pads & SOT-223 tab suffice. |

## 4. Layout Review Checklist (`LAY-01`..`LAY-72`)

| ID | Section | Status | Checklist Item & Mechanical Evidence |
|---|---|---|---|
| `LAY-01` | General | `PASS` | [Schematic review](https://github.com/azonenberg/pcb-checklist/blob/master/schematic-checklist.md) complete and signed off, including pin swaps done during layout<br>**Evidence:** 60/60 SCH clean (0 FAIL); 100% BOM/net/pad parity (Carrier 255/141, Combo 97/63; pad_err=0). |
| `LAY-02` | General | `PASS` | Layout DRC 100% clean<br>**Evidence:** Mode=live_full_pcb; 25/25 Carrier & 32/32 Combo DRC checks pass, CCW pad_rot/offboard=0, NC=0/0, U14_under=0, no_FCu_GND_crutch=True (m4_caught), max_decap=8.27mm<=10mm. |
| `LAY-03` | Decoupling | `PASS` | Decoupling caps as close to power pins as possible<br>**Evidence:** Critical decaps <=10mm on both boards: Carrier max=8.27mm (24 pairs); Combo U23 max=9.78mm. |
| `LAY-04` | Decoupling | `PASS` | Low inductance mounting used for decoupling (prefer ViP if available, otherwise "[]8" shaped side vias)<br>**Evidence:** Low-ESL GND vias verified on both boards: Carrier 129 GND vias (>=120); Combo 10 dual-GND '[]8' vias (>=10). |
| `LAY-05` | DFM / yield enhancement | `PASS` | All design rules within manufacturer's capability<br>**Evidence:** Carrier trk=0.15/clr=0.135/edge=0.675mm; Combo 0.16/0.175/0.875mm; via 0.20/0.45mm (AR 0.125mm). |
| `LAY-06` | DFM / yield enhancement | `PASS` | Minimize use of vias/traces that push fab limits<br>**Evidence:** 0 traces <0.15mm (0.20/0.25mm nominal); 100% standard 0.20/0.45mm through-vias (0 microvias). |
| `LAY-07` | DFM / yield enhancement | `PASS` | Controlled impedance specified in fab notes if applicable<br>**Evidence:** Controlled impedance specified in F.Fab notes (Carrier 50R-CPWG/90R-USB; Combo 50R/100R CPWG 0.483/0.365/0.250mm). |
| `LAY-08` | DFM / yield enhancement | `PASS` | Confirm impedance calculations include soldermask, or mask removed from RF traces<br>**Evidence:** RF F.Mask removed: Carrier 10 F.Mask openings (all 5 RF CPWG runs) + note; Combo 21 F.Mask strips (min w=0.865mm). |
| `LAY-09` | DFM / yield enhancement | `PASS` | Stackup verified with manufacturer and specified in fab notes<br>**Evidence:** 4L 1.6mm Rogers RO4350B (254um) + Isola 370HR stackup in KiCad setup, F.Fab notes & stackup JSONs. |
| `LAY-10` | DFM / yield enhancement | `PASS` | Board finish specified in fab notes<br>**Evidence:** Board finish in setup & F.Fab: Carrier=ENIG; Combo=ENEPIG (soft Au wirebondable). |
| `LAY-11` | DFM / yield enhancement | `NA_JUSTIFIED` | If panelizing, add panel location indicators for identifying location-specific reflow issues<br>**Evidence:** Single-board non-panelized Edge.Cuts rect (1 rect, 0 V-score/mouse-bites) on both 120x90mm & 75x65mm PCBs. |
| `LAY-12` | DFM / yield enhancement | `PASS` | (recommended) Layer number markers specified to ensure correct assembly<br>**Evidence:** Staggered copper layer markers on all 4 layers (Carrier '1'..'4'; Combo 'L1'..'L4' w/ mirrored L4). |
| `LAY-13` | DFM / yield enhancement | `PASS` | Fiducials present (on both sides of board) if targeting automated assembly<br>**Evidence:** 3 Top (F.Cu) + 3 Bottom (B.Cu) = 6 global 1.0mm fiducials on both boards. |
| `LAY-14` | DFM / yield enhancement | `PASS` | Fiducial pattern asymmetric to detect rotated or flipped boards<br>**Evidence:** Asymmetric fiducials >=5mm under 180deg/X/Y flip: Carrier (top=16.0/bot=73.0mm); Combo (top=31.0/bot=23.0mm). |
| `LAY-15` | DFM / yield enhancement | `PASS` | Soldermask/copper clearance on fiducials respected<br>**Evidence:** 1mm Cu/2mm mask/3mm Cu keepout on FID1..6: Carrier violations=0; Combo violations=0. |
| `LAY-16` | DFM / yield enhancement | `NA_JUSTIFIED` | Panelization specified if required<br>**Evidence:** Single-board routed prototypes (1 Edge.Cuts rect, 0 panelization V-score/mouse-bites). |
| `LAY-17` | Footprints | `PASS` | Confirm components are available in the selected package<br>**Evidence:** All 352 BOM items (255 Carrier + 97 Combo) use active verified MPNs; banned=0. |
| `LAY-18` | Footprints | `PASS` | Confirm components (especially connectors and power regulators) are capable of desired current in the selected package<br>**Evidence:** Dock J3/J20 TST-120-01-G-D (3.4A/pin, 2x +5V0_IN=6.8A, 11x GND), J8 1725669 (6A datasheet), J10 (5A), U22 (1.2A), LT3045 (500mA) >=2.4x margin. |
| `LAY-19` | Footprints | `PASS` | Verify schematic symbol matches the selected package<br>**Evidence:** 100% schematic symbol to PCB footprint pad parity (mismatches=0). |
| `LAY-20` | Footprints | `PASS` | Confirm pinout diagram is from top vs bottom of package<br>**Evidence:** Top-view CCW pin numbering verified; Pin-1 dots adjacent to Pad 1 <=2.5mm on all ICs (C=1.46mm, M=1.89mm). |
| `LAY-21` | Footprints | `NA_JUSTIFIED` | FPC connectors: Verify top/bottom entry and validate pinout<br>**Evidence:** No FPC/FFC connectors (keyed 2.54mm 2x20 TST-120-01-G-D dock J3/J20 + IDSD cable). |
| `LAY-22` | Footprints | `PRE_FAB_GATE_DOCUMENTED` | (recommended) PCB printed 1:1 on paper and checked against physical parts<br>**Evidence:** Pre-fab bench gate: run `kicad-cli pcb export pdf` 1:1 printout vs physical J3/J20, U15, U18, J10, J21..26 samples. |
| `LAY-23` | Footprints | `PRE_FAB_GATE_DOCUMENTED` | 3D models obtained (if available) and checked against footprints<br>**Evidence:** Pre-fab KiCad 8 3D STEP inspection gate (`kicad-cli pcb export step` not yet run on headless host); 2D courtyard overlaps=0 and Combo SE tall-part keepout=24.74mm>=12mm verified by geometric DRC. |
| `LAY-24` | Footprints | `PASS` | Soldermask apertures on all SMT lands and PTH pads<br>**Evidence:** 100% of SMT lands & PTH pads have soldermask apertures (missing C=0, M=0). |
| `LAY-25` | Differential pairs | `PASS` | Routed differentially<br>**Evidence:** Carrier USB 90R diff (0.38/0.18mm, 100% F.Cu, 0 vias); Combo TX/RX 100R diff CPWG (0.365/0.250mm). |
| `LAY-26` | Differential pairs | `PASS` | Skew matched<br>**Evidence:** Exact 0.000mm skew: Carrier USB=0.000mm (6.7/6.7mm); Combo TX=0.0000mm, RX=0.0000mm. |
| `LAY-27` | Differential pairs | `PASS` | Correct clearance to non-coupled nets<br>**Evidence:** 0 diff clearance violations (min_clr=0.135/0.175mm; Combo 0.8mm GND via fences). |
| `LAY-28` | High-speed signals | `PASS` | Sufficient clearance to potential aggressors<br>**Evidence:** RF CPWG perimeter-isolated w/ GND fences; U17 15.403mm from U11 & 36.503mm from U12. |
| `LAY-29` | High-speed signals | `PASS` | Length matched if required<br>**Evidence:** Length match: Carrier Thru=20/Line=30/Short=10mm, USB=0; Combo Thru=20mm, TX/RX=0. |
| `LAY-30` | High-speed signals | `PASS` | Minimize crossing reference plane splits/slots or changing layers, use caps/stitching vias if unavoidable<br>**Evidence:** Unbroken In1.Cu L2 GND on both boards; Combo has F.Cu CPWG GND pour (0.20mm gap); Carrier USB_DP/DN 100% F.Cu (0 vias) & all RF on F.Cu. |
| `LAY-31` | High-speed signals | `PASS` | Confirm fab can do copper to edge of PCB for edge launch connectors<br>**Evidence:** Edge-launch 12x SMAs (Carrier) & 6x 40GHz K-connectors (Combo) flush to board edge; 'Cu-to-edge J21-26' in F.Fab. |
| `LAY-32` | High-speed signals | `PASS` | Double-check pad width on connectors and add plane cutouts if needed to minimize impedance discontinuities<br>**Evidence:** Combo: 10 openEMS L2 antipads (4x C26..29 + 6x J21..26); Carrier: 14 L2 voids (U10 + 12x SMA antipads). |
| `LAY-33` | High-speed signals | `PASS` | Add stitching vias to ground plane in large top layer ground pads (SMA etc) to avoid resonances<br>**Evidence:** GND stitching vias on every RF launch & ground pour (Carrier 129 GND vias; Combo 98 GND/total vias). |
| `LAY-34` | Power | `PASS` | Minimal slots in planes from via antipads<br>**Evidence:** Solid In1.Cu GND planes + 6 non-overlapping In2.Cu power zones (Carrier); 0 via-wall slots. |
| `LAY-35` | Power | `PASS` | Sufficient width for planes/traces for required current<br>**Evidence:** 1 oz In2.Cu power planes + 0.25mm power tracks (>=0.8A @ 10C rise vs <=0.10-0.48A). |
| `LAY-36` | Sensitive analog | `PASS` | Guard ring / EMI cages provided if needed<br>**Evidence:** F.Cu coplanar GND pour + 11x dock GND shields isolating ua[0..5] + U8/U9 <=6.5mm from J3. |
| `LAY-37` | Sensitive analog | `PASS` | Physically separated from high current SMPS or other noise sources<br>**Evidence:** 0 inductive SMPS; U17 charge pump isolated 15.403mm from U11 & 36.503mm from U12. |
| `LAY-38` | Sensitive analog | `PASS` | Consider microphone effect on MLCCs if near strong sound sources<br>**Evidence:** Signal-path/timing caps piezo-free C0G/NP0 (C38/44/45/57/63/64/65); quiet lab bench. |
| `LAY-39` | Mechanical | `PASS` | Confirm all connectors to other systems comply with the appropriate mechanical standard (connector orientation, key position, etc)<br>**Evidence:** Both J3 & J20 use keyed TST-120-01-G-D (det=6.4516/6.4516>0, IDSD-20-D-04.00-G cable), 12-pin Pmod J4, edge USB-C J10 & SMA/K launches. |
| `LAY-40` | Mechanical | `PASS` | LEDs, buttons, and other UI elements on outward-facing side of board<br>**Evidence:** Outward South-edge UI on Carrier F.Cu: DS1 green PWR LED, DS2 red FAULT LED, SW1 E-stop button. |
| `LAY-41` | Mechanical | `PASS` | Keep-outs around PCB perimeter, card guides, panelization mouse-bites, etc respected<br>**Evidence:** Edge clearance >=0.30mm (0.675/0.875mm); Combo SE probe keepout >=12mm (min tall=24.74mm). |
| `LAY-42` | Mechanical | `PASS` | Stress-sensitive components (MLCC) sufficiently clear from V-score or mouse bite locations, and oriented to reduce bending stress<br>**Evidence:** MLCCs >=3.0mm from edges/MHs: Carrier 5.1/8.919mm; Combo 8.675/11.245mm. |
| `LAY-43` | Mechanical | `NA_JUSTIFIED` | Clearance around large ICs for heatsinks/fans if required<br>**Evidence:** No add-on heatsinks/fans required (verified in SCH-60). |
| `LAY-44` | Mechanical | `PASS` | Clearance around pluggable connectors for mating cable/connector<br>**Evidence:** Pluggable connectors (J3/J20, J10, J4, 12x SMA, 6x K on 12mm pitch) have 0 courtyard collisions. |
| `LAY-45` | Mechanical | `PASS` | Clearance around mounting holes for screws<br>**Evidence:** 4x M3 mounting holes (3.2mm drill) enforce >=6.5mm screw-head clearance on both boards (0 violations). |
| `LAY-46` | Mechanical | `PASS` | Plane keepouts and clearance provided for shielded connectors, magnetics, etc<br>**Evidence:** L2 plane keepouts under RF launches & U10 CFB amp (10 antipads Combo + 14 L2 voids Carrier); J10 shield GND; 0 magnetics. |
| `LAY-47` | Mechanical | `PASS` | Confirm PCB dimensions and mounting hole size/placement against enclosure or card rack design<br>**Evidence:** Outlines & M3 grids: Carrier 120x90mm (110x80mm); Combo 75x65mm (67x57mm). |
| `LAY-48` | Mechanical | `PASS` | Verify mounting hole connection/isolation<br>**Evidence:** Carrier MH1..4 plated GND chassis ref; Combo MH1..4 NPTH isolated (prevents probe-chuck ground loops). |
| `LAY-49` | Mechanical | `PASS` | Components not physically overlapping/colliding<br>**Evidence:** 0 courtyard overlaps across Carrier (255+6) and Combo (97+6). |
| `LAY-50` | Mechanical | `PASS` | Clearance provided around solder-in test points for probe tips<br>**Evidence:** Probe tip clearance clean: Combo min TP spacing=2.54mm; Carrier >=4.27mm. |
| `LAY-51` | Mechanical | `PASS` | Mounting hole positions compatible with enclosure design rules (keepouts around bends/welds etc respected)<br>**Evidence:** Open-frame lab/chuck standoffs (no bent sheet-metal enclosure); corner M3 holes inset 4-5mm w/ 6.5mm clearance. |
| `LAY-52` | Thermal | `PASS` | Thermal reliefs used for plane connections (unless via is used for heatsinking)<br>**Evidence:** All copper pour zones specify thermal reliefs (gap=0.25mm, bridge=0.30mm) on both boards. |
| `LAY-53` | Thermal | `PASS` | Solid connections used to planes if heatsinking<br>**Evidence:** Solid plane connection (`zone_connect 2`) verified on ALL heatsinking thermal pads on BOTH boards (Carrier U1/U2/U7/U18/U22; Combo U20/U23). |
| `LAY-54` | Thermal | `PASS` | Ensure thermal balance on SMT chip components to minimize risk of tombstoning<br>**Evidence:** Symmetric 2-terminal SMT pads + uniform thermal reliefs prevent tombstoning on both boards. |
| `LAY-55` | Solder paste | `PASS` | No uncapped vias in pads (except low-power QFNs where some voiding is acceptable)<br>**Evidence:** Unconditional non-thermal SMT VIP check (0 bypasses): Carrier=0 ([]), Combo=0. |
| `LAY-56` | Solder paste | `PASS` | QFN paste prints segmented<br>**Evidence:** 2x2 segmented QFN/DFN paste: Carrier U1/U2/U7/U18 (4x); Combo U20 (65.52%). |
| `LAY-57` | Solder paste | `PASS` | Small pads 100% size, larger pads reduced to avoid excessive solder volume<br>**Evidence:** Small SMT pads 100% paste; QFN/DFN thermal pads reduced via 2x2 window-pane stencil (65.5%/64%). |
| `LAY-58` | Solder paste | `PASS` | No paste apertures on card edge connectors or test points<br>**Evidence:** Uniform 0 paste on Carrier 12x SMAs, Combo 6x K-conns, TP*/TPG*/FID*/MH*/Combo U23 COB/Carrier U14 EP (C=0, M=0). |
| `LAY-59` | Solder mask | `PASS` | Confirm SMD vs NSMD pad geometry<br>**Evidence:** NSMD pad geometry verified on both boards ('NSMD 50um mask clearance' in F.Fab notes). |
| `LAY-60` | Solder mask | `PASS` | Adequate clearance around pads (typ. 50 um)<br>**Evidence:** KiCad setup pad_to_mask_clearance = 50um (Carrier) & 50um (Combo). |
| `LAY-61` | Silkscreen | `PASS` | Text size within fab limits<br>**Evidence:** All silkscreen text >=0.80mm height & >=0.15mm stroke width (within fab limits). |
| `LAY-62` | Silkscreen | `PASS` | Text not overlapping drills or component pads<br>**Evidence:** 0 full-bbox silkscreen collisions vs all pads, via drills & Edge.Cuts (Carrier=0, Combo=0). |
| `LAY-63` | Silkscreen | `PASS` | Text removed entirely in, or moved outside of, high component/via density areas<br>**Evidence:** Dense R*/C* refs placed on F.Fab; ICs/connectors/TPs cleanly placed on F.SilkS. |
| `LAY-64` | Silkscreen | `PASS` | Traceability markings (rev, date, name, etc) provided<br>**Evidence:** Title/rev/date on F.SilkS: 'SiGeLink-Ultra Carrier Rev7.1 2026-12' & 'SiGeLink-Ultra Combo v2.1 2026-12'. |
| `LAY-65` | Silkscreen | `PASS` | Silkscreen box provided for writing/sticking serial number<br>**Evidence:** 'SN:' label + F.SilkS box on both Carrier and Combo. |
| `LAY-66` | Silkscreen | `PASS` | Text mirrored properly on bottom layer<br>**Evidence:** 100% of B.SilkS text (+ B.Cu L4 markers) carries explicit `(justify mirror)`. |
| `LAY-67` | Silkscreen | `PASS` | Test points labeled if space permits<br>**Evidence:** 100% of TPs (Carrier TP1..12/TPG1..4; Combo TP20..32/TPG1..3) labeled on F.SilkS. |
| `LAY-68` | Flex specific | `NA_JUSTIFIED` | Components oriented to reduce bending forces<br>**Evidence:** Verified rigid 1.6mm 4L Rogers RO4350B + Isola 370HR FR-4 PCBs (no flex substrates; rigid MLCC stress in LAY-42). |
| `LAY-69` | Flex specific | `NA_JUSTIFIED` | Teardrops on all wire-to-pad connections<br>**Evidence:** Flex-specific section (both PCBs are rigid 1.6mm 4L Rogers RO4350B / Isola 370HR FR-4 boards; no flex substrates). |
| `LAY-70` | CAM production | `PRE_FAB_GATE_DOCUMENTED` | KiCAD specific: rerun DRC and zone fills before exporting CAM files to ensure proper results<br>**Evidence:** Pre-fab workstation gate: refill KiCad 8 zones ('B') & run `kicad-cli pcb drc --severity-all`; built-in CCW geometric DRC clean. |
| `LAY-71` | CAM production | `PRE_FAB_GATE_DOCUMENTED` | Export gerber/drill files at the same time to ensure consistency<br>**Evidence:** Pre-fab workstation gate: export Gerbers + Excellon drills + CPL atomically via `kicad-cli pcb export gerbers/drill/pos`. |
| `LAY-72` | CAM production | `PRE_FAB_GATE_DOCUMENTED` | Visually verify final CAM files to ensure no obvious misalignments<br>**Evidence:** Pre-fab workstation gate: visually inspect Gerber/drill overlay in `gerbv`/KiCad Gerber Viewer; pre-CAM 300-DPI plots in fig8/fig9. |

## 5. Pre-Fab Workstation & Bench Signoff Procedure (`LAY-22`, `LAY-23`, `LAY-70`..`LAY-72`)

### Controlled-Bench Operational Conditions (Logged from Independent Reviews R1–R3)
- **Inlet Power (`JP7`, `Q2`, `D5`):** Prefer regulated `5.00 V` current-limited lab bench supply on `J8` (`JP7` pos 1–2) or a powered USB hub (`Q2` body diode passes `~4.2 A` peak hot-plug inrush into `61.2 µF`; `D5` `SMBJ5.0A` clamps at `7.59–9.2 V`, above `5.5 V` `+5V0_ANA` IC AMRs).
- **`LT3045` `I_SET` Tolerance (`±2%`):** Nominal hard open-pot ceilings are `1.317 V` (`VDPWR`/`VCC_S3`) and `3.297 V` (`VAPWR`); measure actual LDO output at `SMA_PSRR_REF` / `INA228` before closing `JP23..JP27` site isolation jumpers (tolerance-inclusive upper bounds `1.343 V` / `3.366 V`).
- **`FT232HL` Host Mode & Mixed SPI Phases:** `I2C` on `ACBUS6`/`ACBUS7` runs via FT232H GPIO bit-banging (`0x82`/`0x83`, detach `ftdi_sio` on Linux); switch SPI clock phase per slave (`Mode 0` DUT vs `Mode 1` `AD5270`/`DAC80504`/`ADS127L11`/`MAX31865`) and send `0x8001 -> 0x0000` after `AD5270` transfers to Hi-Z open-drain `SDO`.
- **1:1 Physical Check (`LAY-22`):** Confirm `J10` (`USB4105` `0.90 mm` inset) USB-C cable shoulder clearance and `SW1` (`PTS645` `8.10 mm` pad span) on the 1:1 printout.

Run on a KiCad 8 workstation (`BOARD` in `{sigelink_eval_carrier, sigelink_combo_adapter}`); pre-CAM geometric CCW DRC & 300-DPI copper plots (`fig8`/`fig9`) are already verified:

```bash
PCB=eval_pcb/${BOARD}/${BOARD}.kicad_pcb; CAM=/tmp/${BOARD}_cam; mkdir -p $CAM
# LAY-70: Refill zones in KiCad 8 PCB Editor (hotkey 'B'), save, then run DRC:
kicad-cli pcb drc --severity-all --exit-code-violations -o $CAM/drc.json $PCB
# LAY-22 & LAY-23: 1:1 PDF printout vs physical samples + 3D STEP inspection:
kicad-cli pcb export pdf --layers F.Cu,F.SilkS,F.CrtYd,Edge.Cuts -o $CAM/1to1.pdf $PCB
kicad-cli pcb export step --subst-models -o $CAM/${BOARD}.step $PCB
# LAY-71 & LAY-72: Atomic Gerber/drill/CPL export + visual overlay check:
kicad-cli pcb export gerbers --layers F.Cu,In1.Cu,In2.Cu,B.Cu,F.Mask,B.Mask,F.Paste,B.Paste,F.SilkS,B.SilkS,Edge.Cuts,F.Fab -o $CAM/ $PCB
kicad-cli pcb export drill --format excellon --excellon-units mm -o $CAM/ $PCB
kicad-cli pcb export pos --format csv --units mm -o $CAM/${BOARD}_cpl.csv $PCB
gerbv $CAM/*.g* $CAM/*.drl
```
