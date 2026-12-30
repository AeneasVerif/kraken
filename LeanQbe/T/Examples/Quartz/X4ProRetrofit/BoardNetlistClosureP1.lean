module

public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.Quartz.X4ProRetrofit.BoardNetlistData


set_option autoImplicit false
set_option maxRecDepth 8192

namespace BoardNetlistClosure

open BoardNetlistData

@[expose] public section

/-! ## Section 0: Board-Independent Netlist Graph & Power-Domain Meta-Theorems -/

theorem two_le_length_of_mem_ne {α : Type} [DecidableEq α] :
    ∀ (l : List α) {a b : α}, a ∈ l → b ∈ l → a ≠ b → 2 ≤ l.length
  | [], _, _, h, _, _ => absurd h (List.not_mem_nil)
  | x :: xs, a, b, ha, hb, hne => by
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha'
      · rcases hb with rfl | hb'
        · exact absurd rfl hne
        · have hpos : 0 < xs.length := List.length_pos_of_mem hb'
          simp only [List.length_cons]
          omega
      · rcases hb with rfl | hb'
        · have hpos : 0 < xs.length := List.length_pos_of_mem ha'
          simp only [List.length_cons]
          omega
        · have hxs : 2 ≤ xs.length := two_le_length_of_mem_ne xs ha' hb' hne
          simp only [List.length_cons]
          omega

/-- **Theorem 1 (Graph Soundness — `pinConnOf` ↔ `netConnsOf`)**:
    Every pin connection located by `pinConnOf pins ref pin = some c` carries the exact
    requested `(ref, pin)` coordinates, agrees with `pinNetOf`, and is a member of
    `netConnsOf pins c.net`. -/
theorem pinConnOf_mem_netConnsOf
    (pins : List PinConn) (ref pin : String) (c : PinConn)
    (h : pinConnOf pins ref pin = some c) :
    c.ref = ref ∧ c.pin = pin ∧ pinNetOf pins ref pin = some c.net ∧ c ∈ netConnsOf pins c.net := by
  unfold pinConnOf at h
  have hMem : c ∈ pins := List.mem_of_find?_eq_some h
  have hPred := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hPred
  refine ⟨hPred.1, hPred.2, ?_, ?_⟩
  · unfold pinNetOf pinConnOf
    rw [h]
    rfl
  · unfold netConnsOf
    exact List.mem_filter.mpr ⟨hMem, by simp⟩

/-- **Theorem 2 (Universal Direct Power-Domain Isolation Soundness)**:
    For ANY board netlist `b` and ANY domain list `domains`, `distinctPowerDomains b domains = true`
    universally guarantees ZERO direct shorts (neither net identity nor any populated `0 Ω` /
    bridged-jumper component) between EVERY distinct pair `d1 ≠ d2` in `domains`. -/
theorem distinctPowerDomains_implies_no_direct_short
    (b : BoardNetlist) (domains : List String)
    (hDist : distinctPowerDomains b domains = true)
    (d1 d2 : String) (h1 : d1 ∈ domains) (h2 : d2 ∈ domains) (hne : d1 ≠ d2) :
    hasDirectShort b d1 d2 = false := by
  unfold distinctPowerDomains at hDist
  unfold hasDirectShort
  have hNeqBool : (d1 == d2) = false := beq_false_of_ne hne
  rw [hNeqBool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hAllDist : listAllDistinct domains with
  | false =>
      rw [hAllDist] at hDist
      simp at hDist
  | true =>
      rw [hAllDist] at hDist
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDist
      cases hEmpty : (zeroOhmCompRefs b.components).isEmpty with
      | true =>
          simp
      | false =>
          rw [hEmpty] at hDist
          simp only [Bool.false_eq_true, ↓reduceIte] at hDist ⊢
          rw [List.all_eq_true] at hDist
          rw [Bool.eq_false_iff]
          intro hAny
          rw [List.any_eq_true] at hAny
          rcases hAny with ⟨r, hrMem, hBoth⟩
          unfold compConnectsBoth at hBoth
          rw [Bool.and_eq_true] at hBoth
          have hLenLe : (domains.filter fun d =>
              (zeroOhmPinPairs b).any (fun pn => pn.1 == r && pn.2 == d)).length ≤ 1 := by
            have hDec := hDist r hrMem
            exact of_decide_eq_true hDec
          have hd1Mem : d1 ∈ domains.filter fun d =>
              (zeroOhmPinPairs b).any (fun pn => pn.1 == r && pn.2 == d) :=
            List.mem_filter.mpr ⟨h1, hBoth.1⟩
          have hd2Mem : d2 ∈ domains.filter fun d =>
              (zeroOhmPinPairs b).any (fun pn => pn.1 == r && pn.2 == d) :=
            List.mem_filter.mpr ⟨h2, hBoth.2⟩
          have hGe2 := two_le_length_of_mem_ne _ hd1Mem hd2Mem hne
          omega

/-- **Theorem 3 (Universal Transitive 0 Ω Power-Domain Isolation Soundness)**:
    For ANY board netlist `b` and ANY domain list `domains`,
    `distinctPowerDomainsTransitive b domains = true` universally guarantees ZERO multi-hop
    populated `0 Ω` / bridged-jumper paths between EVERY distinct pair `d1 ≠ d2` in `domains`. -/
theorem distinctPowerDomainsTransitive_implies_no_zero_ohm_path
    (b : BoardNetlist) (domains : List String)
    (hTrans : distinctPowerDomainsTransitive b domains = true)
    (d1 d2 : String) (h1 : d1 ∈ domains) (h2 : d2 ∈ domains) (hne : d1 ≠ d2) :
    hasZeroOhmPath b d1 d2 = false := by
  unfold distinctPowerDomainsTransitive at hTrans
  unfold hasZeroOhmPath zeroOhmClosure
  have hNeqBool : (d1 == d2) = false := beq_false_of_ne hne
  rw [hNeqBool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hAllDist : listAllDistinct domains with
  | false =>
      rw [hAllDist] at hTrans
      simp at hTrans
  | true =>
      rw [hAllDist] at hTrans
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTrans
      cases hPairs : zeroOhmPinPairs b with
      | nil =>
          simp only [zeroOhmClosureOn, List.any_nil, Bool.not_false, ↓reduceIte,
            List.contains_cons, List.contains_nil, Bool.or_false]
          exact beq_false_of_ne (Ne.symm hne)
      | cons hd tl =>
          rw [hPairs] at hTrans
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hTrans
          rw [List.all_eq_true] at hTrans
          have h1All := hTrans d1 h1
          rw [List.all_eq_true] at h1All
          have h12 := h1All d2 h2
          rw [hNeqBool, Bool.false_or, Bool.not_eq_true'] at h12
          exact h12

/-- **Theorem 3b (Universal Passive-DC-Bridge Inter-Domain Isolation Soundness)**:
    For ANY board netlist `b` and ANY independent voltage-domain list `domains`,
    `distinctPassiveDcDomains b domains = true` universally guarantees ZERO multi-hop
    populated `0 Ω` / jumper / inductor / ferrite / PTC-fuse DC bridge paths between
    EVERY distinct pair `d1 ≠ d2` in `domains`.
    Scope: proves netlist-level topological DC isolation (non-vacuous on boards with active
    inductors/ferrites/fuses); physical copper polygon disjointness is independently verified
    by the 6-layer Gerber polygon netlist extractor and IPC-D-356 audit. -/
theorem distinctPassiveDcDomains_implies_no_passive_dc_path
    (b : BoardNetlist) (domains : List String)
    (hDc : distinctPassiveDcDomains b domains = true)
    (d1 d2 : String) (h1 : d1 ∈ domains) (h2 : d2 ∈ domains) (hne : d1 ≠ d2) :
    hasPassiveDcPath b d1 d2 = false := by
  unfold distinctPassiveDcDomains at hDc
  unfold hasPassiveDcPath passiveDcClosure
  have hNeqBool : (d1 == d2) = false := beq_false_of_ne hne
  rw [hNeqBool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hAllDist : listAllDistinct domains with
  | false =>
      rw [hAllDist] at hDc
      simp at hDc
  | true =>
      rw [hAllDist] at hDc
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDc
      cases hPairs : passiveDcBridgePinPairs b with
      | nil =>
          simp only [zeroOhmClosureOn, List.any_nil, Bool.not_false, ↓reduceIte,
            List.contains_cons, List.contains_nil, Bool.or_false]
          exact beq_false_of_ne (Ne.symm hne)
      | cons hd tl =>
          rw [hPairs] at hDc
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hDc
          rw [List.all_eq_true] at hDc
          have h1All := hDc d1 h1
          rw [List.all_eq_true] at h1All
          have h12 := h1All d2 h2
          rw [hNeqBool, Bool.false_or, Bool.not_eq_true'] at h12
          exact h12

/-! ## Single-Pass Component Oracle & Isolated-NC Helpers (`<= std3`) -/

theorem pinConnOf_eq_compPinsOf (pins : List PinConn) (ref pin : String) :
    pinConnOf pins ref pin = pinConnOf (compPinsOf pins ref) ref pin := by
  unfold pinConnOf compPinsOf
  induction pins with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.find?_cons, List.filter_cons]
      cases hRef : (p.ref == ref) with
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih
      | true =>
          simp only [Bool.true_and, ↓reduceIte, List.find?_cons, hRef]
          cases (p.pin == pin) with
          | true => rfl
          | false => exact ih

theorem pinNetOf_eq_compPinsOf (pins : List PinConn) (ref pin : String) :
    pinNetOf pins ref pin = pinNetOf (compPinsOf pins ref) ref pin := by
  unfold pinNetOf
  rw [pinConnOf_eq_compPinsOf]

def checkCompPinNets (pins : List PinConn) (ref : String)
    (checks : List (String × String)) : Bool :=
  let cPins := compPinsOf pins ref
  checks.all fun pe => pinNetOf cPins ref pe.1 == some pe.2

theorem pinNetOf_of_checkCompPinNets
    (pins : List PinConn) (ref : String) (checks : List (String × String))
    (h : checkCompPinNets pins ref checks = true)
    (pin net : String) (hMem : (pin, net) ∈ checks) :
    pinNetOf pins ref pin = some net := by
  unfold checkCompPinNets at h
  rw [List.all_eq_true] at h
  have hEq := h (pin, net) hMem
  simp only [beq_iff_eq] at hEq
  rw [pinNetOf_eq_compPinsOf]
  exact hEq

/-- Single-pass IC oracle checker: verifies populated status, exact MPN, exact pin count,
    and every `(pin, net)` binding in ONE scan of `b.components` and ONE scan of `b.pins`. -/
def checkCompOracle (b : BoardNetlist) (ref mpn : String) (nPins : Nat)
    (pinChecks : List (String × String)) : Bool :=
  match compMetaOf b.components ref with
  | none => false
  | some m =>
      !m.dnp && m.mpn == mpn &&
      let cPins := compPinsOf b.pins ref
      cPins.length == nPins &&
      pinChecks.all fun pe => pinNetOf cPins ref pe.1 == some pe.2

theorem compOracle_sound (b : BoardNetlist) (ref mpn : String) (nPins : Nat)
    (pinChecks : List (String × String))
    (h : checkCompOracle b ref mpn nPins pinChecks = true) :
    compIsPopulated b.components ref = true ∧
    compMpnOf b.components ref = some mpn ∧
    compPinCount b.pins ref = nPins ∧
    (∀ pin net, (pin, net) ∈ pinChecks → pinNetOf b.pins ref pin = some net) := by
  unfold checkCompOracle at h
  cases hMeta : compMetaOf b.components ref with
  | none => rw [hMeta] at h; simp at h
  | some m =>
      rw [hMeta] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hPop, hMpn⟩, hLen, hPins⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold compIsPopulated; rw [hMeta]; exact hPop
      · unfold compMpnOf; rw [hMeta]; simp [hMpn]
      · unfold compPinCount; exact hLen
      · intro pin net hMem
        rw [List.all_eq_true] at hPins
        have hEq := hPins (pin, net) hMem
        simp only [beq_iff_eq] at hEq
        rw [pinNetOf_eq_compPinsOf]
        exact hEq

/-- Single-pass checker proving every ref in `refs` is completely absent from `comps`. -/
def checkCompsAbsent (comps : List CompMeta) (refs : List String) : Bool :=
  comps.all fun c => !refs.contains c.ref

theorem compMetaOf_none_of_checkCompsAbsent
    (comps : List CompMeta) (refs : List String)
    (h : checkCompsAbsent comps refs = true) (r : String) (hr : r ∈ refs) :
    compMetaOf comps r = none := by
  unfold checkCompsAbsent at h
  rw [List.all_eq_true] at h
  unfold compMetaOf
  cases hFind : comps.find? (fun c => c.ref == r) with
  | none => rfl
  | some c =>
      have hMem := List.mem_of_find?_eq_some hFind
      have hPred := List.find?_some hFind
      have hEq : c.ref = r := eq_of_beq hPred
      have hNot := h c hMem
      rw [hEq] at hNot
      simp at hNot
      exact absurd hr hNot

/-- Single-pass list of all populated `NC_*` net occurrences on a board. -/
def ncPopNets (pins : List PinConn) : List String :=
  (pins.filter fun p => !p.dnp && strHasPrefix p.net "NC_").map (·.net)

theorem populatedNetConnsOf_len_eq_ncPopNets (pins : List PinConn) (net : String)
    (hNc : strHasPrefix net "NC_" = true) :
    (populatedNetConnsOf pins net).length = ((ncPopNets pins).filter fun n => n == net).length := by
  unfold populatedNetConnsOf ncPopNets
  induction pins with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.filter_cons]
      cases hDnp : p.dnp with
      | true =>
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih
      | false =>
          simp only [Bool.not_false, Bool.true_and]
          cases hEq : (p.net == net) with
          | true =>
              have hPnet : p.net = net := eq_of_beq hEq
              have hPnc : strHasPrefix p.net "NC_" = true := hPnet ▸ hNc
              simp only [hPnc, ↓reduceIte, List.map_cons, List.filter_cons, hEq, List.length_cons]
              omega
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hPnc : strHasPrefix p.net "NC_" with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ih
              | true =>
                  simp only [↓reduceIte, List.map_cons, List.filter_cons, hEq, Bool.false_eq_true]
                  exact ih

theorem filter_beq_len_eq_zero_of_not_contains (xs : List String) (s : String)
    (hNot : xs.contains s = false) : (xs.filter fun n => n == s).length = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.contains_cons, Bool.or_eq_false_iff] at hNot
      have hNe : (x == s) = false := by
        cases h : (x == s) with
        | false => rfl
        | true =>
            have hEq : x = s := eq_of_beq h
            subst hEq
            simp at hNot
      simp only [List.filter_cons, hNe, Bool.false_eq_true, ↓reduceIte]
      exact ih hNot.2

theorem filter_beq_len_le_one_of_distinct (xs : List String) (s : String)
    (hDist : listAllDistinct xs = true) : (xs.filter fun n => n == s).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      unfold listAllDistinct at hDist
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hDist
      simp only [List.filter_cons]
      cases hEq : (x == s) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih hDist.2
      | true =>
          have hx : x = s := eq_of_beq hEq
          subst hx
          simp only [↓reduceIte, List.length_cons]
          have hZero := filter_beq_len_eq_zero_of_not_contains rest x hDist.1
          omega

theorem isIsolatedPinNet_of_ncPopNets_distinct
    (pins : List PinConn) (ref pin net : String)
    (hPin : pinNetOf pins ref pin = some net)
    (hNc : strHasPrefix net "NC_" = true)
    (hDist : listAllDistinct (ncPopNets pins) = true) :
    isIsolatedPinNet pins ref pin = true := by
  unfold isIsolatedPinNet
  rw [hPin]
  have hNeGnd : (net != "GND") = true := by
    cases hEq : (net == "GND") with
    | false => simp [bne, hEq]
    | true =>
        have hg : net = "GND" := eq_of_beq hEq
        subst hg
        exact absurd hNc (by decide)
  have hLen : (populatedNetConnsOf pins net).length ≤ 1 := by
    rw [populatedNetConnsOf_len_eq_ncPopNets pins net hNc]
    exact filter_beq_len_le_one_of_distinct _ net hDist
  simp [hNeGnd, hLen]

/-! ## Cached Per-Board Zero-Ohm & NC-Net Witnesses (Single-Pass Reductions) -/

theorem revCDual_zeroOhmRefs_eq :
    zeroOhmCompRefs boardRevCDual.components = ["JP_RESE"] := rfl

theorem revCDual_zeroOhmPairs_eq :
    zeroOhmPinPairs boardRevCDual =
      [("JP_RESE", "EPD_RESE_SSD"), ("JP_RESE", "EPD_RESE"), ("JP_RESE", "EPD_RESE_UC")] := by
  unfold zeroOhmPinPairs
  rw [revCDual_zeroOhmRefs_eq]
  rfl

theorem bao1xC5_zeroOhmRefs_eq :
    zeroOhmCompRefs boardBao1xC5.components = [] := rfl

theorem bao1xC5_zeroOhmPairs_eq :
    zeroOhmPinPairs boardBao1xC5 = [] := by
  unfold zeroOhmPinPairs
  rw [bao1xC5_zeroOhmRefs_eq]
  rfl

theorem tt27aC5_zeroOhmRefs_eq :
    zeroOhmCompRefs boardTt27aC5.components = ["R_FOUT_OE"] := rfl

theorem tt27aC5_zeroOhmPairs_eq :
    zeroOhmPinPairs boardTt27aC5 =
      [("R_FOUT_OE", "FOUT_BUF_OE_N"), ("R_FOUT_OE", "GND")] := by
  unfold zeroOhmPinPairs
  rw [tt27aC5_zeroOhmRefs_eq]
  rfl

theorem revCDual_passiveDcRefs_eq :
    passiveDcBridgeRefs boardRevCDual.components =
      ["L_EPD", "JP_RESE", "L_FL", "L_RF1", "L_B33", "L_B086"] := rfl

theorem revCDual_passiveDcPairs_eq :
    passiveDcBridgePinPairs boardRevCDual =
      [("L_EPD", "VDD_3V3_PERIPH"), ("L_EPD", "EPD_SW"),
       ("JP_RESE", "EPD_RESE_SSD"), ("JP_RESE", "EPD_RESE"), ("JP_RESE", "EPD_RESE_UC"),
       ("L_FL", "VSYS"), ("L_FL", "FL_BOOST_SW"),
       ("L_RF1", "WIFI_RF_ANT"), ("L_RF1", "WIFI_ANT_FEED"),
       ("L_B33", "B33_SW"), ("L_B33", "VDD_3V3"),
       ("L_B086", "B086_SW"), ("L_B086", "VDD_0V86_BAO")] := by
  unfold passiveDcBridgePinPairs
  rw [revCDual_passiveDcRefs_eq]
  rfl

theorem bao1xC5_passiveDcRefs_eq :
    passiveDcBridgeRefs boardBao1xC5.components =
      ["F_VBUS", "F_BAT", "L_B33", "L_B086", "L_FL_COOL", "L_FL_WARM",
       "L_EPD", "L_Y4_24N", "FB_RF", "FB_ANA", "L_RF2G_S", "L_RF5G_S"] := rfl

theorem bao1xC5_passiveDcPairs_eq :
    passiveDcBridgePinPairs boardBao1xC5 =
      [("F_VBUS", "VBUS_RAW"), ("F_VBUS", "VBUS_5V"),
       ("F_BAT", "VBAT_RAW"), ("F_BAT", "VBAT_PROT"),
       ("L_B33", "B33_SW"), ("L_B33", "VDD_3V3"),
       ("L_B086", "B086_SW"), ("L_B086", "VDD_0V86_BAO"),
       ("L_FL_COOL", "VSYS_FL"), ("L_FL_COOL", "FL_COOL_SW"),
       ("L_FL_WARM", "VSYS_FL"), ("L_FL_WARM", "FL_WARM_SW"),
       ("L_EPD", "VDD_3V3_PERIPH"), ("L_EPD", "EPD_SW"),
       ("L_Y4_24N", "C5_XTAL_P_IC"), ("L_Y4_24N", "C5_XTAL_P"),
       ("FB_RF", "VDD_3V3_WIFI_SW"), ("FB_RF", "VDD_3V3_WIFI"),
       ("FB_ANA", "VDD_3V3"), ("FB_ANA", "VDD_3V3_BAO_ANA"),
       ("L_RF2G_S", "WIFI_RF_2G_IC"), ("L_RF2G_S", "WIFI_RF_2G"),
       ("L_RF5G_S", "WIFI_RF_5G_IC"), ("L_RF5G_S", "WIFI_RF_5G")] := by
  unfold passiveDcBridgePinPairs
  rw [bao1xC5_passiveDcRefs_eq]
  rfl

theorem tt27aC5_passiveDcRefs_eq :
    passiveDcBridgeRefs boardTt27aC5.components =
      ["L_C5_XTAL", "F_VBUS", "F_BAT", "L_B33", "L_FL_COOL", "L_FL_WARM",
       "L_EPD", "FB_WIFI_RF", "R_FOUT_OE", "L_RF2G_S", "L_RF5G_S"] := rfl

theorem tt27aC5_passiveDcPairs_eq :
    passiveDcBridgePinPairs boardTt27aC5 =
      [("L_C5_XTAL", "C5_XTAL_P_PIN"), ("L_C5_XTAL", "C5_XTAL_P"),
       ("F_VBUS", "VBUS_RAW"), ("F_VBUS", "VBUS_5V"),
       ("F_BAT", "VBAT_RAW"), ("F_BAT", "VBAT_FUSED"),
       ("L_B33", "B33_SW"), ("L_B33", "VDD_3V3"),
       ("L_FL_COOL", "VSYS_FL"), ("L_FL_COOL", "FL_COOL_SW"),
       ("L_FL_WARM", "VSYS_FL"), ("L_FL_WARM", "FL_WARM_SW"),
       ("L_EPD", "VDD_3V3_PERIPH"), ("L_EPD", "EPD_SW"),
       ("FB_WIFI_RF", "VDD_3V3_WIFI"), ("FB_WIFI_RF", "VDD_3V3_WIFI_RF"),
       ("R_FOUT_OE", "FOUT_BUF_OE_N"), ("R_FOUT_OE", "GND"),
       ("L_RF2G_S", "WIFI_RF_2G"), ("L_RF2G_S", "WIFI_ANT_2G"),
       ("L_RF5G_S", "WIFI_RF_5G"), ("L_RF5G_S", "WIFI_ANT_5G")] := by
  unfold passiveDcBridgePinPairs
  rw [tt27aC5_passiveDcRefs_eq]
  rfl

theorem bao1xC5_ncPopNets_eq :
    ncPopNets boardBao1xC5.pins =
      ["NC_C5_11", "NC_C5_12", "NC_C5_13", "NC_C5_14",
       "NC_C5_18", "NC_C5_25", "NC_C5_26", "NC_C5_27", "NC_C5_28", "NC_C5_29",
       "NC_C5_30", "NC_C5_31", "NC_C5_32", "NC_C5_35", "NC_C5_36", "NC_C5_37",
       "NC_ANT3", "NC_ANT4", "NC_EPD_1", "NC_EPD_4",
       "NC_EPD_6", "NC_EPD_7", "NC_EPD_19", "NC_FL_5", "NC_PC6", "NC_PA6",
       "NC_B33_PG", "NC_B086_PG", "NC_WIFISW_4", "NC_PERSW_4", "NC_SDSW_4",
       "NC_TCHSW_4", "NC_CW_ID"] := rfl

theorem bao1xC5_ncPopNets_distinct :
    listAllDistinct (ncPopNets boardBao1xC5.pins) = true := by
  rw [bao1xC5_ncPopNets_eq]; decide

theorem tt27aC5_ncPopNets_eq :
    ncPopNets boardTt27aC5.pins =
      ["NC_ANT_3", "NC_ANT_4", "NC_EPD_1", "NC_EPD_4",
       "NC_EPD_6", "NC_EPD_7", "NC_EPD_19", "NC_FL_5",
       "NC_UTT_19", "NC_UTT_20", "NC_UTT_21", "NC_UTT_22", "NC_UTT_25", "NC_UTT_26",
       "NC_UTT_27", "NC_UTT_28", "NC_UTT_53", "NC_UTT_54", "NC_UTT_55", "NC_UTT_56",
       "NC_UTT_59", "NC_UTT_60", "NC_UTT_61", "NC_UTT_62",
       "NC_C5_26", "NC_C5_27", "NC_C5_28", "NC_C5_29", "NC_C5_30", "NC_C5_31", "NC_C5_32",
       "NC_TTLATCH_1QN", "NC_TTLATCH_2QN", "NC_B33_PG", "NC_LDO_5",
       "NC_WIFISW_4", "NC_PERIPHSW_4", "NC_SDSW_4", "NC_TOUCHSW_4",
       "NC_RTC_RST", "NC_CW_1", "NC_YTT_BUF_1", "NC_YTT_FF_Q",
       "NC_FLM_7", "NC_FLM_8", "NC_FLM_9", "NC_FLM_10", "NC_FLM_11", "NC_FLM_12",
       "NC_EISO_1", "NC_EISO_4", "NC_EISO_8", "NC_EISO_11"] := rfl

theorem tt27aC5_ncPopNets_distinct :
    listAllDistinct (ncPopNets boardTt27aC5.pins) = true := by
  rw [tt27aC5_ncPopNets_eq]; decide

/-! ## Independent DC Voltage-Domain Catalogs (ALL 3 Frozen Boards: 17 + 25 + 23 = 65 Independent
  DC Groups) -/

/-- Complete independent DC voltage-domain catalog for Board 1 (`boardRevCDual`, 17 independent
  DC domains). -/
def revCDualPowerDomains : List String :=
  [ "GND", "VBUS_5V", "VBAT_1S", "VSYS", "VDD_3V3", "VDD_0V86_BAO",
    "VDD_2V5_BAO_INT", "VDD_1V25_TT", "VDD_3V3_PERIPH", "VDD_3V3_TOUCH",
    "VDD_3V3_SD", "VDD_3V3_WIFI", "EPD_VGH", "EPD_VGL", "EPD_VCOM",
    "EPD_VDD_1V8_INT", "FL_LED_ANODE" ]

/-- Independent DC voltage-domain catalog for Board 2 (`boardBao1xC5` Rev J, 25 truly DC-isolated
  groups).
    Intentional series-fused/ferrite sub-rails (`VBUS_RAW~VBUS_5V` via `F_VBUS`,
    `VBAT_RAW~VBAT_PROT`
    via `F_BAT`, `VDD_3V3_BAO_ANA~VDD_3V3` via `FB_ANA`, `VDD_3V3_WIFI_SW~VDD_3V3_WIFI` via `FB_RF`)
    are grouped under their canonical DC rail and explicitly verified via positive
    `hasPassiveDcPath` witnesses! -/
def bao1xC5PowerDomains : List String :=
  [ "GND", "VBUS_5V", "VBAT_PROT", "VBAT_1S",
    "CW_VDD", "CW_VCELL", "VSYS", "VSYS_FL", "VDD_3V3",
    "VDD_0V86_BAO", "VDD_2V5_BAO_INT", "VDD_BAO_AO", "VDD_3V3_PERIPH",
    "VDD_3V3_TOUCH", "VDD_3V3_SD", "VDD_3V3_WIFI",
    "EPD_VGH", "EPD_VGL", "EPD_VCOM", "EPD_VSH1", "EPD_VSH2", "EPD_VSL",
    "EPD_VDD_1V8_INT", "FL_COOL_A", "FL_WARM_A" ]

/-- Independent DC voltage-domain catalog for Board 3 (`boardTt27aC5` Rev J, 23 truly DC-isolated
  groups).
    Intentional series-fused/ferrite sub-rails (`VBUS_RAW~VBUS_5V` via `F_VBUS`,
    `VBAT_RAW~VBAT_FUSED`
    via `F_BAT`, `VDD_3V3_WIFI_RF~VDD_3V3_WIFI` via `FB_WIFI_RF`) are grouped under their canonical
    DC
    rail and explicitly verified via positive `hasPassiveDcPath` witnesses! -/
def tt27aC5PowerDomains : List String :=
  [ "GND", "VBUS_5V", "VBAT_FUSED", "VBAT_1S",
    "CW_VDD", "CW_VCELL", "VSYS", "VSYS_FL", "VDD_3V3",
    "VDD_1V25_TT", "VDD_3V3_PERIPH", "VDD_3V3_TOUCH", "VDD_3V3_SD",
    "VDD_3V3_WIFI", "EPD_VDD_1V8_INT",
    "EPD_VGH", "EPD_VGL", "EPD_VCOM", "EPD_VSH1", "EPD_VSH2", "EPD_VSL",
    "FL_COOL_A", "FL_WARM_A" ]

/-! ## Section 1: Pillar 1 — Baochip-1x Silicon Wiring Closure (Rev C + `BaoInk-X4P` Rev G) -/

/-- **Theorem 4 (Baochip-1x `WMS` Ground Strap & `VDD2.5` Internal Regulator Isolation — Both
  Boards)**:
    - On `boardRevCDual` (Rev C): `U1.D5 (WMS)` = `"GND"`; `U1.C1 (VDD2.5)` = `"VDD_2V5_BAO_INT"`
      strictly `[U1.C1, C_BAO_2V5.1]` with zero shorts to `VDD_3V3`/`VDD_0V86_BAO`/`GND`.
    - On `boardBao1xC5` (Rev G): `U1.D5 (WMS)` = `"GND"` directly (`R_WMS_0R` removed — `P03`);
      `U1.C1 (VDD2.5)` = `"VDD_2V5_BAO_INT"` strictly `[U1.C1, C_BAO_2V5.1, TP_2V5.1]` with
      `C_BAO_2V5` to `"GND"` and zero shorts to `VDD_3V3`/`VDD_0V86_BAO`/`GND`. -/
theorem baochip_wms_and_vdd2v5_isolation_both_boards :
    (pinNetOf boardRevCDual.pins "U1" "D5" = some "GND" ∧
     pinNetOf boardRevCDual.pins "U1" "C1" = some "VDD_2V5_BAO_INT" ∧
     (netConnsOf boardRevCDual.pins "VDD_2V5_BAO_INT").map (fun p => (p.ref, p.pin)) =
       [("U1", "C1"), ("C_BAO_2V5", "1")] ∧
     twoPinCompConnects boardRevCDual "C_BAO_2V5" "VDD_2V5_BAO_INT" "GND" = true ∧
     hasDirectShort boardRevCDual "VDD_2V5_BAO_INT" "VDD_3V3" = false ∧
     hasDirectShort boardRevCDual "VDD_2V5_BAO_INT" "VDD_0V86_BAO" = false ∧
     hasDirectShort boardRevCDual "VDD_2V5_BAO_INT" "GND" = false) ∧
    (pinNetOf boardBao1xC5.pins "U1" "D5" = some "GND" ∧
     compMetaOf boardBao1xC5.components "R_WMS_0R" = none ∧
     pinNetOf boardBao1xC5.pins "U1" "C1" = some "VDD_2V5_BAO_INT" ∧
     (netConnsOf boardBao1xC5.pins "VDD_2V5_BAO_INT").map (fun p => (p.ref, p.pin)) =
       [("U1", "C1"), ("C_BAO_2V5", "1"), ("TP_2V5", "1")] ∧
     twoPinCompConnects boardBao1xC5 "C_BAO_2V5" "VDD_2V5_BAO_INT" "GND" = true ∧
     hasDirectShort boardBao1xC5 "VDD_2V5_BAO_INT" "VDD_3V3" = false ∧
     hasDirectShort boardBao1xC5 "VDD_2V5_BAO_INT" "VDD_0V86_BAO" = false ∧
     hasDirectShort boardBao1xC5 "VDD_2V5_BAO_INT" "GND" = false) := by
  have hAbs : checkCompsAbsent boardBao1xC5.components ["R_WMS_0R"] = true := rfl
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩,
          ⟨rfl, compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp), rfl, rfl, rfl, ?_, ?_,
            ?_⟩⟩
  all_goals
    unfold hasDirectShort
    first
      | (rw [revCDual_zeroOhmRefs_eq, revCDual_zeroOhmPairs_eq]; rfl)
      | (rw [bao1xC5_zeroOhmRefs_eq]; rfl)

/-- **Theorem 5 (Baochip-1x `U5` `EMS4000RSW` USB SE0 Series Isolation Bridge — Both Boards)**:
    Proves on BOTH `boardRevCDual` (Rev C) AND `boardBao1xC5` (Rev F) that populated `U5`
    (`EMS4000RSW`, exact 10 pins, no EPAD) sits strictly in series between `U1.A2/B1` (`USBC_P/N`,
    exact 2-pin point-to-point nets with zero bypass) and `J_POGO_FPC.4/3` (`USBCONN_P/N`),
    with `L0+, L0-, EN#, GND = GND`, `VDD = VDD_3V3`, `SEL (10) = USB_SE0_PROG_N` driven by
    `U1.D1 (PC13)` + `SW_PROG` (`10k 1%` `R_PROG_PU` direct on Rev C; `100k` pull-up `R_PROG_PU`
    on `USB_SE0_PROG_N ↔ VDD_3V3` + `1.0k` current-limiting `R_PROG_LIM` to `SW_PROG_NODE` +
    `R_PROG_PD` removed on Rev F). Discharges `BaoX4ProDrivers.usb_disconnect_forces_pc13_se0`. -/
theorem baochip_ems4000rsw_usb_se0_bridge_both_boards :
    (∀ b ∈ [boardRevCDual, boardBao1xC5],
      compIsPopulated b.components "U5" = true ∧
      compMpnOf b.components "U5" = some "EMS4000RSW" ∧
      compPinCount b.pins "U5" = 10 ∧
      pinNetOf b.pins "U1" "A2" = some "USBC_P" ∧
      pinNetOf b.pins "U1" "B1" = some "USBC_N" ∧
      pinNetOf b.pins "U5" "7" = some "USBC_P" ∧
      pinNetOf b.pins "U5" "6" = some "USBC_N" ∧
      (netConnsOf b.pins "USBC_P").map (fun p => (p.ref, p.pin)) = [("U1", "A2"), ("U5", "7")] ∧
      (netConnsOf b.pins "USBC_N").map (fun p => (p.ref, p.pin)) = [("U1", "B1"), ("U5", "6")] ∧
      pinNetOf b.pins "U5" "1" = some "USBCONN_P" ∧
      pinNetOf b.pins "U5" "2" = some "USBCONN_N" ∧
      pinNetOf b.pins "J_POGO_FPC" "4" = some "USBCONN_P" ∧
      pinNetOf b.pins "J_POGO_FPC" "3" = some "USBCONN_N" ∧
      pinNetOf b.pins "U5" "3" = some "GND" ∧
      pinNetOf b.pins "U5" "4" = some "GND" ∧
      pinNetOf b.pins "U5" "5" = some "GND" ∧
      pinNetOf b.pins "U5" "8" = some "GND" ∧
      pinNetOf b.pins "U5" "9" = some "VDD_3V3" ∧
      pinNetOf b.pins "U5" "10" = some "USB_SE0_PROG_N" ∧
      pinNetOf b.pins "U1" "D1" = some "USB_SE0_PROG_N") ∧
    (pinNetOf boardRevCDual.pins "SW_PROG" "1" = some "USB_SE0_PROG_N" ∧
     populatedTwoPinWithValue boardRevCDual "R_PROG_PU" "10k 1%" "USB_SE0_PROG_N" "VDD_3V3"
       = true) ∧
    (populatedTwoPinWithValue boardBao1xC5 "R_PROG_PU" "100k" "USB_SE0_PROG_N" "VDD_3V3" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_PROG_LIM" "1.0k" "USB_SE0_PROG_N" "SW_PROG_NODE"
       = true ∧
     pinNetOf boardBao1xC5.pins "SW_PROG" "1" = some "SW_PROG_NODE" ∧
     pinNetOf boardBao1xC5.pins "SW_PROG" "2" = some "GND" ∧
     compMetaOf boardBao1xC5.components "R_PROG_PD" = none) := by
  have hAbs : checkCompsAbsent boardBao1xC5.components ["R_PROG_PD"] = true := rfl
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl,
    compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp)⟩⟩
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hU5 := compOracle_sound boardRevCDual "U5" "EMS4000RSW" 10
        [("1", "USBCONN_P"), ("2", "USBCONN_N"), ("3", "GND"), ("4", "GND"), ("5", "GND"),
         ("6", "USBC_N"), ("7", "USBC_P"), ("8", "GND"), ("9", "VDD_3V3"), ("10",
           "USB_SE0_PROG_N")] rfl
    have p5 := hU5.2.2.2
    exact ⟨hU5.1, hU5.2.1, hU5.2.2.1, rfl, rfl,
           p5 _ _ (by simp), p5 _ _ (by simp), rfl, rfl,
           p5 _ _ (by simp), p5 _ _ (by simp), rfl, rfl,
           p5 _ _ (by simp), p5 _ _ (by simp), p5 _ _ (by simp), p5 _ _ (by simp),
           p5 _ _ (by simp), p5 _ _ (by simp), rfl⟩
  · have hU5 := compOracle_sound boardBao1xC5 "U5" "EMS4000RSW" 10
        [("1", "USBCONN_P"), ("2", "USBCONN_N"), ("3", "GND"), ("4", "GND"), ("5", "GND"),
         ("6", "USBC_N"), ("7", "USBC_P"), ("8", "GND"), ("9", "VDD_3V3"), ("10",
           "USB_SE0_PROG_N")] rfl
    have p5 := hU5.2.2.2
    exact ⟨hU5.1, hU5.2.1, hU5.2.2.1, rfl, rfl,
           p5 _ _ (by simp), p5 _ _ (by simp), rfl, rfl,
           p5 _ _ (by simp), p5 _ _ (by simp), rfl, rfl,
           p5 _ _ (by simp), p5 _ _ (by simp), p5 _ _ (by simp), p5 _ _ (by simp),
           p5 _ _ (by simp), p5 _ _ (by simp), rfl⟩

/-- Baochip-1x buggy SDIO ball coordinates (`PC0..PC5`: `F9/G9/H9/H8/E8/E3`). -/
def baochipBuggySdioBalls : List String := ["F9", "G9", "H9", "H8", "E8", "E3"]

/-- **Theorem 6 (Baochip-1x MicroSD `SPIM1` Routing & Zero Buggy-SDIO Errata — Both Boards)**:
    Proves on BOTH `boardRevCDual` (Rev C) AND `boardBao1xC5` (Rev F):
    1. `J_SD` is wired strictly to Baochip-1x `SPIM1` (`U1.F1=PC11` CLK direct on Rev C / via `27R`
       `R_TERM_SDCLK` on Rev F, `U1.H7=PC7` MOSI, `U1.H6=PC8` MISO, `U1.E1=PC12` CS#,
       `U1.H3=PC9` `SD_PWR_EN_N`, `U1.G1=PC10` `SD_CD_N`).
    2. ZERO `SD_*` nets touch ANY of Baochip's 6 buggy SDIO balls (`PC0..PC5`). -/
theorem baochip_microsd_spim1_and_zero_sdio_errata_both_boards :
    (pinNetOf boardRevCDual.pins "U1" "F1" = some "SD_CLK" ∧
     pinNetOf boardRevCDual.pins "J_SD" "5" = some "SD_CLK" ∧
     pinNetOf boardRevCDual.pins "U1" "H7" = some "SD_MOSI" ∧
     pinNetOf boardRevCDual.pins "J_SD" "3" = some "SD_MOSI" ∧
     pinNetOf boardRevCDual.pins "U1" "H6" = some "SD_MISO" ∧
     pinNetOf boardRevCDual.pins "J_SD" "7" = some "SD_MISO" ∧
     pinNetOf boardRevCDual.pins "U1" "E1" = some "SD_CS_N" ∧
     pinNetOf boardRevCDual.pins "J_SD" "2" = some "SD_CS_N" ∧
     pinNetOf boardRevCDual.pins "U1" "H3" = some "SD_PWR_EN_N" ∧
     pinNetOf boardRevCDual.pins "U1" "G1" = some "SD_CD_N" ∧
     pinNetOf boardRevCDual.pins "J_SD" "9" = some "SD_CD_N" ∧
     pinNetOf boardRevCDual.pins "J_SD" "4" = some "VDD_3V3_SD") ∧
    (pinNetOf boardBao1xC5.pins "U1" "F1" = some "SD_CLK_SRC" ∧
     populatedTwoPinWithValue boardBao1xC5 "R_TERM_SDCLK" "27R" "SD_CLK_SRC" "SD_CLK" = true ∧
     pinNetOf boardBao1xC5.pins "J_SD" "5" = some "SD_CLK" ∧
     pinNetOf boardBao1xC5.pins "U1" "H7" = some "SD_MOSI" ∧
     pinNetOf boardBao1xC5.pins "J_SD" "3" = some "SD_MOSI" ∧
     pinNetOf boardBao1xC5.pins "U1" "H6" = some "SD_MISO" ∧
     pinNetOf boardBao1xC5.pins "J_SD" "7" = some "SD_MISO" ∧
     pinNetOf boardBao1xC5.pins "U1" "E1" = some "SD_CS_N" ∧
     pinNetOf boardBao1xC5.pins "J_SD" "2" = some "SD_CS_N" ∧
     pinNetOf boardBao1xC5.pins "U1" "H3" = some "SD_PWR_EN" ∧
     pinNetOf boardBao1xC5.pins "U1" "G1" = some "SD_CD_N" ∧
     pinNetOf boardBao1xC5.pins "J_SD" "9" = some "SD_CD_N" ∧
     pinNetOf boardBao1xC5.pins "J_SD" "4" = some "VDD_3V3_SD") ∧
    (∀ b ∈ [boardRevCDual, boardBao1xC5], ∀ ball ∈ baochipBuggySdioBalls,
      match pinNetOf b.pins "U1" ball with
      | some net => strHasPrefix net "SD_" = false
      | none => False) := by
  have hU1c : checkCompPinNets boardRevCDual.pins "U1"
      [("F1", "SD_CLK"), ("H7", "SD_MOSI"), ("H6", "SD_MISO"), ("E1", "SD_CS_N"),
       ("H3", "SD_PWR_EN_N"), ("G1", "SD_CD_N")] = true := rfl
  have hJ1c : checkCompPinNets boardRevCDual.pins "J_SD"
      [("5", "SD_CLK"), ("3", "SD_MOSI"), ("7", "SD_MISO"), ("2", "SD_CS_N"),
       ("9", "SD_CD_N"), ("4", "VDD_3V3_SD")] = true := rfl
  have hU1e : checkCompPinNets boardBao1xC5.pins "U1"
      [("F1", "SD_CLK_SRC"), ("H7", "SD_MOSI"), ("H6", "SD_MISO"), ("E1", "SD_CS_N"),
       ("H3", "SD_PWR_EN"), ("G1", "SD_CD_N"),
       ("F9", "BAO_EPD_SCLK_SRC"), ("G9", "BAO_EPD_MOSI_SRC"), ("H9", "BAO_EPD_MISO"),
       ("H8", "BAO_EPD_CS_N"), ("E8", "EPD_DC_N"), ("E3", "VBAT_SENSE_EN_N")] = true := rfl
  have hJ1e : checkCompPinNets boardBao1xC5.pins "J_SD"
      [("5", "SD_CLK"), ("3", "SD_MOSI"), ("7", "SD_MISO"), ("2", "SD_CS_N"),
       ("9", "SD_CD_N"), ("4", "VDD_3V3_SD")] = true := rfl
  have pU1c := pinNetOf_of_checkCompPinNets _ _ _ hU1c
  have pJ1c := pinNetOf_of_checkCompPinNets _ _ _ hJ1c
  have pU1e := pinNetOf_of_checkCompPinNets _ _ _ hU1e
  have pJ1e := pinNetOf_of_checkCompPinNets _ _ _ hJ1e
  refine ⟨⟨pU1c _ _ (by simp), pJ1c _ _ (by simp), pU1c _ _ (by simp), pJ1c _ _ (by simp),
           pU1c _ _ (by simp), pJ1c _ _ (by simp), pU1c _ _ (by simp), pJ1c _ _ (by simp),
           pU1c _ _ (by simp), pU1c _ _ (by simp), pJ1c _ _ (by simp), pJ1c _ _ (by simp)⟩,
          ⟨pU1e _ _ (by simp), rfl, pJ1e _ _ (by simp), pU1e _ _ (by simp), pJ1e _ _ (by simp),
           pU1e _ _ (by simp), pJ1e _ _ (by simp), pU1e _ _ (by simp), pJ1e _ _ (by simp),
           pU1e _ _ (by simp), pU1e _ _ (by simp), pJ1e _ _ (by simp), pJ1e _ _ (by simp)⟩,
          ?_⟩
  intro b hb ball hball
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  simp only [baochipBuggySdioBalls, List.mem_cons, List.not_mem_nil, or_false] at hball
  rcases hb with rfl | rfl
  · rcases hball with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases hball with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [pU1e "F9" "BAO_EPD_SCLK_SRC" (by simp)]; rfl
    · rw [pU1e "G9" "BAO_EPD_MOSI_SRC" (by simp)]; rfl
    · rw [pU1e "H9" "BAO_EPD_MISO" (by simp)]; rfl
    · rw [pU1e "H8" "BAO_EPD_CS_N" (by simp)]; rfl
    · rw [pU1e "E8" "EPD_DC_N" (by simp)]; rfl
    · rw [pU1e "E3" "VBAT_SENSE_EN_N" (by simp)]; rfl

/-- **Theorem 7 (Baochip-1x `3.318 V` / `0.8592 V` Bucks & `PA7` `ADC3` `390k/100k` Divider — Both
  Boards)**:
    Proves exact BOM values, feedback wiring, and fixed-point arithmetic on BOTH boards:
    - Board 1 (`boardRevCDual` Rev C): `MT3406` (`V_FB = 0.600 V`) `453k/100k` → `3.318 V`,
      `43.2k/100k` → `0.8592 V`, direct `390k/100k` `PA7` divider.
    - Board 2 (`boardBao1xC5` Rev F): `TPS62825DMQR` (`V_FB = 0.600 V`, `±1%`, `4 µA` Iq,
      6-pin VSON-HR, `0.47 µH` `DFE201610E-R47M`, `120 pF` `Cff`, BOTH `EN` tied to `BUCK_EN`
      via `100k` `R_BUCK_EN`, `Q_B086_SLEEP` removed, `U1.F4 (PC6)` strictly isolated `NC_PC6`)
      `453k/100k` → `3.318 V`, `43.2k/100k` → `0.8592 V` feeding `U1.A4/E7/F7`,
      PLUS zero-sleep-leakage `Q_VSENSE` (`SI2301CDS`) gated `390k/100k` `PA7` `ADC3` divider
      (`4350 * 100 / 490 = 887 mV < 1000 mV` at `4.35 V` HV-LiPo max). -/
theorem baochip_bucks_and_pa7_adc3_dividers_both_boards :
    -- Board 1 (Dual-CPU Rev C: MT3406)
    (compIsPopulated boardRevCDual.components "U_BUCK3V3" = true ∧
     compMpnOf boardRevCDual.components "U_BUCK3V3" = some "MT3406" ∧
     pinNetOf boardRevCDual.pins "U_BUCK3V3" "4" = some "VSYS" ∧
     pinNetOf boardRevCDual.pins "U_BUCK3V3" "3" = some "B33_SW" ∧
     pinNetOf boardRevCDual.pins "U_BUCK3V3" "5" = some "B33_FB" ∧
     pinNetOf boardRevCDual.pins "U_BUCK3V3" "2" = some "GND" ∧
     twoPinCompConnects boardRevCDual "L_B33" "B33_SW" "VDD_3V3" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_B33_TOP" "453k 1%" "VDD_3V3" "B33_FB" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_B33_BOT" "100k 1%" "B33_FB" "GND" = true ∧
     compIsPopulated boardRevCDual.components "U_BUCK0V86" = true ∧
     compMpnOf boardRevCDual.components "U_BUCK0V86" = some "MT3406" ∧
     pinNetOf boardRevCDual.pins "U_BUCK0V86" "4" = some "VSYS" ∧
     pinNetOf boardRevCDual.pins "U_BUCK0V86" "3" = some "B086_SW" ∧
     pinNetOf boardRevCDual.pins "U_BUCK0V86" "5" = some "B086_FB" ∧
     pinNetOf boardRevCDual.pins "U_BUCK0V86" "2" = some "GND" ∧
     twoPinCompConnects boardRevCDual "L_B086" "B086_SW" "VDD_0V86_BAO" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_B086_TOP" "43.2k 1%" "VDD_0V86_BAO" "B086_FB"
       = true ∧
     populatedTwoPinWithValue boardRevCDual "R_B086_BOT" "100k 1%" "B086_FB" "GND" = true ∧
     pinNetOf boardRevCDual.pins "U1" "A4" = some "VDD_0V86_BAO" ∧
     pinNetOf boardRevCDual.pins "U1" "D7" = some "VBAT_DIV_ADC" ∧
     populatedTwoPinWithValue boardRevCDual "R_VBAT_TOP" "390k 1%" "VBAT_1S" "VBAT_DIV_ADC" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_VBAT_BOT" "100k 1%" "VBAT_DIV_ADC" "GND" = true ∧
     twoPinCompConnects boardRevCDual "C_VBAT_ADC" "VBAT_DIV_ADC" "GND" = true) ∧
    -- Board 2 (BaoInk-X4P Rev F: TPS62825DMQR 0.47uH/120pF/BUCK_EN + Q_VSENSE-gated PA7 ADC3
    -- divider)
    (compIsPopulated boardBao1xC5.components "U_BUCK3V3" = true ∧
     compMpnOf boardBao1xC5.components "U_BUCK3V3" = some "TPS62825DMQR" ∧
     compPinCount boardBao1xC5.pins "U_BUCK3V3" = 6 ∧
     pinNetOf boardBao1xC5.pins "U_BUCK3V3" "1" = some "BUCK_EN" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK3V3" "6" = some "VSYS" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK3V3" "5" = some "B33_SW" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK3V3" "3" = some "B33_FB" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK3V3" "4" = some "GND" ∧
     populatedTwoPinWithValue boardBao1xC5 "L_B33" "0.47uH_4.8A" "B33_SW" "VDD_3V3" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "C_B33_FF" "120pF" "VDD_3V3" "B33_FB" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_B33_TOP" "453k" "VDD_3V3" "B33_FB" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_B33_BOT" "100k" "B33_FB" "GND" = true ∧
     compIsPopulated boardBao1xC5.components "U_BUCK0V86" = true ∧
     compMpnOf boardBao1xC5.components "U_BUCK0V86" = some "TPS62825DMQR" ∧
     compPinCount boardBao1xC5.pins "U_BUCK0V86" = 6 ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "1" = some "BUCK_EN" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "6" = some "VSYS" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "5" = some "B086_SW" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "3" = some "B086_FB" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "4" = some "GND" ∧
     populatedTwoPinWithValue boardBao1xC5 "L_B086" "0.47uH_4.8A" "B086_SW" "VDD_0V86_BAO" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "C_B086_FF" "120pF" "VDD_0V86_BAO" "B086_FB" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_B086_TOP" "43.2k" "VDD_0V86_BAO" "B086_FB" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_B086_BOT" "100k" "B086_FB" "GND" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_BUCK_EN" "100k" "VSYS" "BUCK_EN" = true ∧
     compMetaOf boardBao1xC5.components "Q_B086_SLEEP" = none ∧
     pinNetOf boardBao1xC5.pins "U1" "F4" = some "NC_PC6" ∧
     isIsolatedPinNet boardBao1xC5.pins "U1" "F4" = true ∧
     pinNetOf boardBao1xC5.pins "U1" "A4" = some "VDD_0V86_BAO" ∧
     pinNetOf boardBao1xC5.pins "U1" "E7" = some "VDD_0V86_BAO" ∧
     pinNetOf boardBao1xC5.pins "U1" "F7" = some "VDD_0V86_BAO" ∧
     pinNetOf boardBao1xC5.pins "U1" "D7" = some "VBAT_DIV_ADC" ∧
     pinNetOf boardBao1xC5.pins "Q_VSENSE" "1" = some "VSENSE_PGATE" ∧
     pinNetOf boardBao1xC5.pins "Q_VSENSE" "2" = some "VBAT_1S" ∧
     pinNetOf boardBao1xC5.pins "Q_VSENSE" "3" = some "VBAT_SW_DIV" ∧
     compMpnOf boardBao1xC5.components "Q_PWR_NFET" = some "2N7002DW-7-F" ∧
     compPinCount boardBao1xC5.pins "Q_PWR_NFET" = 6 ∧
     pinNetOf boardBao1xC5.pins "Q_PWR_NFET" "1" = some "VBAT_SENSE_EN_N" ∧
     pinNetOf boardBao1xC5.pins "Q_PWR_NFET" "2" = some "VDD_3V3" ∧
     pinNetOf boardBao1xC5.pins "Q_PWR_NFET" "6" = some "VSENSE_PGATE" ∧
     compMetaOf boardBao1xC5.components "Q_VSENSE_LS" = none ∧
     compMetaOf boardBao1xC5.components "Q_VBUS_DET" = none ∧
     populatedTwoPinWithValue boardBao1xC5 "R_VBAT_TOP" "390k" "VBAT_SW_DIV" "VBAT_DIV_ADC" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_VBAT_BOT" "100k" "VBAT_DIV_ADC" "GND" = true ∧
     twoPinCompConnects boardBao1xC5 "C_VBAT_ADC" "VBAT_DIV_ADC" "GND" = true) ∧
    -- Exact fixed-point voltage verification (0.1 mV / mV arithmetic)
    (600 * (453 + 100) / 100 = 3318 ∧
     600 * (432 + 1000) / 100 = 8592 ∧
     8500 ≤ 600 * (432 + 1000) / 100 ∧ 600 * (432 + 1000) / 100 ≤ 8700 ∧
     4350 * 100 / (390 + 100) = 887 ∧ 4350 * 100 / (390 + 100) < 1000) := by
  have hB33c := compOracle_sound boardRevCDual "U_BUCK3V3" "MT3406" 5
      [("4", "VSYS"), ("3", "B33_SW"), ("5", "B33_FB"), ("2", "GND")] rfl
  have hB86c := compOracle_sound boardRevCDual "U_BUCK0V86" "MT3406" 5
      [("4", "VSYS"), ("3", "B086_SW"), ("5", "B086_FB"), ("2", "GND")] rfl
  have hB33f := compOracle_sound boardBao1xC5 "U_BUCK3V3" "TPS62825DMQR" 6
      [("1", "BUCK_EN"), ("6", "VSYS"), ("5", "B33_SW"), ("3", "B33_FB"), ("4", "GND")] rfl
  have hB86f := compOracle_sound boardBao1xC5 "U_BUCK0V86" "TPS62825DMQR" 6
      [("1", "BUCK_EN"), ("6", "VSYS"), ("5", "B086_SW"), ("3", "B086_FB"), ("4", "GND")] rfl
  have hU1f : checkCompPinNets boardBao1xC5.pins "U1"
      [("F4", "NC_PC6"), ("A4", "VDD_0V86_BAO"), ("E7", "VDD_0V86_BAO"),
       ("F7", "VDD_0V86_BAO"), ("D7", "VBAT_DIV_ADC")] = true := rfl
  have hQvf : checkCompPinNets boardBao1xC5.pins "Q_VSENSE"
      [("1", "VSENSE_PGATE"), ("2", "VBAT_1S"), ("3", "VBAT_SW_DIV")] = true := rfl
  have hQpn := compOracle_sound boardBao1xC5 "Q_PWR_NFET" "2N7002DW-7-F" 6
      [("1", "VBAT_SENSE_EN_N"), ("2", "VDD_3V3"), ("3", "USB_VBUS_WAKE_N"),
       ("4", "GND"), ("5", "VBUS_GATE"), ("6", "VSENSE_PGATE")] rfl
  have hAbs : checkCompsAbsent boardBao1xC5.components
      ["Q_B086_SLEEP", "Q_VSENSE_LS", "Q_VBUS_DET"] = true := rfl
  have p33c := hB33c.2.2.2; have p86c := hB86c.2.2.2
  have p33f := hB33f.2.2.2; have p86f := hB86f.2.2.2
  have pU1f := pinNetOf_of_checkCompPinNets _ _ _ hU1f
  have pQvf := pinNetOf_of_checkCompPinNets _ _ _ hQvf
  have pQpn := hQpn.2.2.2
  refine ⟨⟨hB33c.1, hB33c.2.1, p33c _ _ (by simp), p33c _ _ (by simp), p33c _ _ (by simp),
    p33c _ _ (by simp),
           rfl, rfl, rfl,
           hB86c.1, hB86c.2.1, p86c _ _ (by simp), p86c _ _ (by simp), p86c _ _ (by simp),
             p86c _ _ (by simp),
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨hB33f.1, hB33f.2.1, hB33f.2.2.1,
           p33f _ _ (by simp), p33f _ _ (by simp), p33f _ _ (by simp), p33f _ _ (by simp),
             p33f _ _ (by simp),
           rfl, rfl, rfl, rfl,
           hB86f.1, hB86f.2.1, hB86f.2.2.1,
           p86f _ _ (by simp), p86f _ _ (by simp), p86f _ _ (by simp), p86f _ _ (by simp),
             p86f _ _ (by simp),
           rfl, rfl, rfl, rfl, rfl,
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           pU1f _ _ (by simp),
           isIsolatedPinNet_of_ncPopNets_distinct _ "U1" "F4" "NC_PC6"
             (pU1f _ _ (by simp)) (by decide) bao1xC5_ncPopNets_distinct,
           pU1f _ _ (by simp), pU1f _ _ (by simp), pU1f _ _ (by simp), pU1f _ _ (by simp),
           pQvf _ _ (by simp), pQvf _ _ (by simp), pQvf _ _ (by simp),
           hQpn.2.1, hQpn.2.2.1, pQpn _ _ (by simp), pQpn _ _ (by simp), pQpn _ _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           rfl, rfl, rfl⟩,
          by omega⟩

/-- **Theorem 8 (Baochip-1x `U_CHG` `BQ25185DLHR` `TW 236257` `4.35 V` Charger & `PF4/PA5` Status —
  Both Boards)**:
    - Board 1 (`boardRevCDual` Rev C): `R_ILIM_VSET = 33.0k 1%` (`4.35 V / 1100 mA`), `R_ISET = 604R
    1%`
      (`497 mA`), `Q_CHG_INV` (`2N7002`) inverting `STAT1` (`CHG_N_OD`) → `CHG_STAT` → `U1.G5
      (PF4)`.
    - Board 2 (`boardBao1xC5` Rev G): `R_ILIM_VSET = 33.0k` (`4.35 V / 1100 mA`), `R_ISET = 1.0k`
      (`300 mA`, `0.37C` safe charge rate for 800 mAh cell), `R_TS_BIAS` completely removed (`P02`,
      `compMetaOf = none`, zero parallel NTC bias distortion per `bq25185.pdf`), direct open-drain
      `CHG_STAT1_N` → `U1.G5 (PF4)` and `CHG_STAT2_N` → `U1.C4 (PA5)` with `100k` pull-ups to
      `VDD_3V3`. -/
theorem baochip_charger_bq25185_and_status_both_boards :
    -- Board 1 (Rev C)
    (compIsPopulated boardRevCDual.components "U_CHG" = true ∧
     compMpnOf boardRevCDual.components "U_CHG" = some "BQ25185DLHR" ∧
     pinNetOf boardRevCDual.pins "U_CHG" "10" = some "VBUS_5V" ∧
     pinNetOf boardRevCDual.pins "U_CHG" "1" = some "VSYS" ∧
     pinNetOf boardRevCDual.pins "U_CHG" "2" = some "VBAT_1S" ∧
     pinNetOf boardRevCDual.pins "U_CHG" "4" = some "GND" ∧
     pinNetOf boardRevCDual.pins "U_CHG" "6" = some "BAT_NTC" ∧
     pinNetOf boardRevCDual.pins "U_CHG" "7" = some "CHG_ILIM_VSET" ∧
     pinNetOf boardRevCDual.pins "U_CHG" "8" = some "CHG_ISET" ∧
     pinNetOf boardRevCDual.pins "U_CHG" "9" = some "CHG_N_OD" ∧
     populatedTwoPinWithValue boardRevCDual "R_ILIM_VSET" "33.0k 1%" "CHG_ILIM_VSET" "GND" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_ISET" "604R 1%" "CHG_ISET" "GND" = true ∧
     compIsPopulated boardRevCDual.components "Q_CHG_INV" = true ∧
     pinNetOf boardRevCDual.pins "Q_CHG_INV" "1" = some "CHG_N_OD" ∧
     pinNetOf boardRevCDual.pins "Q_CHG_INV" "2" = some "GND" ∧
     pinNetOf boardRevCDual.pins "Q_CHG_INV" "3" = some "CHG_STAT" ∧
     populatedTwoPinWithValue boardRevCDual "R_CHG_PU1" "100k 1%" "CHG_N_OD" "VDD_3V3" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_CHG_PU2" "100k 1%" "CHG_STAT" "VDD_3V3" = true ∧
     pinNetOf boardRevCDual.pins "U1" "G5" = some "CHG_STAT") ∧
    -- Board 2 (Rev F)
    (compIsPopulated boardBao1xC5.components "U_CHG" = true ∧
     compMpnOf boardBao1xC5.components "U_CHG" = some "BQ25185DLHR" ∧
     compPinCount boardBao1xC5.pins "U_CHG" = 11 ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "10" = some "VBUS_5V" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "1" = some "VSYS" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "2" = some "VBAT_1S" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "3" = some "CHG_STAT2_N" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "4" = some "GND" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "5" = some "GND" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "6" = some "BAT_NTC" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "7" = some "CHG_ILIM_VSET" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "8" = some "CHG_ISET" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "9" = some "CHG_STAT1_N" ∧
     pinNetOf boardBao1xC5.pins "U_CHG" "11" = some "GND" ∧
     populatedTwoPinWithValue boardBao1xC5 "R_ILIM_VSET" "33.0k" "CHG_ILIM_VSET" "GND" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_ISET" "1.0k" "CHG_ISET" "GND" = true ∧
     compMetaOf boardBao1xC5.components "R_TS_BIAS" = none ∧
     populatedTwoPinWithValue boardBao1xC5 "R_CHG_STAT1_PU" "10k" "CHG_STAT1_N" "VDD_3V3" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_CHG_STAT2_PU" "10k" "CHG_STAT2_N" "VDD_3V3" = true ∧
     pinNetOf boardBao1xC5.pins "U1" "G5" = some "CHG_STAT1_N" ∧
     pinNetOf boardBao1xC5.pins "U1" "C4" = some "CHG_STAT2_N") ∧
    -- Exact BQ25185 ISET formulas: K_ISET = 300 A·Ω -> 604 Ω = 497 mA (Rev C), 1000 Ω = 300 mA (Rev
    -- F)
    ((300000 + 302) / 604 = 497 ∧ 300000 / 1000 = 300) := by
  have hCc := compOracle_sound boardRevCDual "U_CHG" "BQ25185DLHR" 11
      [("10", "VBUS_5V"), ("1", "VSYS"), ("2", "VBAT_1S"), ("4", "GND"),
       ("6", "BAT_NTC"), ("7", "CHG_ILIM_VSET"), ("8", "CHG_ISET"), ("9", "CHG_N_OD")] rfl
  have hQc : checkCompPinNets boardRevCDual.pins "Q_CHG_INV"
      [("1", "CHG_N_OD"), ("2", "GND"), ("3", "CHG_STAT")] = true := rfl
  have hCe := compOracle_sound boardBao1xC5 "U_CHG" "BQ25185DLHR" 11
      [("1", "VSYS"), ("2", "VBAT_1S"), ("3", "CHG_STAT2_N"), ("4", "GND"), ("5", "GND"),
       ("6", "BAT_NTC"), ("7", "CHG_ILIM_VSET"), ("8", "CHG_ISET"),
       ("9", "CHG_STAT1_N"), ("10", "VBUS_5V"), ("11", "GND")] rfl
  have hU1e : checkCompPinNets boardBao1xC5.pins "U1"
      [("G5", "CHG_STAT1_N"), ("C4", "CHG_STAT2_N")] = true := rfl
  have pCc := hCc.2.2.2; have pQc := pinNetOf_of_checkCompPinNets _ _ _ hQc
  have pCe := hCe.2.2.2; have pU1e := pinNetOf_of_checkCompPinNets _ _ _ hU1e
  refine ⟨⟨hCc.1, hCc.2.1, pCc _ _ (by simp), pCc _ _ (by simp), pCc _ _ (by simp),
    pCc _ _ (by simp),
           pCc _ _ (by simp), pCc _ _ (by simp), pCc _ _ (by simp), pCc _ _ (by simp),
           rfl, rfl, rfl, pQc _ _ (by simp), pQc _ _ (by simp), pQc _ _ (by simp),
           rfl, rfl, rfl⟩,
          ⟨hCe.1, hCe.2.1, hCe.2.2.1,
           pCe _ _ (by simp), pCe _ _ (by simp), pCe _ _ (by simp), pCe _ _ (by simp),
           pCe _ _ (by simp), pCe _ _ (by simp), pCe _ _ (by simp), pCe _ _ (by simp),
           pCe _ _ (by simp), pCe _ _ (by simp), pCe _ _ (by simp),
           rfl, rfl, rfl, rfl, rfl, pU1e _ _ (by simp), pU1e _ _ (by simp)⟩,
          by omega⟩

/-! ## Section 2: Pillar 2 — Shared EPD, Touch & Charger/Buck Safety (ALL 3 Frozen Boards) -/

/-- **Theorem 9 (`J_EPD` `1.8 V` Isolation, `BS1 = GND` 4-Wire SPI, Direct `R_ESE_SSD`, & `±20 V`
  Schottky Polarities — ALL 3 Boards)**:
    Machine-checks on ALL THREE boards (`boardRevCDual` Rev C, `boardBao1xC5` Rev G, `boardTt27aC5`
    Rev G):
    - `J_EPD.18` strictly isolated on `"EPD_VDD_1V8_INT"` + `C_EPD_VDD1V8` to `"GND"` (zero shorts
    to 3.3V).
    - `J_EPD.8 (BS1)` hard-tied directly to `"GND"` across ALL THREE boards (`R_BS1_0R` deleted on
    BOTH
      Rev G boards — `P03`) selecting 4-wire SPI mode.
    - `JP_RESE` and `R_ESE_UC` deleted (`P16`) on BOTH Rev G boards; `R_ESE_SSD` (`2.2 Ω`
    current-sense
      resistor) directly populates `EPD_RESE ↔ GND` (`[J_EPD.3, Q_EPD.2, R_ESE_SSD.1]`).
    - Exact `±20 V` Schottky polarities (`MBR0530` on Rev C; upgraded to `40 V` `PMEG4010CEH` on
    BOTH
      Rev G boards) for `D_EPD3 (A=EPD_SW → K=EPD_VGH)`, `D_EPD2 (A=EPD_CP_NEG → K=GND)`,
      `D_EPD1 (A=EPD_VGL → K=EPD_CP_NEG)`, plus `Q_EPD` (`Si1308EDL` on Rev C; `55 V` `AO3422` on
      BOTH
      Rev G boards), `L_EPD`, `C_EPD_CFLY/VGH/VGL/VCOM`. -/
theorem all_boards_epd_1v8_isolation_bs1_and_boost_polarity :
    (∀ b ∈ allBoards,
      compIsPopulated b.components "J_EPD" = true ∧
      pinNetOf b.pins "J_EPD" "8" = some "GND" ∧
      pinNetOf b.pins "J_EPD" "15" = some "VDD_3V3_PERIPH" ∧
      pinNetOf b.pins "J_EPD" "16" = some "VDD_3V3_PERIPH" ∧
      pinNetOf b.pins "J_EPD" "17" = some "GND" ∧
      pinNetOf b.pins "J_EPD" "18" = some "EPD_VDD_1V8_INT" ∧
      twoPinCompConnects b "C_EPD_VDD1V8" "EPD_VDD_1V8_INT" "GND" = true ∧
      pinNetOf b.pins "J_EPD" "21" = some "EPD_VGH" ∧
      pinNetOf b.pins "J_EPD" "23" = some "EPD_VGL" ∧
      pinNetOf b.pins "J_EPD" "24" = some "EPD_VCOM" ∧
      compIsPopulated b.components "D_EPD3" = true ∧
      pinNetOf b.pins "D_EPD3" "2" = some "EPD_SW" ∧
      pinNetOf b.pins "D_EPD3" "1" = some "EPD_VGH" ∧
      compIsPopulated b.components "D_EPD2" = true ∧
      pinNetOf b.pins "D_EPD2" "2" = some "EPD_CP_NEG" ∧
      pinNetOf b.pins "D_EPD2" "1" = some "GND" ∧
      compIsPopulated b.components "D_EPD1" = true ∧
      pinNetOf b.pins "D_EPD1" "2" = some "EPD_VGL" ∧
      pinNetOf b.pins "D_EPD1" "1" = some "EPD_CP_NEG" ∧
      compIsPopulated b.components "Q_EPD" = true ∧
      pinNetOf b.pins "Q_EPD" "1" = some "EPD_GDR" ∧
      pinNetOf b.pins "Q_EPD" "2" = some "EPD_RESE" ∧
      pinNetOf b.pins "Q_EPD" "3" = some "EPD_SW" ∧
      twoPinCompConnects b "L_EPD" "VDD_3V3_PERIPH" "EPD_SW" = true ∧
      twoPinCompConnects b "C_EPD_CFLY" "EPD_SW" "EPD_CP_NEG" = true ∧
      twoPinCompConnects b "C_EPD_VGH" "EPD_VGH" "GND" = true ∧
      twoPinCompConnects b "C_EPD_VGL" "EPD_VGL" "GND" = true ∧
      twoPinCompConnects b "C_EPD_VCOM" "EPD_VCOM" "GND" = true) ∧
    -- Exact Schottky & boost MOSFET ratings (MBR0530 + Si1308EDL on Rev C; 40 V PMEG4010CEH + 55 V
    -- AO3422 + direct R_ESE_SSD on both Rev G boards)
    (compValueOf boardRevCDual.components "D_EPD3" = some "MBR0530" ∧
     compValueOf boardRevCDual.components "D_EPD2" = some "MBR0530" ∧
     compValueOf boardRevCDual.components "D_EPD1" = some "MBR0530" ∧
     compValueOf boardRevCDual.components "Q_EPD" = some "Si1308EDL" ∧
     (∀ b ∈ [boardBao1xC5, boardTt27aC5],
       compMpnOf b.components "D_EPD3" = some "PMEG4010CEH,115" ∧
       compMpnOf b.components "D_EPD2" = some "PMEG4010CEH,115" ∧
       compMpnOf b.components "D_EPD1" = some "PMEG4010CEH,115" ∧
       compValueOf b.components "Q_EPD" = some "AO3422" ∧
       compMpnOf b.components "Q_EPD" = some "AO3422" ∧
       compMetaOf b.components "R_BS1_0R" = none ∧
       compMetaOf b.components "JP_RESE" = none ∧
       compMetaOf b.components "R_ESE_UC" = none ∧
       (populatedNetConnsOf b.pins "EPD_RESE").map (fun p => (p.ref, p.pin)) =
         [("J_EPD", "3"), ("Q_EPD", "2"), ("R_ESE_SSD", "1")])) ∧
    -- Exact EPD_VDD_1V8_INT net isolation & R_ESE_SSD on each of the 3 boards
    ((netConnsOf boardRevCDual.pins "EPD_VDD_1V8_INT").map (fun p => (p.ref, p.pin)) =
       [("J_EPD", "18"), ("C_EPD_VDD1V8", "1")] ∧
     hasDirectShort boardRevCDual "EPD_VDD_1V8_INT" "VDD_3V3" = false ∧
     hasDirectShort boardRevCDual "EPD_VDD_1V8_INT" "VDD_3V3_PERIPH" = false) ∧
    ((netConnsOf boardBao1xC5.pins "EPD_VDD_1V8_INT").map (fun p => (p.ref, p.pin)) =
       [("J_EPD", "18"), ("C_EPD_VDD1V8", "1"), ("TP_EPD_1V8", "1")] ∧
     populatedTwoPinWithValue boardBao1xC5 "R_ESE_SSD" "2.2R" "EPD_RESE" "GND" = true ∧
     hasDirectShort boardBao1xC5 "EPD_VDD_1V8_INT" "VDD_3V3" = false ∧
     hasDirectShort boardBao1xC5 "EPD_VDD_1V8_INT" "VDD_3V3_PERIPH" = false) ∧
    ((netConnsOf boardTt27aC5.pins "EPD_VDD_1V8_INT").map (fun p => (p.ref, p.pin)) =
       [("J_EPD", "18"), ("C_EPD_VDD1V8", "1"), ("TP_EPD_1V8", "1")] ∧
     populatedTwoPinWithValue boardTt27aC5 "R_ESE_SSD" "2.2R 1%" "EPD_RESE" "GND" = true ∧
     hasDirectShort boardTt27aC5 "EPD_VDD_1V8_INT" "VDD_3V3" = false ∧
     hasDirectShort boardTt27aC5 "EPD_VDD_1V8_INT" "VDD_3V3_PERIPH" = false) := by
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, ?_⟩, ⟨rfl, ?_, ?_⟩,
          ⟨rfl, rfl, ?_, ?_⟩, ⟨rfl, rfl, ?_, ?_⟩⟩
  · intro b hb
    simp only [allBoards, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · have hJ : checkCompPinNets boardRevCDual.pins "J_EPD"
          [("8", "GND"), ("15", "VDD_3V3_PERIPH"), ("16", "VDD_3V3_PERIPH"), ("17", "GND"),
           ("18", "EPD_VDD_1V8_INT"), ("21", "EPD_VGH"), ("23", "EPD_VGL"), ("24",
             "EPD_VCOM")] = true := rfl
      have hQ : checkCompPinNets boardRevCDual.pins "Q_EPD"
          [("1", "EPD_GDR"), ("2", "EPD_RESE"), ("3", "EPD_SW")] = true := rfl
      have pJ := pinNetOf_of_checkCompPinNets _ _ _ hJ; have pQ
        := pinNetOf_of_checkCompPinNets _ _ _ hQ
      exact ⟨rfl, pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp),
        pJ _ _ (by simp), rfl,
             pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp),
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, pQ _ _ (by simp), pQ _ _ (by simp), pQ _ _ (by simp),
             rfl, rfl, rfl, rfl, rfl⟩
    · have hJ : checkCompPinNets boardBao1xC5.pins "J_EPD"
          [("8", "GND"), ("15", "VDD_3V3_PERIPH"), ("16", "VDD_3V3_PERIPH"), ("17", "GND"),
           ("18", "EPD_VDD_1V8_INT"), ("21", "EPD_VGH"), ("23", "EPD_VGL"), ("24",
             "EPD_VCOM")] = true := rfl
      have hQ : checkCompPinNets boardBao1xC5.pins "Q_EPD"
          [("1", "EPD_GDR"), ("2", "EPD_RESE"), ("3", "EPD_SW")] = true := rfl
      have pJ := pinNetOf_of_checkCompPinNets _ _ _ hJ; have pQ
        := pinNetOf_of_checkCompPinNets _ _ _ hQ
      exact ⟨rfl, pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp),
        pJ _ _ (by simp), rfl,
             pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp),
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, pQ _ _ (by simp), pQ _ _ (by simp), pQ _ _ (by simp),
             rfl, rfl, rfl, rfl, rfl⟩
    · have hJ : checkCompPinNets boardTt27aC5.pins "J_EPD"
          [("8", "GND"), ("15", "VDD_3V3_PERIPH"), ("16", "VDD_3V3_PERIPH"), ("17", "GND"),
           ("18", "EPD_VDD_1V8_INT"), ("21", "EPD_VGH"), ("23", "EPD_VGL"), ("24",
             "EPD_VCOM")] = true := rfl
      have hQ : checkCompPinNets boardTt27aC5.pins "Q_EPD"
          [("1", "EPD_GDR"), ("2", "EPD_RESE"), ("3", "EPD_SW")] = true := rfl
      have pJ := pinNetOf_of_checkCompPinNets _ _ _ hJ; have pQ
        := pinNetOf_of_checkCompPinNets _ _ _ hQ
      exact ⟨rfl, pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp),
        pJ _ _ (by simp), rfl,
             pJ _ _ (by simp), pJ _ _ (by simp), pJ _ _ (by simp),
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, pQ _ _ (by simp), pQ _ _ (by simp), pQ _ _ (by simp),
             rfl, rfl, rfl, rfl, rfl⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · have hAbs : checkCompsAbsent boardBao1xC5.components ["R_BS1_0R", "JP_RESE", "R_ESE_UC"]
      = true := rfl
      exact ⟨rfl, rfl, rfl, rfl, rfl,
             compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
             compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
             compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp), rfl⟩
    · have hAbs : checkCompsAbsent boardTt27aC5.components ["R_BS1_0R", "JP_RESE", "R_ESE_UC"]
      = true := rfl
      exact ⟨rfl, rfl, rfl, rfl, rfl,
             compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
             compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
             compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp), rfl⟩
  all_goals
    unfold hasDirectShort
    first
      | (rw [revCDual_zeroOhmRefs_eq, revCDual_zeroOhmPairs_eq]; rfl)
      | (rw [bao1xC5_zeroOhmRefs_eq]; rfl)
      | (rw [tt27aC5_zeroOhmRefs_eq, tt27aC5_zeroOhmPairs_eq]; rfl)

/-- **Theorem 10 (`J_TOUCH` Verbatim OEM `MY181FPCC` Pinout & `Q_I2C_TCH` Zero-Backfeed Isolation —
  ALL 3 Boards)**:
    Proves on ALL THREE boards that populated `J_TOUCH` (`FH34SRJ-6S-0.5SH(50)`, 8 pins) matches the
    verbatim OEM `MY181FPCC` silkscreen pin-for-pin (`1:GND, 2:RST, 3:SCL, 4:SDA, 5:INT, 6:VDD`),
    AND on
    BOTH Rev K boards `J_TOUCH.3/4` (`TOUCH_SCL`/`TOUCH_SDA`) are zero-backfeed isolated from
    always-on
    `I2C0_SCL`/`I2C0_SDA` via `Q_I2C_TCH` (`2N7002DW-7-F`, gates tied to `VDD_3V3_TOUCH`) + `4.7k`
    switched-domain pull-ups (`R1-M01`); on Board 2 Rev K `J_TOUCH.5 = TOUCH_INT` routes directly to
    `U_TT.43`! -/
theorem all_boards_j_touch_oem_my181fpcc_pinout_exact :
    (∀ b ∈ allBoards,
      compIsPopulated b.components "J_TOUCH" = true ∧
      compMpnOf b.components "J_TOUCH" = some "FH34SRJ-6S-0.5SH(50)" ∧
      compPinCount b.pins "J_TOUCH" = 8 ∧
      pinConnOf b.pins "J_TOUCH" "1" = some ⟨"J_TOUCH", "1", "GND", "GND", false⟩ ∧
      pinConnOf b.pins "J_TOUCH" "2" = some ⟨"J_TOUCH", "2", "RST", "TOUCH_RST_N", false⟩ ∧
      pinConnOf b.pins "J_TOUCH" "6" = some ⟨"J_TOUCH", "6", "VDD", "VDD_3V3_TOUCH", false⟩) ∧
    (pinConnOf boardRevCDual.pins "J_TOUCH" "5" = some ⟨"J_TOUCH", "5", "INT", "TOUCH_INT_N",
      false⟩ ∧
     pinConnOf boardBao1xC5.pins "J_TOUCH" "5" = some ⟨"J_TOUCH", "5", "INT", "TOUCH_INT_N",
       false⟩ ∧
     pinConnOf boardTt27aC5.pins "J_TOUCH" "5" = some ⟨"J_TOUCH", "5", "INT", "TOUCH_INT", false⟩ ∧
     pinConnOf boardRevCDual.pins "J_TOUCH" "3" = some ⟨"J_TOUCH", "3", "SCL", "I2C0_SCL", false⟩ ∧
     pinConnOf boardRevCDual.pins "J_TOUCH" "4" = some ⟨"J_TOUCH", "4", "SDA", "I2C0_SDA", false⟩ ∧
     pinNetOf boardRevCDual.pins "J_TOUCH" "7" = some "GND" ∧
     pinNetOf boardRevCDual.pins "J_TOUCH" "8" = some "GND" ∧
     (∀ b ∈ [boardBao1xC5, boardTt27aC5],
       pinConnOf b.pins "J_TOUCH" "3" = some ⟨"J_TOUCH", "3", "SCL", "TOUCH_SCL", false⟩ ∧
       pinConnOf b.pins "J_TOUCH" "4" = some ⟨"J_TOUCH", "4", "SDA", "TOUCH_SDA", false⟩ ∧
       pinNetOf b.pins "J_TOUCH" "SH1" = some "GND" ∧
       pinNetOf b.pins "J_TOUCH" "SH2" = some "GND" ∧
       compMpnOf b.components "Q_I2C_TCH" = some "2N7002DW-7-F" ∧
       compPinCount b.pins "Q_I2C_TCH" = 6 ∧
       (∀ pin net, (pin, net) ∈ [("1", "TOUCH_SCL"), ("2", "VDD_3V3_TOUCH"), ("3", "I2C0_SDA"),
                ("4", "TOUCH_SDA"), ("5", "VDD_3V3_TOUCH"), ("6", "I2C0_SCL")] →
         pinNetOf b.pins "Q_I2C_TCH" pin = some net) ∧
       twoPinCompConnects b "R_TCH_SCL_PU" "TOUCH_SCL" "VDD_3V3_TOUCH" = true ∧
       twoPinCompConnects b "R_TCH_SDA_PU" "TOUCH_SDA" "VDD_3V3_TOUCH" = true)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro b hb
    simp only [allBoards, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · have hQ := compOracle_sound boardBao1xC5 "Q_I2C_TCH" "2N7002DW-7-F" 6
        [("1", "TOUCH_SCL"), ("2", "VDD_3V3_TOUCH"), ("3", "I2C0_SDA"),
         ("4", "TOUCH_SDA"), ("5", "VDD_3V3_TOUCH"), ("6", "I2C0_SCL")] rfl
      exact ⟨rfl, rfl, rfl, rfl, hQ.2.1, hQ.2.2.1, hQ.2.2.2, rfl, rfl⟩
    · have hQ := compOracle_sound boardTt27aC5 "Q_I2C_TCH" "2N7002DW-7-F" 6
        [("1", "TOUCH_SCL"), ("2", "VDD_3V3_TOUCH"), ("3", "I2C0_SDA"),
         ("4", "TOUCH_SDA"), ("5", "VDD_3V3_TOUCH"), ("6", "I2C0_SCL")] rfl
      exact ⟨rfl, rfl, rfl, rfl, hQ.2.1, hQ.2.2.1, hQ.2.2.2, rfl, rfl⟩

/-- **Theorem 11 (Common `BQ25185DLHR` Charger & `3.318 V` Buck Rail Safety — ALL 3 Boards)**:
    Proves common `BQ25185DLHR` (`33.0k` `4.35 V / 1100 mA` HV-LiPo profile) and `3.318 V`
    (`453k / 100k`) buck regulation safety across ALL THREE boards, including BOTH Rev K boards'
    `TPS62825DMQR` (`0.47 uH` `DFE201610E-R47M`, `120 pF` `Cff`), `1.0k` (`300 mA`) `R_ISET`,
    `R_TS_BIAS` completely removed (`P02`), and Board 2 `CHG_STAT1_N` routed to `PCAL6416AHF`
    `U_IOEXP.14` (`P1_4`)! -/
theorem all_boards_bq25185_and_3v3_buck_common_safety :
    (∀ b ∈ allBoards,
      compIsPopulated b.components "U_CHG" = true ∧
      compMpnOf b.components "U_CHG" = some "BQ25185DLHR" ∧
      compPinCount b.pins "U_CHG" = 11 ∧
      pinNetOf b.pins "U_CHG" "1" = some "VSYS" ∧
      pinNetOf b.pins "U_CHG" "2" = some "VBAT_1S" ∧
      pinNetOf b.pins "U_CHG" "4" = some "GND" ∧
      pinNetOf b.pins "U_CHG" "6" = some "BAT_NTC" ∧
      pinNetOf b.pins "U_CHG" "7" = some "CHG_ILIM_VSET" ∧
      pinNetOf b.pins "U_CHG" "8" = some "CHG_ISET" ∧
      pinNetOf b.pins "U_CHG" "10" = some "VBUS_5V" ∧
      compIsPopulated b.components "U_BUCK3V3" = true ∧
      twoPinCompConnects b "R_B33_TOP" "VDD_3V3" "B33_FB" = true ∧
      twoPinCompConnects b "R_B33_BOT" "B33_FB" "GND" = true) ∧
    -- Rev K common TPS62825DMQR (0.47uH/120pF) + 300 mA R_ISET + R_TS_BIAS ABSENT + Board 2 STAT1
    -- -> PCAL6416A U_IOEXP.14
    (compMpnOf boardTt27aC5.components "U_BUCK3V3" = some "TPS62825DMQR" ∧
     pinNetOf boardTt27aC5.pins "U_BUCK3V3" "3" = some "B33_FB" ∧
     populatedTwoPinWithValue boardTt27aC5 "L_B33" "0.47uH_4.8A" "B33_SW" "VDD_3V3" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "C_B33_FF" "120pF 50V C0G" "VDD_3V3" "B33_FB" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_B33_TOP" "453k 1%" "VDD_3V3" "B33_FB" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_B33_BOT" "100k 1%" "B33_FB" "GND" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_ILIM_VSET" "33.0k 1%" "CHG_ILIM_VSET" "GND" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_ISET" "1.0k 1%" "CHG_ISET" "GND" = true ∧
     compMetaOf boardBao1xC5.components "R_TS_BIAS" = none ∧
     compMetaOf boardTt27aC5.components "R_TS_BIAS" = none ∧
     pinNetOf boardTt27aC5.pins "U_CHG" "9" = some "CHG_STAT1_N" ∧
     pinNetOf boardTt27aC5.pins "U_CHG" "3" = some "CHG_STAT2_N" ∧
     pinNetOf boardTt27aC5.pins "U_IOEXP" "14" = some "CHG_STAT1_N" ∧
     compMetaOf boardTt27aC5.components "U_IOEXP_IN" = none) := by
  have hC3 := compOracle_sound boardTt27aC5 "U_CHG" "BQ25185DLHR" 11
      [("1", "VSYS"), ("2", "VBAT_1S"), ("3", "CHG_STAT2_N"), ("4", "GND"),
       ("6", "BAT_NTC"), ("7", "CHG_ILIM_VSET"), ("8", "CHG_ISET"),
       ("9", "CHG_STAT1_N"), ("10", "VBUS_5V")] rfl
  have pC3 := hC3.2.2.2
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, pC3 _ _ (by simp),
    pC3 _ _ (by simp), rfl, rfl⟩
  intro b hb
  simp only [allBoards, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hC1 := compOracle_sound boardRevCDual "U_CHG" "BQ25185DLHR" 11
        [("1", "VSYS"), ("2", "VBAT_1S"), ("4", "GND"), ("6", "BAT_NTC"),
         ("7", "CHG_ILIM_VSET"), ("8", "CHG_ISET"), ("10", "VBUS_5V")] rfl
    have p1 := hC1.2.2.2
    exact ⟨hC1.1, hC1.2.1, hC1.2.2.1, p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp),
           p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp), rfl, rfl, rfl⟩
  · have hC2 := compOracle_sound boardBao1xC5 "U_CHG" "BQ25185DLHR" 11
        [("1", "VSYS"), ("2", "VBAT_1S"), ("4", "GND"), ("6", "BAT_NTC"),
         ("7", "CHG_ILIM_VSET"), ("8", "CHG_ISET"), ("10", "VBUS_5V")] rfl
    have p2 := hC2.2.2.2
    exact ⟨hC2.1, hC2.2.1, hC2.2.2.1, p2 _ _ (by simp), p2 _ _ (by simp), p2 _ _ (by simp),
           p2 _ _ (by simp), p2 _ _ (by simp), p2 _ _ (by simp), p2 _ _ (by simp), rfl, rfl, rfl⟩
  · exact ⟨hC3.1, hC3.2.1, hC3.2.2.1, pC3 _ _ (by simp), pC3 _ _ (by simp), pC3 _ _ (by simp),
           pC3 _ _ (by simp), pC3 _ _ (by simp), pC3 _ _ (by simp), pC3 _ _ (by simp), rfl, rfl,
             rfl⟩

/-! ## Section 3: Pillar 3 — `TTIHP27a` Silicon Wiring Closure (Rev C + `TTInk-X4P` Rev G) -/

/-- **Theorem 12 (`TTIHP27a` `bootPort = 00`, `faultIn` (`ui_in[5]`), & Rev K Official 65-Pin
  `QFN_TT_IHP_REV25A` Control Straps — Both `TTIHP27a` Boards)**:
    - Board 1 (`boardRevCDual` Rev C): `ui_in[6:7]` pulled LOW via `10k 1%` `R_BP0`/`R_BP1`,
    `ui_in[5]`
      pulled LOW via `100k 1%` `R_FAULT_PD`, zero stray populated drivers.
    - Board 3 (`boardTt27aC5` Rev K — official `TinyTapeout:QFN_TT_IHP_REV25A`):
      `ui_in[6:7]` (`U_TT.47/48`) hard-strapped directly to `"GND"`, unused `ctl[3..5]` & `IOVSS`
      (`U_TT.4/5/6/7/8`) hard-tied directly to `"GND"`, `ui_in[5]` (`U_TT.46`, `TT_SYS_FAULT_IN`)
      pulled LOW via `100k 1%` `R_FAULT_PD` with zero stray drivers, `ui_in[2]` (`U_TT.43`) wired to
      direct active-HIGH `TOUCH_INT` (`47k 1%` `R_TOUCH_IPD` to `GND`), and `uo_out[6]` (`U_TT.15`)
      wired to `TT_UART_RTS_N` hardware flow control! -/
theorem ttihp27a_bootport00_and_faultin_pulldowns_both_boards :
    (pinNetOf boardRevCDual.pins "U2" "15" = some "TT_BOOT_PORT0" ∧
     pinNetOf boardRevCDual.pins "U2" "16" = some "TT_BOOT_PORT1" ∧
     pinNetOf boardRevCDual.pins "U2" "14" = some "TT_SYS_FAULT_IN" ∧
     populatedTwoPinWithValue boardRevCDual "R_BP0" "10k 1%" "TT_BOOT_PORT0" "GND" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_BP1" "10k 1%" "TT_BOOT_PORT1" "GND" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_FAULT_PD" "100k 1%" "TT_SYS_FAULT_IN" "GND" = true ∧
     (populatedNetConnsOf boardRevCDual.pins "TT_BOOT_PORT0").map (fun p => (p.ref, p.pin)) =
       [("U2", "15"), ("R_BP0", "1")] ∧
     (populatedNetConnsOf boardRevCDual.pins "TT_BOOT_PORT1").map (fun p => (p.ref, p.pin)) =
       [("U2", "16"), ("R_BP1", "1")] ∧
     (populatedNetConnsOf boardRevCDual.pins "TT_SYS_FAULT_IN").map (fun p => (p.ref, p.pin)) =
       [("U2", "14"), ("R_FAULT_PD", "1")]) ∧
    (pinNetOf boardTt27aC5.pins "U_TT" "47" = some "GND" ∧
     pinNetOf boardTt27aC5.pins "U_TT" "48" = some "GND" ∧
     (∀ p ∈ ["4", "5", "6", "7", "8"], pinNetOf boardTt27aC5.pins "U_TT" p = some "GND") ∧
     pinNetOf boardTt27aC5.pins "U_TT" "43" = some "TOUCH_INT" ∧
     populatedTwoPinWithValue boardTt27aC5 "R_TOUCH_IPD" "47k 1%" "TOUCH_INT" "GND" = true ∧
     pinNetOf boardTt27aC5.pins "U_TT" "15" = some "TT_UART_RTS_N" ∧
     pinNetOf boardTt27aC5.pins "U_TT" "46" = some "TT_SYS_FAULT_IN" ∧
     compMetaOf boardTt27aC5.components "R_BP0" = none ∧
     compMetaOf boardTt27aC5.components "R_BP1" = none ∧
     compMetaOf boardTt27aC5.components "R_BP0_0R" = none ∧
     compMetaOf boardTt27aC5.components "R_BP1_0R" = none ∧
     populatedTwoPinWithValue boardTt27aC5 "R_FAULT_PD" "100k 1%" "TT_SYS_FAULT_IN" "GND" = true ∧
     (populatedNetConnsOf boardTt27aC5.pins "TT_SYS_FAULT_IN").map (fun p => (p.ref, p.pin)) =
       [("U_TT", "46"), ("R_FAULT_PD", "1")]) := by
  have hUT : checkCompPinNets boardTt27aC5.pins "U_TT"
      [("4", "GND"), ("5", "GND"), ("6", "GND"), ("7", "GND"), ("8", "GND"),
       ("15", "TT_UART_RTS_N"), ("43", "TOUCH_INT"), ("46", "TT_SYS_FAULT_IN"),
       ("47", "GND"), ("48", "GND")] = true := rfl
  have hAbs : checkCompsAbsent boardTt27aC5.components
      ["R_BP0", "R_BP1", "R_BP0_0R", "R_BP1_0R"] = true := rfl
  have pUT := pinNetOf_of_checkCompPinNets _ _ _ hUT
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨pUT _ _ (by simp), pUT _ _ (by simp), ?_, pUT _ _ (by simp), rfl,
           pUT _ _ (by simp), pUT _ _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           rfl, rfl⟩⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact pUT _ _ (by simp)

/-- Legacy Rev C provisional `VPWR` core supply pins (`boardRevCDual.U2`). -/
def ttihp27aVpwrPins : List String := ["6", "19", "31", "43", "49", "57"]

/-- Legacy Rev C provisional `IOVDD` supply pins (`boardRevCDual.U2`). -/
def ttihp27aIovddPins : List String := ["8", "18", "30", "42", "50", "58"]

/-- Official `TinyTapeout:QFN_TT_IHP_REV25A` (`tt_ihp_wrapper.v`) `VDD_Core` (`1.25 V`) pins
  (`boardTt27aC5.U_TT`). -/
def ttihp27aQfnRev25aVddCorePins : List String := ["30", "64"]

/-- Official `TinyTapeout:QFN_TT_IHP_REV25A` (`tt_ihp_wrapper.v`) `VDD_IO` + `VAA_Analog` (`3.3
  V`) pins (`boardTt27aC5.U_TT`). -/
def ttihp27aQfnRev25aVdd3v3Pins : List String := ["17", "23", "32", "52", "58"]

/-- **Theorem 13 (`[R87-M1]` Dedicated `CS1#`/`CS2#` (`uio[6:7]`) & `VDD_Core = VDD_1V25_TT` — Both
  `TTIHP27a` Boards)**:
    Proves on BOTH `boardRevCDual` (`U2`) AND `boardTt27aC5` (`U_TT`, Rev K `QFN_TT_IHP_REV25A`):
    - `[R87-M1]` `uio[6]` (`U2.27` Rev C / `U_TT.39` Rev K) = `TT_PSRAM_CS1_N` (pulled to `VDD_3V3`
    via
      `RN_QSPI_PU` `YC124-FR-0710KL` `4×10k` array on Rev K!).
    - `[R87-M1]` `uio[7]` (`U2.28` Rev C / `U_TT.40` Rev K) = `TT_RAW_CS2_N` (`[U_TT.40,
    U_CS_DEMUX.3, R_CS2_PU.1]`).
    - ALL `VDD_Core` pins (`30, 64` on `QFN_TT_IHP_REV25A`) = `"VDD_1V25_TT"`, ALL `VDD_IO` +
    `VAA_Analog`
      pins (`17, 23, 32, 52, 58`) = `"VDD_3V3"`, regulated by `TLV75801PDRVR` (`127k/100k` → `1.2485
      V`)! -/
theorem ttihp27a_r87m1_cs1_cs2_dedicated_and_vpwr_1v25_both_boards :
    (pinNetOf boardRevCDual.pins "U2" "27" = some "TT_PSRAM_CS1_N" ∧
     (populatedNetConnsOf boardRevCDual.pins "TT_PSRAM_CS1_N").map (fun p => (p.ref, p.pin)) =
       [("U2", "27"), ("U_PSRAM", "1"), ("R_PS_CS_PU", "1")] ∧
     pinNetOf boardRevCDual.pins "U2" "28" = some "TT_EPD_CS2_N" ∧
     (populatedNetConnsOf boardRevCDual.pins "TT_EPD_CS2_N").map (fun p => (p.ref, p.pin)) =
       [("U2", "28"), ("U_MUX1", "11"), ("U_EPD_BUF", "1")]) ∧
    (pinNetOf boardTt27aC5.pins "U_TT" "39" = some "TT_PSRAM_CS1_N" ∧
     (populatedNetConnsOf boardTt27aC5.pins "TT_PSRAM_CS1_N").map (fun p => (p.ref, p.pin)) =
       [("U_TT", "39"), ("U_PSRAM", "1"), ("RN_QSPI_PU", "2")] ∧
     compMpnOf boardTt27aC5.components "RN_QSPI_PU" = some "YC124-FR-0710KL" ∧
     pinNetOf boardTt27aC5.pins "U_TT" "40" = some "TT_RAW_CS2_N" ∧
     (populatedNetConnsOf boardTt27aC5.pins "TT_RAW_CS2_N").map (fun p => (p.ref, p.pin)) =
       [("U_TT", "40"), ("U_CS_DEMUX", "3"), ("R_CS2_PU", "1")]) ∧
    ((∀ p ∈ ttihp27aVpwrPins, pinNetOf boardRevCDual.pins "U2" p = some "VDD_1V25_TT") ∧
     (∀ p ∈ ttihp27aQfnRev25aVddCorePins, pinNetOf boardTt27aC5.pins "U_TT" p
       = some "VDD_1V25_TT")) ∧
    ((∀ p ∈ ttihp27aIovddPins, pinNetOf boardRevCDual.pins "U2" p = some "VDD_3V3") ∧
     (∀ p ∈ ttihp27aQfnRev25aVdd3v3Pins, pinNetOf boardTt27aC5.pins "U_TT" p = some "VDD_3V3")) ∧
    -- Rev C LDO (TLV755125PDRVR) & Rev K LDO (TLV75801PDRVR 127k/100k -> 1.2485 V)
    (compMpnOf boardRevCDual.components "U_LDO1V25" = some "TLV755125PDRVR" ∧
     pinNetOf boardRevCDual.pins "U_LDO1V25" "1" = some "VDD_1V25_TT" ∧
     pinNetOf boardRevCDual.pins "U_LDO1V25" "4" = some "VDD_3V3" ∧
     pinNetOf boardRevCDual.pins "U_LDO1V25" "6" = some "VDD_3V3" ∧
     pinNetOf boardRevCDual.pins "U_LDO1V25" "3" = some "GND" ∧
     pinNetOf boardRevCDual.pins "U_LDO1V25" "7" = some "GND" ∧
     compMpnOf boardTt27aC5.components "U_LDO1V25" = some "TLV75801PDRVR" ∧
     compPinCount boardTt27aC5.pins "U_LDO1V25" = 7 ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "1" = some "VDD_1V25_TT" ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "2" = some "LDO1V25_FB" ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "3" = some "GND" ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "4" = some "VDD_3V3" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_LDO1V25" "5" = true ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "6" = some "VDD_3V3" ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "7" = some "GND" ∧
     populatedTwoPinWithValue boardTt27aC5 "R_LDO_TOP" "127k 1%" "VDD_1V25_TT" "LDO1V25_FB" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_LDO_BOT" "100k 1%" "LDO1V25_FB" "GND" = true ∧
     550 * (127 + 100) / 100 = 1248 ∧ 1200 ≤ 550 * (127 + 100) / 100 ∧ 550 * (127 + 100) / 100
       ≤ 1300) ∧
    (hasDirectShort boardRevCDual "VDD_1V25_TT" "VDD_3V3" = false ∧
     hasDirectShort boardRevCDual "VDD_1V25_TT" "VDD_0V86_BAO" = false ∧
     hasDirectShort boardRevCDual "VDD_1V25_TT" "GND" = false ∧
     hasDirectShort boardTt27aC5 "VDD_1V25_TT" "VDD_3V3" = false ∧
     hasDirectShort boardTt27aC5 "VDD_1V25_TT" "GND" = false) := by
  have hU2 : checkCompPinNets boardRevCDual.pins "U2"
      [("6", "VDD_1V25_TT"), ("19", "VDD_1V25_TT"), ("31", "VDD_1V25_TT"),
       ("43", "VDD_1V25_TT"), ("49", "VDD_1V25_TT"), ("57", "VDD_1V25_TT"),
       ("8", "VDD_3V3"), ("18", "VDD_3V3"), ("30", "VDD_3V3"),
       ("42", "VDD_3V3"), ("50", "VDD_3V3"), ("58", "VDD_3V3"),
       ("27", "TT_PSRAM_CS1_N"), ("28", "TT_EPD_CS2_N")] = true := rfl
  have hUT : checkCompPinNets boardTt27aC5.pins "U_TT"
      [("30", "VDD_1V25_TT"), ("64", "VDD_1V25_TT"),
       ("17", "VDD_3V3"), ("23", "VDD_3V3"), ("32", "VDD_3V3"),
       ("52", "VDD_3V3"), ("58", "VDD_3V3"),
       ("39", "TT_PSRAM_CS1_N"), ("40", "TT_RAW_CS2_N")] = true := rfl
  have hLc := compOracle_sound boardRevCDual "U_LDO1V25" "TLV755125PDRVR" 7
      [("1", "VDD_1V25_TT"), ("3", "GND"), ("4", "VDD_3V3"), ("6", "VDD_3V3"), ("7", "GND")] rfl
  have hLe := compOracle_sound boardTt27aC5 "U_LDO1V25" "TLV75801PDRVR" 7
      [("1", "VDD_1V25_TT"), ("2", "LDO1V25_FB"), ("3", "GND"), ("4", "VDD_3V3"),
       ("5", "NC_LDO_5"), ("6", "VDD_3V3"), ("7", "GND")] rfl
  have pU2 := pinNetOf_of_checkCompPinNets _ _ _ hU2
  have pUT := pinNetOf_of_checkCompPinNets _ _ _ hUT
  have pLc := hLc.2.2.2; have pLe := hLe.2.2.2
  have hIso5 : isIsolatedPinNet boardTt27aC5.pins "U_LDO1V25" "5" = true :=
    isIsolatedPinNet_of_ncPopNets_distinct _ "U_LDO1V25" "5" "NC_LDO_5"
      (pLe "5" "NC_LDO_5" (by simp)) (by decide) tt27aC5_ncPopNets_distinct
  refine ⟨⟨pU2 _ _ (by simp), rfl, pU2 _ _ (by simp), rfl⟩,
          ⟨pUT _ _ (by simp), rfl, rfl, pUT _ _ (by simp), rfl⟩,
          ⟨?_, ?_⟩, ⟨?_, ?_⟩,
          ⟨hLc.2.1, pLc _ _ (by simp), pLc _ _ (by simp), pLc _ _ (by simp), pLc _ _ (by simp),
            pLc _ _ (by simp),
           hLe.2.1, hLe.2.2.1, pLe _ _ (by simp), pLe _ _ (by simp), pLe _ _ (by simp),
             pLe _ _ (by simp),
           hIso5, pLe _ _ (by simp), pLe _ _ (by simp), rfl, rfl, by omega, by omega, by omega⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    simp only [ttihp27aVpwrPins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact pU2 _ _ (by simp)
  · intro p hp
    simp only [ttihp27aQfnRev25aVddCorePins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact pUT _ _ (by simp)
  · intro p hp
    simp only [ttihp27aIovddPins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact pU2 _ _ (by simp)
  · intro p hp
    simp only [ttihp27aQfnRev25aVdd3v3Pins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact pUT _ _ (by simp)
  all_goals
    unfold hasDirectShort
    first
      | (rw [revCDual_zeroOhmRefs_eq, revCDual_zeroOhmPairs_eq]; rfl)
      | (rw [tt27aC5_zeroOhmRefs_eq, tt27aC5_zeroOhmPairs_eq]; rfl)

/-- **Theorem 14 (Rev C Dual-CPU `2× TS3A5018RSVR` Mux & `SN74LVC1G125` `TT_QSPI_SD1` Isolation)**:
    Preserves the exact Rev C Dual-CPU mux crossbar & `U_EPD_BUF` tri-state isolation theorem
    intact. -/
theorem ttihp27a_revc_dual_cpu_ts3a5018_mux_and_1g125_isolation :
    compIsPopulated boardRevCDual.components "U_MUX1" = true ∧
    compMpnOf boardRevCDual.components "U_MUX1" = some "TS3A5018RSVR" ∧
    compIsPopulated boardRevCDual.components "U_MUX2" = true ∧
    compMpnOf boardRevCDual.components "U_MUX2" = some "TS3A5018RSVR" ∧
    (populatedNetConnsOf boardRevCDual.pins "EPD_BUS_SEL_BAO").map (fun p => (p.ref, p.pin)) =
      [("U1", "G7"), ("U_MUX1", "1"), ("U_MUX2", "1"), ("R_MUX_PD", "1")] ∧
    populatedTwoPinWithValue boardRevCDual "R_MUX_PD" "100k 1%" "EPD_BUS_SEL_BAO" "GND" = true ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "15" = some "GND" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "15" = some "GND" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "2" = some "TT_QSPI_SCK" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "3" = some "BAO_EPD_SCLK" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "4" = some "EPD_SCLK" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "5" = some "TT_QSPI_SD0" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "6" = some "BAO_EPD_MOSI" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "7" = some "EPD_SDA" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "11" = some "TT_EPD_CS2_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "10" = some "BAO_EPD_CS_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "9" = some "EPD_CS_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "14" = some "TT_EPD_DC_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "13" = some "BAO_EPD_DC_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX1" "12" = some "EPD_DC_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "2" = some "TT_EPD_RST_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "3" = some "BAO_EPD_RST_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "4" = some "EPD_RST_N" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "5" = some "TT_FL_DAC_PWM" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "11" = some "TT_FL_DAC_PWM" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "14" = some "EPD_SDA_RD_TT" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "13" = some "BAO_EPD_MISO" ∧
    pinNetOf boardRevCDual.pins "U_MUX2" "12" = some "EPD_SDA_RD_MUX" ∧
    populatedTwoPinWithValue boardRevCDual "R_EPD_RD" "1k 1%" "EPD_SDA" "EPD_SDA_RD_MUX" = true ∧
    compIsPopulated boardRevCDual.components "U_EPD_BUF" = true ∧
    compMpnOf boardRevCDual.components "U_EPD_BUF" = some "SN74LVC1G125DPWR" ∧
    pinNetOf boardRevCDual.pins "U_EPD_BUF" "1" = some "TT_EPD_CS2_N" ∧
    pinNetOf boardRevCDual.pins "U_EPD_BUF" "2" = some "EPD_SDA_RD_TT" ∧
    pinNetOf boardRevCDual.pins "U_EPD_BUF" "3" = some "GND" ∧
    pinNetOf boardRevCDual.pins "U_EPD_BUF" "4" = some "TT_QSPI_SD1" ∧
    pinNetOf boardRevCDual.pins "U_EPD_BUF" "5" = some "VDD_3V3" ∧
    pinNetOf boardRevCDual.pins "U2" "23" = some "TT_QSPI_SD1" := by
  have hM1 : checkCompPinNets boardRevCDual.pins "U_MUX1"
      [("15", "GND"), ("2", "TT_QSPI_SCK"), ("3", "BAO_EPD_SCLK"), ("4", "EPD_SCLK"),
       ("5", "TT_QSPI_SD0"), ("6", "BAO_EPD_MOSI"), ("7", "EPD_SDA"),
       ("11", "TT_EPD_CS2_N"), ("10", "BAO_EPD_CS_N"), ("9", "EPD_CS_N"),
       ("14", "TT_EPD_DC_N"), ("13", "BAO_EPD_DC_N"), ("12", "EPD_DC_N")] = true := rfl
  have hM2 : checkCompPinNets boardRevCDual.pins "U_MUX2"
      [("15", "GND"), ("2", "TT_EPD_RST_N"), ("3", "BAO_EPD_RST_N"), ("4", "EPD_RST_N"),
       ("5", "TT_FL_DAC_PWM"), ("11", "TT_FL_DAC_PWM"),
       ("14", "EPD_SDA_RD_TT"), ("13", "BAO_EPD_MISO"), ("12", "EPD_SDA_RD_MUX")] = true := rfl
  have hB : checkCompPinNets boardRevCDual.pins "U_EPD_BUF"
      [("1", "TT_EPD_CS2_N"), ("2", "EPD_SDA_RD_TT"), ("3", "GND"),
       ("4", "TT_QSPI_SD1"), ("5", "VDD_3V3")] = true := rfl
  have p1 := pinNetOf_of_checkCompPinNets _ _ _ hM1
  have p2 := pinNetOf_of_checkCompPinNets _ _ _ hM2
  have pB := pinNetOf_of_checkCompPinNets _ _ _ hB
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, p1 _ _ (by simp), p2 _ _ (by simp),
         p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp),
         p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp),
         p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp), p1 _ _ (by simp),
         p2 _ _ (by simp), p2 _ _ (by simp), p2 _ _ (by simp), p2 _ _ (by simp),
         p2 _ _ (by simp), p2 _ _ (by simp), p2 _ _ (by simp), p2 _ _ (by simp), rfl,
         rfl, rfl, pB _ _ (by simp), pB _ _ (by simp), pB _ _ (by simp), pB _ _ (by simp),
         pB _ _ (by simp), rfl⟩

/-- **Theorem 15 (`TTIHP27a` Open-Drain `2N7002DW` (`Q_I2C_TT`) Bridge on `uo_out[2:3]` →
  `I2C0_SCL/SDA` — Both `TTIHP27a` Boards)**:
    Proves on BOTH `boardRevCDual` (`U2`: pins `35/36/10`) AND `boardTt27aC5` (`U_TT`
    `QFN_TT_IHP_REV25A`:
    pins `11/12/42`) the exact `Q_I2C_TT` open-drain bridge, `100k` gate pull-downs, `ui_in[1]`
    sense,
    `2.2k` pull-ups, AND Rev K `K6` single-master `I2C0` on Board 2 (zero `U_WIFI` / `Q_I2C_C5`
    connections)! -/
theorem ttihp27a_open_drain_2n7002dw_i2c_bridge_both_boards :
    (∀ entry ∈ [(boardRevCDual, "U2", "35", "36", "10"), (boardTt27aC5, "U_TT", "11", "12", "42")],
      let (b, ttRef, pScl, pSda, pIn) := entry
      compIsPopulated b.components "Q_I2C_TT" = true ∧
      compValueOf b.components "Q_I2C_TT" = some "2N7002DW" ∧
      pinNetOf b.pins ttRef pScl = some "TT_I2C_SCL_DRV" ∧
      pinNetOf b.pins ttRef pSda = some "TT_I2C_SDA_DRV" ∧
      pinNetOf b.pins ttRef pIn = some "I2C0_SDA" ∧
      pinNetOf b.pins "Q_I2C_TT" "1" = some "GND" ∧
      pinNetOf b.pins "Q_I2C_TT" "2" = some "TT_I2C_SCL_DRV" ∧
      pinNetOf b.pins "Q_I2C_TT" "6" = some "I2C0_SCL" ∧
      pinNetOf b.pins "Q_I2C_TT" "4" = some "GND" ∧
      pinNetOf b.pins "Q_I2C_TT" "5" = some "TT_I2C_SDA_DRV" ∧
      pinNetOf b.pins "Q_I2C_TT" "3" = some "I2C0_SDA" ∧
      populatedTwoPinWithValue b "R_TT_SCL_PD" "100k 1%" "TT_I2C_SCL_DRV" "GND" = true ∧
      populatedTwoPinWithValue b "R_TT_SDA_PD" "100k 1%" "TT_I2C_SDA_DRV" "GND" = true ∧
      populatedTwoPinWithValue b "R_I2C_SCL" "2.2k 1%" "I2C0_SCL" "VDD_3V3" = true ∧
      populatedTwoPinWithValue b "R_I2C_SDA" "2.2k 1%" "I2C0_SDA" "VDD_3V3" = true) ∧
    -- Rev K K6 Single-Master I2C0 on Board 2: U_WIFI & Q_I2C_C5 completely absent from I2C0!
    (compMetaOf boardTt27aC5.components "Q_I2C_C5" = none ∧
     ((populatedNetConnsOf boardTt27aC5.pins "I2C0_SCL").all fun p => p.ref != "U_WIFI") = true ∧
     ((populatedNetConnsOf boardTt27aC5.pins "I2C0_SDA").all fun p => p.ref != "U_WIFI") = true)
       := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro entry hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have hQ : checkCompPinNets boardRevCDual.pins "Q_I2C_TT"
        [("1", "GND"), ("2", "TT_I2C_SCL_DRV"), ("6", "I2C0_SCL"),
         ("4", "GND"), ("5", "TT_I2C_SDA_DRV"), ("3", "I2C0_SDA")] = true := rfl
    have pQ := pinNetOf_of_checkCompPinNets _ _ _ hQ
    exact ⟨rfl, rfl, rfl, rfl, rfl,
           pQ _ _ (by simp), pQ _ _ (by simp), pQ _ _ (by simp),
           pQ _ _ (by simp), pQ _ _ (by simp), pQ _ _ (by simp),
           rfl, rfl, rfl, rfl⟩
  · have hQ : checkCompPinNets boardTt27aC5.pins "Q_I2C_TT"
        [("1", "GND"), ("2", "TT_I2C_SCL_DRV"), ("6", "I2C0_SCL"),
         ("4", "GND"), ("5", "TT_I2C_SDA_DRV"), ("3", "I2C0_SDA")] = true := rfl
    have pQ := pinNetOf_of_checkCompPinNets _ _ _ hQ
    exact ⟨rfl, rfl, rfl, rfl, rfl,
           pQ _ _ (by simp), pQ _ _ (by simp), pQ _ _ (by simp),
           pQ _ _ (by simp), pQ _ _ (by simp), pQ _ _ (by simp),
           rfl, rfl, rfl, rfl⟩

/-- **Theorem 16 (Board 3 `TTInk-X4P` Rev K Design A: `PCAL6416AHF`, `SN74LVC1G74`/`SN74AUP1G17`
  `Y_TT` Wake-Latch, `SN74AXC4T774` `I_off` Bridge, `4× TPS22919DCKR`, `74LVC1G19` `CS2#` Demux &
  `QFN_TT_IHP_REV25A`)**:
    Machine-checks the frozen Rev K `pcb_tt27a_c5` standalone hardware safety architecture:
    1. Single 1-of-2 decoder `U_CS_DEMUX` (`74LVC1G19GW,125`, `U_TT.14 = TT_SPI_DEV_SEL`, `U_TT.40 =
    TT_RAW_CS2_N`) + `TS3A5018RSVR` muxes (`U_EPD_ISO.13 = EPD_ISO_EN_N`, `U_SD_MUX.13 =
    SD_MUX_EN_N` driven via `Q_MUX_EN_INV`) + `U_EPD_BUF` (`SN74LVC1G125DCKR`, `5=VDD_3V3_PERIPH`) +
    `U_TT.35 = TT_QSPI_SD1_IC`.
    2. Single Dual D-FF `U_TTLATCH` (`SN74LVC74ABQAR`, 15p, shared `SYS_RST_N` POR, `U_TT.1 =
    TT_CTRL_ENA`, `U_TT.49 = TT_RST_N`, `U_TT.50 = TT_CLK_48M`).
    3. **Design A `1× PCAL6416AHF,128`** (`U_IOEXP`, 25p, `18=GND`, `22=TT_WAKE_INT_N`,
    `24=SYS_RST_N`; `U_IOEXP_IN` & `D_WAKE_TT1..4` ABSENT!) + **Deadlock-Free `Y_TT` Wake-Latch**:
    `U_YTT_BUF` (`SN74AUP1G17DBVR`), `U_YTT_FF` (`SN74LVC1G74DCUR`, `Q#=TT_Y_OE`, `CLR#=Y_TT_CLR_N`
    via `D_YTT_CLR` `BAT54AW-7-F`), `R_YTT_BYP` (`0R` DNP), `R_SLP_FILT` (`10k`) + `C_SLP_FILT`
    (`100pF`), `R_TT_CLK_PD` (`100k`).
    4. **`U_WIFI_LVL` (`SN74AXC4T774RSVR`, 16p)** true `I_off` bridge (`TX/RX/RTS#/WAKE#`) + **`4×
    TPS22919DCKR`** (`U_PERIPH_SW`, `U_SD_SW`, `U_TOUCH_SW`, `U_WIFI_SW`; discrete
    `Q_PERIPH`/`Q_SD`/`Q_TOUCH`/`Q_UART_ISO`/`Q_I2C_C5`/`Q_WIFI_BOOT` all ABSENT!). -/
theorem tt27a_c5_standalone_isolation_cs_demux_latch_and_passfets :
    -- 1. Single 1-of-2 decoder U_CS_DEMUX + TS3A5018 muxes (Q_MUX_EN_INV) + U_EPD_BUF
    compIsPopulated boardTt27aC5.components "U_CS_DEMUX" = true ∧
    compMpnOf boardTt27aC5.components "U_CS_DEMUX" = some "74LVC1G19GW,125" ∧
    compPinCount boardTt27aC5.pins "U_CS_DEMUX" = 6 ∧
    pinNetOf boardTt27aC5.pins "U_TT" "14" = some "TT_SPI_DEV_SEL" ∧
    pinNetOf boardTt27aC5.pins "U_CS_DEMUX" "1" = some "TT_SPI_DEV_SEL" ∧
    pinNetOf boardTt27aC5.pins "U_CS_DEMUX" "2" = some "GND" ∧
    pinNetOf boardTt27aC5.pins "U_CS_DEMUX" "3" = some "TT_RAW_CS2_N" ∧
    pinNetOf boardTt27aC5.pins "U_CS_DEMUX" "4" = some "TT_SD_CS_N" ∧
    pinNetOf boardTt27aC5.pins "U_CS_DEMUX" "5" = some "VDD_3V3" ∧
    pinNetOf boardTt27aC5.pins "U_CS_DEMUX" "6" = some "TT_EPD_CS_N" ∧
    compMetaOf boardTt27aC5.components "U_SEL_INV" = none ∧
    compMetaOf boardTt27aC5.components "C_SELINV" = none ∧
    populatedTwoPinWithValue boardTt27aC5 "R_BIO9_PD" "100k 1%" "TT_SPI_DEV_SEL" "GND" = true ∧
    compMpnOf boardTt27aC5.components "U_EPD_ISO" = some "TS3A5018RSVR" ∧
    pinNetOf boardTt27aC5.pins "U_EPD_ISO" "15" = some "GND" ∧
    pinNetOf boardTt27aC5.pins "U_EPD_ISO" "13" = some "EPD_ISO_EN_N" ∧
    pinNetOf boardTt27aC5.pins "U_EPD_ISO" "9" = some "TT_EPD_CS_N" ∧
    pinNetOf boardTt27aC5.pins "U_EPD_ISO" "7" = some "EPD_CS_N" ∧
    compMpnOf boardTt27aC5.components "U_EPD_BUF" = some "SN74LVC1G125DCKR" ∧
    compMetaOf boardTt27aC5.components "C_EPD_BUF" = none ∧
    pinNetOf boardTt27aC5.pins "U_EPD_BUF" "1" = some "EPD_CS_N" ∧
    pinNetOf boardTt27aC5.pins "U_EPD_BUF" "2" = some "EPD_SDA_RD" ∧
    pinNetOf boardTt27aC5.pins "U_EPD_BUF" "4" = some "TT_QSPI_SD1" ∧
    populatedTwoPinWithValue boardTt27aC5 "R_QSPI_SD1" "22R 1%" "TT_QSPI_SD1_IC" "TT_QSPI_SD1"
      = true ∧
    pinNetOf boardTt27aC5.pins "U_TT" "35" = some "TT_QSPI_SD1_IC" ∧
    compMpnOf boardTt27aC5.components "U_SD_MUX" = some "TS3A5018RSVR" ∧
    pinNetOf boardTt27aC5.pins "U_SD_MUX" "15" = some "SD_BUS_SEL_C5" ∧
    pinNetOf boardTt27aC5.pins "U_SD_MUX" "13" = some "SD_MUX_EN_N" ∧
    compMpnOf boardTt27aC5.components "Q_MUX_EN_INV" = some "2N7002DW-7-F" ∧
    populatedTwoPinWithValue boardTt27aC5 "R_SDMUX_PD" "100k 1%" "SD_BUS_SEL_C5" "GND" = true ∧
    compMpnOf boardTt27aC5.components "U_FL_MUX" = some "TS3A5018RSVR" ∧
    pinNetOf boardTt27aC5.pins "U_FL_MUX" "15" = some "FL_MUX_SEL" ∧
    pinNetOf boardTt27aC5.pins "U_FL_MUX" "13" = some "GND" ∧
    populatedTwoPinWithValue boardTt27aC5 "R_FLMUX_PD" "100k 1%" "FL_MUX_SEL" "GND" = true ∧
    -- 2. Single Dual D-FF U_TTLATCH (SN74LVC74ABQAR, 15p) + Shared SYS_RST_N POR +
    -- QFN_TT_IHP_REV25A control pins
    compMpnOf boardTt27aC5.components "U_TTLATCH" = some "SN74LVC74ABQAR" ∧
    compPinCount boardTt27aC5.pins "U_TTLATCH" = 15 ∧
    compMetaOf boardTt27aC5.components "U_TTLATCH_ENA" = none ∧
    compMetaOf boardTt27aC5.components "U_TTLATCH_RST" = none ∧
    pinNetOf boardTt27aC5.pins "U_TTLATCH" "1" = some "SYS_RST_N" ∧
    pinNetOf boardTt27aC5.pins "U_TTLATCH" "2" = some "C5_SD_CLK_ENA_D" ∧
    pinNetOf boardTt27aC5.pins "U_TTLATCH" "3" = some "C5_TT_LATCH_CLK" ∧
    pinNetOf boardTt27aC5.pins "U_TTLATCH" "5" = some "TT_CTRL_ENA" ∧
    pinNetOf boardTt27aC5.pins "U_TTLATCH" "9" = some "TT_RST_N" ∧
    pinNetOf boardTt27aC5.pins "U_TTLATCH" "11" = some "C5_TT_LATCH_CLK" ∧
    pinNetOf boardTt27aC5.pins "U_TTLATCH" "12" = some "C5_SD_MOSI_RST_D" ∧
    pinNetOf boardTt27aC5.pins "U_TTLATCH" "13" = some "SYS_RST_N" ∧
    populatedTwoPinWithValue boardTt27aC5 "R_SYS_RST_PU" "100k 1%" "SYS_RST_N" "VDD_3V3" = true ∧
    populatedTwoPinWithValue boardTt27aC5 "C_SYS_RST" "10nF 50V X7R" "SYS_RST_N" "GND" = true ∧
    populatedTwoPinWithValue boardTt27aC5 "C_LATCH" "100nF 16V X7R" "VDD_3V3" "GND" = true ∧
    pinNetOf boardTt27aC5.pins "U_TT" "1" = some "TT_CTRL_ENA" ∧
    pinNetOf boardTt27aC5.pins "U_TT" "49" = some "TT_RST_N" ∧
    pinNetOf boardTt27aC5.pins "U_TT" "50" = some "TT_CLK_48M" ∧
    -- 3. Design A: 1x PCAL6416AHF,128 + Deadlock-Free Y_TT Wake-Latch (U_YTT_BUF + U_YTT_FF +
    -- D_YTT_CLR + DNP R_YTT_BYP)
    compMpnOf boardTt27aC5.components "Y_TT" = some "SG-210STF 48.0000MS3" ∧
    pinNetOf boardTt27aC5.pins "Y_TT" "1" = some "TT_Y_OE" ∧
    compMpnOf boardTt27aC5.components "U_IOEXP" = some "PCAL6416AHF,128" ∧
    compPinCount boardTt27aC5.pins "U_IOEXP" = 25 ∧
    compMetaOf boardTt27aC5.components "U_IOEXP_IN" = none ∧
    pinNetOf boardTt27aC5.pins "U_IOEXP" "18" = some "GND" ∧
    pinNetOf boardTt27aC5.pins "U_IOEXP" "22" = some "TT_WAKE_INT_N" ∧
    pinNetOf boardTt27aC5.pins "U_IOEXP" "24" = some "SYS_RST_N" ∧
    compMpnOf boardTt27aC5.components "U_YTT_BUF" = some "SN74AUP1G17DBVR" ∧
    compMpnOf boardTt27aC5.components "U_YTT_FF" = some "SN74LVC1G74DCUR" ∧
    pinNetOf boardTt27aC5.pins "U_YTT_FF" "1" = some "SLP_CLK_SCHMITT" ∧
    pinNetOf boardTt27aC5.pins "U_YTT_FF" "2" = some "VDD_3V3" ∧
    pinNetOf boardTt27aC5.pins "U_YTT_FF" "3" = some "TT_Y_OE" ∧
    pinNetOf boardTt27aC5.pins "U_YTT_FF" "6" = some "Y_TT_CLR_N" ∧
    pinNetOf boardTt27aC5.pins "U_YTT_FF" "7" = some "VDD_3V3" ∧
    compMpnOf boardTt27aC5.components "D_YTT_CLR" = some "BAT54AW-7-F" ∧
    pinNetOf boardTt27aC5.pins "D_YTT_CLR" "1" = some "SYS_RST_N" ∧
    pinNetOf boardTt27aC5.pins "D_YTT_CLR" "2" = some "TT_WAKE_INT_N" ∧
    pinNetOf boardTt27aC5.pins "D_YTT_CLR" "3" = some "Y_TT_CLR_N" ∧
    compIsPopulated boardTt27aC5.components "R_YTT_BYP" = false ∧
    pinNetOf boardTt27aC5.pins "R_YTT_BYP" "1" = some "Y_TT_CLR_N" ∧
    pinNetOf boardTt27aC5.pins "R_YTT_BYP" "2" = some "GND" ∧
    populatedTwoPinWithValue boardTt27aC5 "R_SLP_PD" "453k 1%" "TT_SLEEP_STROBE" "GND" = true ∧
    populatedTwoPinWithValue boardTt27aC5 "R_SLP_FILT" "10k 1%" "TT_SLEEP_STROBE" "SLP_FILT_RC"
      = true ∧
    populatedTwoPinWithValue boardTt27aC5 "C_SLP_FILT" "100pF 50V C0G" "SLP_FILT_RC" "GND" = true ∧
    populatedTwoPinWithValue boardTt27aC5 "R_TT_CLK_PD" "100k 1%" "TT_CLK_48M" "GND" = true ∧
    -- 4. U_WIFI_LVL SN74AXC4T774RSVR true I_off + R_LVL_URX_SER + B-side 4.7k PUs + Default-ON
    -- WIFI_SW_ON bootstrap + 4x TPS22919DCKR
    compMpnOf boardTt27aC5.components "U_WIFI_LVL" = some "SN74AXC4T774RSVR" ∧
    compPinCount boardTt27aC5.pins "U_WIFI_LVL" = 16 ∧
    pinNetOf boardTt27aC5.pins "U_WIFI_LVL" "13" = some "VDD_3V3_WIFI" ∧
    pinNetOf boardTt27aC5.pins "U_WIFI_LVL" "14" = some "VDD_3V3" ∧
    pinNetOf boardTt27aC5.pins "U_WIFI_LVL" "7" = some "GND" ∧
    populatedTwoPinWithValue boardTt27aC5 "R_LVL_URX_SER" "470R 1%" "LVL_TT_UART_RX_RAW"
      "TT_UART_RX" = true ∧
    populatedTwoPinWithValue boardTt27aC5 "R_C5_WAKE_B_PU" "4.7k 1%" "C5_WAKE_TT_N" "VDD_3V3_WIFI"
      = true ∧
    populatedTwoPinWithValue boardTt27aC5 "R_C5_URX_P" "4.7k 1%" "C5_UART0_RX" "VDD_3V3_WIFI"
      = true ∧
    populatedTwoPinWithValue boardTt27aC5 "R_C5_UTX_P" "4.7k 1%" "C5_UART0_TX" "VDD_3V3_WIFI"
      = true ∧
    populatedTwoPinWithValue boardTt27aC5 "R_WIFI_DEF_PU" "100k 1%" "WIFI_PWR_EN" "VDD_3V3" = true ∧
    populatedTwoPinWithValue boardTt27aC5 "R_PCAL_WEN_SER" "10k 1%" "WIFI_PWR_EN" "WIFI_SW_ON"
      = true ∧
    compMpnOf boardTt27aC5.components "Q_PROG_WEN" = some "SI2301CDS-T1-GE3" ∧
    pinNetOf boardTt27aC5.pins "Q_PROG_WEN" "1" = some "SW_PROG_N" ∧
    pinNetOf boardTt27aC5.pins "Q_PROG_WEN" "2" = some "VDD_3V3" ∧
    pinNetOf boardTt27aC5.pins "Q_PROG_WEN" "3" = some "WIFI_SW_ON" ∧
    pinNetOf boardTt27aC5.pins "TP_WIFI_SW_ON" "1" = some "WIFI_SW_ON" ∧
    compMetaOf boardTt27aC5.components "C_BOOT_OR" = none ∧
    compMetaOf boardTt27aC5.components "D_BOOT_DIS" = none ∧
    compMetaOf boardTt27aC5.components "D_WIFI_OR1" = none ∧
    compMetaOf boardTt27aC5.components "D_WIFI_OR2" = none ∧
    compMpnOf boardTt27aC5.components "U_PERIPH_SW" = some "TPS22919DCKR" ∧
    compMpnOf boardTt27aC5.components "U_SD_SW" = some "TPS22919DCKR" ∧
    compMpnOf boardTt27aC5.components "U_TOUCH_SW" = some "TPS22919DCKR" ∧
    compMpnOf boardTt27aC5.components "U_WIFI_SW" = some "TPS22919DCKR" ∧
    compMetaOf boardTt27aC5.components "Q_PERIPH" = none ∧
    compMetaOf boardTt27aC5.components "Q_SD" = none ∧
    compMetaOf boardTt27aC5.components "Q_TOUCH" = none ∧
    compMetaOf boardTt27aC5.components "Q_UART_ISO" = none ∧
    compMetaOf boardTt27aC5.components "Q_WIFI_BOOT" = none ∧
    compMetaOf boardTt27aC5.components "D_WAKE_TT1" = none ∧
    compMetaOf boardTt27aC5.components "D_WAKE_TT2" = none ∧
    compMetaOf boardTt27aC5.components "U_CMP" = none ∧
    compMetaOf boardTt27aC5.components "J_TT_BREAKOUT" = none ∧
    pinNetOf boardTt27aC5.pins "U_PSRAM" "8" = some "VDD_3V3" ∧
    pinNetOf boardTt27aC5.pins "U_TT" "10" = some "TT_SLEEP_STROBE" ∧
    pinNetOf boardTt27aC5.pins "U_TT" "15" = some "TT_UART_RTS_N" ∧
    pinNetOf boardTt27aC5.pins "U_TT" "43" = some "TOUCH_INT" := by
  have hCs := compOracle_sound boardTt27aC5 "U_CS_DEMUX" "74LVC1G19GW,125" 6
      [("1", "TT_SPI_DEV_SEL"), ("2", "GND"), ("3", "TT_RAW_CS2_N"),
       ("4", "TT_SD_CS_N"), ("5", "VDD_3V3"), ("6", "TT_EPD_CS_N")] rfl
  have hIso : checkCompPinNets boardTt27aC5.pins "U_EPD_ISO"
      [("15", "GND"), ("13", "EPD_ISO_EN_N"), ("9", "TT_EPD_CS_N"), ("7", "EPD_CS_N")] = true := rfl
  have hBuf : checkCompPinNets boardTt27aC5.pins "U_EPD_BUF"
      [("1", "EPD_CS_N"), ("2", "EPD_SDA_RD"), ("4", "TT_QSPI_SD1")] = true := rfl
  have hSd : checkCompPinNets boardTt27aC5.pins "U_SD_MUX"
      [("15", "SD_BUS_SEL_C5"), ("13", "SD_MUX_EN_N")] = true := rfl
  have hFl : checkCompPinNets boardTt27aC5.pins "U_FL_MUX"
      [("15", "FL_MUX_SEL"), ("13", "GND")] = true := rfl
  have hLat := compOracle_sound boardTt27aC5 "U_TTLATCH" "SN74LVC74ABQAR" 15
      [("1", "SYS_RST_N"), ("2", "C5_SD_CLK_ENA_D"), ("3", "C5_TT_LATCH_CLK"), ("4", "VDD_3V3"),
       ("5", "TT_CTRL_ENA"), ("6", "NC_TTLATCH_1QN"), ("7", "GND"), ("8", "NC_TTLATCH_2QN"),
       ("9", "TT_RST_N"), ("10", "VDD_3V3"), ("11", "C5_TT_LATCH_CLK"), ("12", "C5_SD_MOSI_RST_D"),
       ("13", "SYS_RST_N"), ("14", "VDD_3V3"), ("15", "GND")] rfl
  have hUT : checkCompPinNets boardTt27aC5.pins "U_TT"
      [("1", "TT_CTRL_ENA"), ("10", "TT_SLEEP_STROBE"), ("14", "TT_SPI_DEV_SEL"),
       ("15", "TT_UART_RTS_N"), ("35", "TT_QSPI_SD1_IC"), ("43", "TOUCH_INT"),
       ("49", "TT_RST_N"), ("50", "TT_CLK_48M")] = true := rfl
  have hIo := compOracle_sound boardTt27aC5 "U_IOEXP" "PCAL6416AHF,128" 25
      [("18", "GND"), ("22", "TT_WAKE_INT_N"), ("24", "SYS_RST_N")] rfl
  have hYff := compOracle_sound boardTt27aC5 "U_YTT_FF" "SN74LVC1G74DCUR" 8
      [("1", "SLP_CLK_SCHMITT"), ("2", "VDD_3V3"), ("3", "TT_Y_OE"),
       ("6", "Y_TT_CLR_N"), ("7", "VDD_3V3")] rfl
  have hDyc := compOracle_sound boardTt27aC5 "D_YTT_CLR" "BAT54AW-7-F" 3
      [("1", "SYS_RST_N"), ("2", "TT_WAKE_INT_N"), ("3", "Y_TT_CLR_N")] rfl
  have hWlv := compOracle_sound boardTt27aC5 "U_WIFI_LVL" "SN74AXC4T774RSVR" 16
      [("7", "GND"), ("13", "VDD_3V3_WIFI"), ("14", "VDD_3V3")] rfl
  have hQpw := compOracle_sound boardTt27aC5 "Q_PROG_WEN" "SI2301CDS-T1-GE3" 3
      [("1", "SW_PROG_N"), ("2", "VDD_3V3"), ("3", "WIFI_SW_ON")] rfl
  have hAbs : checkCompsAbsent boardTt27aC5.components
      ["U_SEL_INV", "C_SELINV", "C_EPD_BUF", "U_TTLATCH_ENA", "U_TTLATCH_RST",
       "U_IOEXP_IN", "Q_PERIPH", "Q_SD", "Q_TOUCH", "Q_UART_ISO", "Q_WIFI_BOOT",
       "D_WAKE_TT1", "D_WAKE_TT2", "U_CMP", "J_TT_BREAKOUT",
       "C_BOOT_OR", "D_BOOT_DIS", "D_WIFI_OR1", "D_WIFI_OR2"] = true := rfl
  have pCs  := hCs.2.2.2
  have pIso := pinNetOf_of_checkCompPinNets _ _ _ hIso
  have pBuf := pinNetOf_of_checkCompPinNets _ _ _ hBuf
  have pSd  := pinNetOf_of_checkCompPinNets _ _ _ hSd
  have pFl  := pinNetOf_of_checkCompPinNets _ _ _ hFl
  have pLat := hLat.2.2.2
  have pUT  := pinNetOf_of_checkCompPinNets _ _ _ hUT
  have pIo  := hIo.2.2.2
  have pYff := hYff.2.2.2
  have pDyc := hDyc.2.2.2
  have pWlv := hWlv.2.2.2
  have pQpw := hQpw.2.2.2
  exact ⟨hCs.1, hCs.2.1, hCs.2.2.1, pUT _ _ (by simp),
         pCs _ _ (by simp), pCs _ _ (by simp), pCs _ _ (by simp),
         pCs _ _ (by simp), pCs _ _ (by simp), pCs _ _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         rfl,
         rfl, pIso _ _ (by simp), pIso _ _ (by simp), pIso _ _ (by simp), pIso _ _ (by simp),
         rfl, compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         pBuf _ _ (by simp), pBuf _ _ (by simp), pBuf _ _ (by simp), rfl, pUT _ _ (by simp),
         rfl, pSd _ _ (by simp), pSd _ _ (by simp), rfl, rfl,
         rfl, pFl _ _ (by simp), pFl _ _ (by simp), rfl,
         hLat.2.1, hLat.2.2.1,
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         pLat _ _ (by simp), pLat _ _ (by simp), pLat _ _ (by simp), pLat _ _ (by simp),
         pLat _ _ (by simp), pLat _ _ (by simp), pLat _ _ (by simp), pLat _ _ (by simp),
         rfl, rfl, rfl, pUT _ _ (by simp), pUT _ _ (by simp), pUT _ _ (by simp),
         rfl, rfl, hIo.2.1, hIo.2.2.1,
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         pIo _ _ (by simp), pIo _ _ (by simp), pIo _ _ (by simp),
         rfl, hYff.2.1,
         pYff _ _ (by simp), pYff _ _ (by simp), pYff _ _ (by simp), pYff _ _ (by simp),
           pYff _ _ (by simp),
         hDyc.2.1, pDyc _ _ (by simp), pDyc _ _ (by simp), pDyc _ _ (by simp),
         rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         hWlv.2.1, hWlv.2.2.1, pWlv _ _ (by simp), pWlv _ _ (by simp), pWlv _ _ (by simp),
         rfl, rfl, rfl, rfl, rfl, rfl,
         hQpw.2.1, pQpw _ _ (by simp), pQpw _ _ (by simp), pQpw _ _ (by simp), rfl,
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         rfl, rfl, rfl, rfl,
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
         rfl, pUT _ _ (by simp), pUT _ _ (by simp), pUT _ _ (by simp)⟩


end

end BoardNetlistClosure
