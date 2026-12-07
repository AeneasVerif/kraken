/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Full
public import LeanQbe.T.Examples.Arisca.Proofs.CertBridge
import LeanQbe.T.Examples.Arisca.Proofs.Header
import LeanQbe.T.Examples.Arisca.Proofs.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_aig
import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Arena
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Poly.Poly1Helpers
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# Certificate-Opaque Well-Formedness Corollaries for ARiSCA (`Arisca.Proofs.FullWf`)

Strengthens the top-level `arisca_check_aig` / `ar_check_main` / `arisca_check_bytes` contracts
into `ariscaWfEnv` (`ariscaWfEnv_moduleOk : ModuleOk ariscaWfEnv ariscaModule`) so that acceptance
(`ret = 20#64`) certifies not only `ariscaCircuitProp` but also:
- `AigRep.outs_wf`: `∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M`;
- multiplier dimension bounds (`spec ≠ 2#32 → g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧
  g.outs.length ≤ 128`), ruling out empty-output `BitVec 0` or odd-input vacuity.

Exports arch-agnostic `BenchAbi` certificate-opaque corollaries fixing `wordAt artBytes 2 = 0`
(unsigned multiplier) and `wordAt artBytes 2 = 1` (signed multiplier). Strictly arch-free
(`0` `public section`, `0` `Arisca.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.FullWf

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.ProofKit LeanQbe.T.ProofUtil
open LeanQbe.T.BenchmarkCertKit Kraken
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Build.CertCommon
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Parse
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.CertBridge

/-! ## 1. Strengthened Circuit + AIG Well-Formedness Contracts -/

/-- Extra AIG output-literal and multiplier-dimension well-formedness side conditions checked
during `arisca_check_aig` preflight and `ar_parse_art_header_and_tables`. -/
@[expose] public def ariscaExtraWf (spec : BitVec 32) (g : Aig) : Prop :=
  (∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
  (spec ≠ 2#32 → g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128)

/-- Full circuit correctness plus `AigRep.outs_wf` and non-vacuous multiplier dimensions. -/
@[expose] public def ariscaAigWfProp (spec : BitVec 32) (g : Aig) : Prop :=
  ariscaCircuitProp spec g ∧ ariscaExtraWf spec g

/-- Strengthened `arisca_check_aig` contract carrying `ariscaAigWfProp`. -/
@[expose] public def ariscaCheckAigWfSpec : Spec [i64, i64, i64] [.bool] :=
  fun ⟨cx, art, art_len, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.aig = s.w + 776#64 ∧
      s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)) ∧
      AigArraysRep g aig olit ∧
      s.M.toNat = g.M ∧ s.I.toNat = g.I ∧
      s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧ s.pc = 0#32 ∧ s.tc = 0#32 ∧
      s.cur_nr = 0#32 ∧
      art_len.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      (arCtxMem cx s ⋆
        array64 s.aig aig ⋆
        array (t := i32) s.olit olit ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
        bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m')

/-- Strengthened `ar_check_main` contract carrying `ariscaAigWfProp`. -/
@[expose] public def arCheckMainWfSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun ⟨cx, aig, aig_len, art, art_len, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.top = 776#64 ∧
      776 ≤ s.wlen.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      aig_len.toNat = aigBytes.length ∧
      art_len.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧ s.pc = 0#32 ∧ s.tc = 0#32 ∧
      s.cur_nr = 0#32 ∧
      (arCtxMem cx s ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m')

/-- Strengthened `arisca_check_bytes` contract carrying `ariscaAigWfProp`. -/
@[expose] public def ariscaCheckBytesWfSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩ m Q _ =>
    ∃ (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      artLen.toNat = artBytes.length ∧
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m ∧
      (∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 → ∃ g : Aig, parseAig (toNatBytes aigBytes) = some g ∧
          ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
          region workPtr workLen.toNat ⋆ R) m' →
        Q (ret, ⟨⟩) m')

/-! ## 2. Strengthened Driver Proofs (`arisca_check_aig`, `ar_check_main`, `arisca_check_bytes`) -/

private theorem aigLo32_mask_wf (e : BitVec 64) :
    (e &&& 0xFFFFFFFF#64).setWidth 32 = aigLo32 e := by
  have hmask : ∀ (k : Nat) (hk : k < 32), (0xFFFFFFFF#32 : BitVec 32)[k] = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [aigLo32, hi]; intro _; exact hmask i hi

private theorem preflight_wf_fail (Γ : LeanQbe.T.Env)
    (hParseArt : ∀ xs m Q X, arParseArtHeaderAndTablesSpec xs m Q X →
      Γ "ar_parse_art_header_and_tables" [i64, i64, i64] [.bool] xs m Q X)
    {cx art artLen : Val i64} {Q : Post [.bool]} {X : XPost}
    {s : ArCtxState} {g : Aig} {aig : List (BitVec 64)} {olit : List (BitVec 32)}
    {artBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hwPos : 0 < s.w.toNat) (hwFit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (htop : s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length)
    (htle : s.top.toNat ≤ s.wlen.toNat)
    (haig : s.aig = s.w + 776#64)
    (hol : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)))
    (hAigArr : AigArraysRep g aig olit)
    (hM : s.M.toNat = g.M) (hI : s.I.toNat = g.I)
    (hA : s.A.toNat = g.ands.length) (hO : s.O.toNat = g.outs.length)
    (hrsn : s.rs_n = 0#32) (hrspt : s.rs_ptop = 0#64)
    (hrscap : s.rs_cap = 0#32) (hrspcap : s.rs_pcap = 0#64)
    (hartLen : artLen.toNat = artBytes.length) (hartFit : art.toNat + artBytes.length < 2 ^ 64)
    (hm : (arCtxMem cx s ⋆ array64 s.aig aig ⋆
      array (t := i32) s.olit olit ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
      bytes art artBytes ⋆ R) m)
    (hNot : ¬ ariscaExtraWf (BitVec.ofNat 32 (wordAt artBytes 2)) g)
    (hFail : ∀ (m' : Mem 64),
      (∃ s' : ArCtxState,
        (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes art artBytes ⋆ R) m') → Q (false, ⟨⟩) m') :
    Func.wp Γ arisca_check_aig_body (cx, art, artLen, ⟨⟩) m Q X := by
  have hm_col : (arCtxMem cx s ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
      bytes art artBytes ⋆ R) m := by
    have htop' : s.top.toNat = 776 + 8 * aig.length + 4 * olit.length := by
      rw [hAigArr.aig_len, hAigArr.olit_len]; exact htop
    have hol' : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * aig.length) := by
      rw [hAigArr.aig_len]; exact hol
    have hcol := aigArraysPre_collapse (m := m) (R := arCtxMem cx s ⋆ bytes art artBytes ⋆ R)
      hwFit htop' htle haig hol' (by framecalc)
    framecalc using hcol
  ar_hsteps_nogrp
  · ar_hstraight; exact hFail m ⟨s, hm_col⟩
  · ar_hstraight; exact hFail m ⟨s, hm_col⟩
  · have hMg : g.M ≤ 0x3FFFFFF0 := by
      have hcM : ¬ (1073741808#32).toNat < s.M.toNat := by assumption
      have hconst : (1073741808#32 : BitVec 32).toNat = 0x3FFFFFF0 := by decide
      omega
    have hI32 := s.I.isLt; have hA32 := s.A.isLt; have hM32 := s.M.isLt
    have hmeq : g.M = g.I + g.ands.length := by
      have hsum : (s.I.setWidth 64 + s.A.setWidth 64).toNat = g.I + g.ands.length := by
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), hI, hA]
      have hm64 : (s.M.setWidth 64).toNat = g.M := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hM]
      have hc' := congrArg BitVec.toNat hc
      rw [hsum, hm64] at hc'; exact hc'.symm
    refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
        let ⟨k, ⟨⟩⟩ := args
        m = mL ∧ k.toNat ≤ s.O.toNat ∧ rem = s.O.toNat - k.toNat ∧
        ∀ j < k.toNat, g.outs.getD j 0 / 2 ≤ g.M) ?_ ?_
    · intro J rem ⟨k, ⟨⟩⟩ mL hrec ⟨hmL, hk_le, _, hk_wf⟩
      subst mL
      ar_hsteps_nogrp
      · have hkO : k.toNat < s.O.toNat := hc; clear hc
        have hk_ol : k.toNat < olit.length := by rw [hAigArr.olit_len, ← hO]; exact hkO
        have hm_ol : (array (t := i32) s.olit olit ⋆
            (arCtxMem cx s ⋆ array64 s.aig aig ⋆
              region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
              bytes art artBytes ⋆ R)) m := by framecalc using hm
        refine wp_load_arr32_idx (off := 0) (i := k) (hm := hm_ol) (by simp)
          (by simpa using hk_ol) ?_
        ar_hsteps_nogrp
        · ar_hstraight; exact hFail m ⟨s, hm_col⟩
        · have hle_max : (olit.getD k.toNat 0#32).toNat ≤ 2 * g.M + 1 := by
            have hc' : ¬ (BitVec.toNat (2 : BitVec 32) * s.M.toNat +
                BitVec.toNat (1 : BitVec 32)) % 2 ^ 32 <
                (olit[0 + k.toNat]'(by simpa using hk_ol)).toNat := hc
            rw [show BitVec.toNat (2 : BitVec 32) = 2 from rfl,
              show BitVec.toNat (1 : BitVec 32) = 1 from rfl, hM,
              Nat.mod_eq_of_lt (by omega)] at hc'
            rw [getD_eq_getElem olit 0#32 hk_ol]
            simpa [Nat.zero_add] using Nat.le_of_not_lt hc'
          have hkp1 : (k + 1#32).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by have := s.O.isLt; omega)]
          exact hrec (s.O.toNat - (k + 1#32).toNat) (k + 1#32, ⟨⟩) m (by omega)
            ⟨rfl, by rw [hkp1]; omega, by rw [hkp1], fun j hj => by
              rw [hkp1] at hj
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
              · exact hk_wf j hlt
              · have ho := hAigArr.olit_eq k.toNat (by omega); omega⟩
      · have hkO : k.toNat = g.outs.length := by
          have hnc : ¬ k.toNat < s.O.toNat := hc; omega
        clear hc
        have houts_wf : ∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M :=
          fun j hj => hk_wf j (hkO ▸ hj)
        ar_hsteps_nogrp
        refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
            let ⟨k, ⟨⟩⟩ := args
            m = mL ∧ k.toNat ≤ s.A.toNat ∧ rem = s.A.toNat - k.toNat ∧
            ∀ j < k.toNat,
              (g.ands.getD j (0, 0)).1 / 2 < g.I + 1 + j ∧
              (g.ands.getD j (0, 0)).2 / 2 < g.I + 1 + j) ?_ ?_
        · intro J rem ⟨k, ⟨⟩⟩ mL hrec ⟨hmL, hk_le, _, hk_wf⟩
          subst mL
          ar_hsteps_nogrp
          · have hkA : k.toNat < s.A.toNat := hc; clear hc
            have hnd_nat : (s.I + 1#32 + k).toNat = g.I + 1 + k.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_add, hI,
                show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hk_aig : (s.I + 1#32 + k).toNat < aig.length := by
              rw [hnd_nat, hAigArr.aig_len]; omega
            have hk_aig64 : (BitVec.setWidth 64 (s.I + 1#32 + k)).toNat < aig.length := by
              rw [bv64_sw_toNat]; exact hk_aig
            ar_hstraight; ar_hsplit
            · ar_hstraight; exact hFail m ⟨s, hm_col⟩
            have hc_lo := hc; clear hc
            ar_hstraight; ar_hsplit
            · ar_hstraight; exact hFail m ⟨s, hm_col⟩
            · let eNd := aig[(BitVec.setWidth 64 (s.I + 1#32 + k)).toNat]'hk_aig64
              have hnd_sw' : (s.I.toNat + BitVec.toNat (1 : BitVec 32) + k.toNat) % 2 ^ 32 =
                  g.I + 1 + k.toNat := by
                rw [show BitVec.toNat (1 : BitVec 32) = 1 from rfl, hI,
                  Nat.mod_eq_of_lt (by omega)]
              have hnd_e : (s.I.toNat + BitVec.toNat (1 : BitVec 32) + k.toNat) % 2 ^ 32 =
                  (BitVec.setWidth 64 (s.I + 1#32 + k)).toNat := by
                rw [hnd_sw', bv64_sw_toNat, hnd_nat]
              have hlo_ok : (aigLo32 eNd).toNat / 2 < g.I + 1 + k.toNat := by
                have hc0 : ¬ (s.I.toNat + BitVec.toNat (1 : BitVec 32) + k.toNat) % 2 ^ 32 ≤
                    (eNd &&& 0xFFFFFFFF#64).toNat % 2 ^ 32 / 2 ^ 1 := by
                  simpa [eNd, hnd_e] using hc_lo
                have hlo_eq : (eNd &&& 0xFFFFFFFF#64).toNat % 2 ^ 32 = (aigLo32 eNd).toNat := by
                  rw [← BitVec.toNat_setWidth (i := 32) (eNd &&& 0xFFFFFFFF#64), aigLo32_mask_wf]
                rw [hnd_sw', hlo_eq, Nat.pow_one] at hc0; omega
              have hhi_ok : (aigHi32 eNd).toNat / 2 < g.I + 1 + k.toNat := by
                have hc1 : ¬ (s.I.toNat + BitVec.toNat (1 : BitVec 32) + k.toNat) % 2 ^ 32 ≤
                    eNd.toNat / 2 ^ 32 % 2 ^ 32 / 2 ^ 1 := by
                  simpa [eNd, hnd_e] using hc
                have hhi_eq : eNd.toNat / 2 ^ 32 % 2 ^ 32 = (aigHi32 eNd).toNat := by
                  have h32 : (eNd >>> 32).toNat = eNd.toNat / 2 ^ 32 := by
                    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                  rw [← h32, ← BitVec.toNat_setWidth (i := 32) (eNd >>> 32)]; rfl
                rw [hnd_sw', hhi_eq, Nat.pow_one] at hc1; omega
              have he_eq := hAigArr.ands_eq k.toNat (by omega)
              rw [show g.I + 1 + k.toNat = (BitVec.setWidth 64 (s.I + 1#32 + k)).toNat by
                rw [bv64_sw_toNat, hnd_nat]] at he_eq
              have hget_e : (aig.getD (BitVec.setWidth 64 (s.I + 1#32 + k)).toNat 0#64) = eNd :=
                getD_eq_getElem aig 0#64 hk_aig64
              rw [hget_e] at he_eq
              have hr0_ok : (g.ands.getD k.toNat (0, 0)).1 / 2 < g.I + 1 + k.toNat := by
                rcases he_eq with ⟨hl, _⟩ | ⟨_, hh⟩ <;> omega
              have hr1_ok : (g.ands.getD k.toNat (0, 0)).2 / 2 < g.I + 1 + k.toNat := by
                rcases he_eq with ⟨_, hh⟩ | ⟨hl, _⟩ <;> omega
              have hkp1 : (k + 1#32).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by have := s.A.isLt; omega)]
              exact hrec (s.A.toNat - (k + 1#32).toNat) (k + 1#32, ⟨⟩) m (by omega)
                ⟨rfl, by rw [hkp1]; omega, by rw [hkp1], fun j hj => by
                  rw [hkp1] at hj
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                  · exact hk_wf j hlt
                  · exact ⟨hr0_ok, hr1_ok⟩⟩
          · have hkA : k.toNat = g.ands.length := by
              have hnc : ¬ k.toNat < s.A.toNat := hc; omega
            have hAig : AigRep g aig olit :=
              { i_le_m := by omega, m_eq := hmeq,
                aig_len := hAigArr.aig_len, olit_len := hAigArr.olit_len,
                ands_eq := hAigArr.ands_eq, olit_eq := hAigArr.olit_eq,
                ands_wf := fun j hj => hk_wf j (hkA ▸ hj), outs_wf := houts_wf }
            ar_hstraight
            apply wp_call_of_spec
            refine hParseArt (cx, art, artLen, ()) _ _ _ ⟨s, g, aig, olit, artBytes, R,
              hwPos, hwFit, htop, htle, haig, hol, hAig, hMg, hM, hI, hA, hO,
              hrsn, hrspt, hrscap, hrspcap, hartLen, hartFit, hm, fun okP m2 hP => ?_⟩
            rcases hP with ⟨rfl, s', hs'w, hs'wl, hm2⟩ |
              ⟨rfl, s2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, hs2spec_w, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, hBind2, _⟩
            · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
              ar_hstraight
              exact hFail m2 ⟨s', by framecalc using hm2⟩
            · exfalso
              apply hNot
              refine ⟨hAig.outs_wf, fun hne => ?_⟩
              have hne2 : s2.spec ≠ 2#32 := hs2spec_w ▸ hne
              have hi := hBind2.i_even hne2
              have hmod : s2.modW = g.outs.length := by
                simp only [ArCtxState.modW, hne2, ↓reduceIte, hBind2.out_eq]
              have hob := hBind2.out_bounds
              rw [hmod] at hob
              exact ⟨hi.1, hi.2, hob.1, hob.2⟩
        · intro J hJ; ar_hsteps_nogrp
          exact hJ s.A.toNat (0#32, ⟨⟩) m
            ⟨rfl, Nat.zero_le _, Nat.sub_zero _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · intro J hJ; ar_hsteps_nogrp
      exact hJ s.O.toNat (0#32, ⟨⟩) m
        ⟨rfl, Nat.zero_le _, Nat.sub_zero _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

private theorem arisca_check_aig_wf_impl (Γ : LeanQbe.T.Env)
    (hParseArt : ∀ xs m Q X, arParseArtHeaderAndTablesSpec xs m Q X →
      Γ "ar_parse_art_header_and_tables" [i64, i64, i64] [.bool] xs m Q X)
    (hSetupDyn : ∀ xs m Q X, arSetupDynamicSpec xs m Q X →
      Γ "ar_setup_dynamic" [i64] [.bool] xs m Q X)
    (hGate : ∀ xs m Q X, arDoGateSpec xs m Q X → Γ "ar_do_gate" [i64] [.bool] xs m Q X)
    (hCone : ∀ xs m Q X, arDoConeSpec xs m Q X → Γ "ar_do_cone" [i64] [.bool] xs m Q X)
    (hBuildSp0 : ∀ xs m Q X, arBuildSp0Spec xs m Q X → Γ "ar_build_sp0" [i64] [.bool] xs m Q X)
    (hNW : ∀ xs m Q X, arNextWordSpec xs m Q X → Γ "ar_next_word" [i64] [.bool, i32] xs m Q X)
    (hBuildR : ∀ xs m Q X, arBuildRSpec xs m Q X → Γ "ar_build_R" [i64, i32] [.bool] xs m Q X)
    (hApply : ∀ xs m Q X, arApplySpec xs m Q X → Γ "ar_apply" [i64, i32] [.bool] xs m Q X)
    (hCneg : ∀ xs m Q X, arCnegSpec xs m Q X →
      Γ "ar_cneg" [i64, i64, i64] [i64, i64] xs m Q X) :
    ∀ xs m Q X, ariscaCheckAigWfSpec xs m Q X →
      Func.wp Γ arisca_check_aig_body xs m Q X := by
  rintro ⟨cx, art, artLen, ⟨⟩⟩ m Q X ⟨s, g, aig, olit, artBytes, R,
    hwPos, hwFit, htop, htle, haig, hol, hAigArr, hM, hI, hA, hO,
    hrsn, hrspt, hrscap, hrspcap, hptop, htn, hqn, hpc, htc, hcnr, hartLen, hartFit, hm, hQ⟩
  by_cases hEx : ariscaExtraWf (BitVec.ofNat 32 (wordAt artBytes 2)) g
  · exact arisca_check_aig_wp Γ hParseArt hSetupDyn hGate hCone hBuildSp0 hNW hBuildR hApply hCneg
      (cx, art, artLen, ()) m Q X
      ⟨s, g, aig, olit, artBytes, R, hwPos, hwFit, htop, htle, haig, hol, hAigArr,
        hM, hI, hA, hO, hrsn, hrspt, hrscap, hrspcap, hptop, htn, hqn, hpc, htc, hcnr,
        hartLen, hartFit, hm, fun ok m' hok hm' => hQ ok m' (fun h => ⟨hok h, hEx⟩) hm'⟩
  · exact preflight_wf_fail Γ hParseArt hwPos hwFit htop htle haig hol hAigArr
      hM hI hA hO hrsn hrspt hrscap hrspcap hartLen hartFit hm hEx
      (fun m' hs' => hQ false m' (fun h => by cases h) hs')

private theorem ar_check_main_wf_impl (Γ : LeanQbe.T.Env)
    (hParseAig : ∀ xs m Q X, arParseAigSpec xs m Q X →
      Γ "ar_parse_aig" [i64, i64, i64] [.bool] xs m Q X)
    (hCheckAig : ∀ xs m Q X, ariscaCheckAigWfSpec xs m Q X →
      Γ "arisca_check_aig" [i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, arCheckMainWfSpec xs m Q X → Func.wp Γ ar_check_main_body xs m Q X := by
  rintro ⟨cx, aig, aigLen, art, artLen, ⟨⟩⟩ m Q X ⟨s, aigBytes, artBytes, R,
    hwPos, htop, hwlenGe, hwFit, haigLen, hartLen, hartFit,
    hrsn, hrspt, hrscap, hrspcap, hptop, htn, hqn, hpc, htc, hcnr, hm, hQ⟩
  ar_hstraight
  apply wp_call_of_spec
  refine hParseAig (cx, aig, aigLen, ()) _ _ _ ⟨s, aigBytes, bytes art artBytes ⋆ R,
    hwPos, htop, hwlenGe, hwFit, haigLen, by framecalc using hm, fun okA m1 hA => ?_⟩
  rcases hA with ⟨rfl, s', hs'w, hs'wl, _, _, _, _, _, _, _, hm1⟩ |
    ⟨rfl, g, aigArr, olit, s1, hParseG, hAig, _, hs1w, hs1wl, _, _, _,
      hs1rsn, hs1rspt, hs1rscap, hs1rspcap, hs1ptop, hs1tn, hs1qn, hs1pc, hs1tc, hs1cnr,
      hs1M, hs1I, hs1A, hs1O, hs1aig, hs1ol, hs1top, hs1tlen, hm1⟩
  · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
    ar_hstraight
    exact hQ false m1 (fun h => by cases h) ⟨s', by framecalc using hm1⟩
  · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
    ar_hstraight
    have hm1' : (arCtxMem cx s1 ⋆ array64 s1.aig aigArr ⋆
        array (t := i32) s1.olit olit ⋆ region (s1.w + s1.top) (s1.wlen.toNat - s1.top.toNat) ⋆
        bytes art artBytes ⋆ (bytes aig aigBytes ⋆ R)) m1 := by framecalc using hm1
    have hAigArr : AigArraysRep g aigArr olit :=
      ⟨hAig.aig_len, hAig.olit_len, hAig.ands_eq, hAig.olit_eq⟩
    apply wp_call_of_spec
    refine hCheckAig (cx, art, artLen, ()) _ _ _ ⟨s1, g, aigArr, olit, artBytes,
      bytes aig aigBytes ⋆ R,
      hs1w ▸ hwPos, hs1w ▸ hs1wl ▸ hwFit, hs1top, hs1tlen,
      hs1w ▸ hs1aig, hs1w ▸ hs1ol, hAigArr, hs1M, hs1I, hs1A, hs1O,
      hs1rsn.trans hrsn, hs1rspt.trans hrspt, hs1rscap.trans hrscap, hs1rspcap.trans hrspcap,
      hs1ptop.trans hptop, hs1tn.trans htn, hs1qn.trans hqn, hs1pc.trans hpc, hs1tc.trans htc,
      hs1cnr.trans hcnr, hartLen, hartFit, hm1', fun okC m2 hokC ⟨s', hm2⟩ => ?_⟩
    ar_hstraight
    rw [hs1w, hs1wl] at hm2
    exact hQ okC m2 (fun hok => ⟨g, hParseG, hokC hok⟩) ⟨s', by framecalc using hm2⟩

private theorem bv64_ult_sub_max_wf (p cap : BitVec 64)
    (h : ((0xFFFFFFFFFFFFFFFF#64 - p).ult cap) = false) :
    p.toNat + cap.toNat < 2 ^ 64 := by
  have := p.isLt; have := cap.isLt
  have hmax : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have hp : p.toNat ≤ (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat := by omega
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hp), hmax] at h
  omega

private theorem bv64_pad_eq_wf (p : BitVec 64) :
    (((8 : BitVec 64) - (p &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat =
      (8 - p.toNat % 8) % 8 := by
  have h1 : (p &&& (7 : BitVec 64)).toNat = p.toNat % 8 := by
    rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod p.toNat 3
  have hlt1 : (p &&& (7 : BitVec 64)).toNat < 8 := by rw [h1]; exact Nat.mod_lt _ (by decide)
  have hsub : ((8 : BitVec 64) - (p &&& (7 : BitVec 64))).toNat = 8 - p.toNat % 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show ((8 : BitVec 64)).toNat = 8 from rfl]; omega)),
      show ((8 : BitVec 64)).toNat = 8 from rfl, h1]
  rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl, hsub]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - p.toNat % 8) 3

private theorem arisca_check_bytes_wf_impl (Γ : LeanQbe.T.Env)
    (hMain : ∀ xs m Q X, arCheckMainWfSpec xs m Q X →
      Γ "ar_check_main" [i64, i64, i64, i64, i64] [.bool] xs m Q X) :
    ∀ xs m Q X, ariscaCheckBytesWfSpec xs m Q X →
      Func.wp Γ arisca_check_bytes_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨aigBytes, artBytes, R, haigLen, hartLen, hm, hQ⟩
  ar_hstraight
  ar_hsplit
  · ar_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) hm
  · clear hc; ar_hstraight; ar_hsplit
    · ar_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) hm
    · clear hc; ar_hstraight; ar_hsplit
      · ar_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) hm
      · have hw_ne0 : workPtr ≠ 0#64 := hc; clear hc
        have hw_pos : 0 < workPtr.toNat :=
          Nat.pos_of_ne_zero fun h0 => hw_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
        ar_hstraight
        refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
        · ar_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) hm
        · ar_hstraight
          refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
          · ar_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) hm
          · have hartFit : artPtr.toNat + artBytes.length < 2 ^ 64 := by
              rw [← hartLen]; exact bv64_ult_sub_max_wf artPtr artLen hc
            ar_hstraight
            refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
            · ar_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) hm
            · have hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64 :=
                bv64_ult_sub_max_wf workPtr workLen hc
              ar_hstraight
              let padNat := (8 - workPtr.toNat % 8) % 8
              have hpad_lt8 : padNat < 8 := Nat.mod_lt _ (by decide)
              have hpad_eq :
                  (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                    (7 : BitVec 64))).toNat = padNat :=
                bv64_pad_eq_wf workPtr
              have hpad_bv :
                  (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                    (7 : BitVec 64))) = BitVec.ofNat 64 padNat :=
                BitVec.eq_of_toNat_eq (by
                  rw [hpad_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              ar_hsplit
              · ar_hstraight; exact hQ 0#64 m (fun h => absurd h (by decide)) hm
              · have hlen_ge : padNat + 776 ≤ workLen.toNat := by
                  have h776 :
                      (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                        (7 : BitVec 64)) + 776#64).toNat = padNat + 776 := by
                    rw [BitVec.toNat_add, show (776#64 : BitVec 64).toNat = 776 from rfl,
                      hpad_eq, Nat.mod_eq_of_lt (by omega)]
                  have hnc : ¬ workLen.toNat < padNat + 776 := by rw [← h776]; exact hc
                  omega
                clear hc
                let workBase := workPtr + BitVec.ofNat 64 padNat
                let avail := workLen.toNat - padNat
                let padR := region workPtr padNat ⋆ R
                have hm_sp2 : (region workBase 776 ⋆ (region (workBase + 776#64) (avail - 776) ⋆
                    bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)) m := by
                  have : workLen.toNat ≤ 2 ^ 64 := by omega
                  have : padNat + (776 + (avail - 776)) = workLen.toNat := by omega
                  dsimp only [workBase, padR]; framecalc using hm
                obtain ⟨zs0, hzs0, hm_arr⟩ := region776_to_array_u8 (a := workBase)
                  (R := region (workBase + 776#64) (avail - 776) ⋆
                    bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)
                  (m := m) hm_sp2
                ar_hstraight
                rw [hpad_bv]
                have hav_bv : workLen - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64)]
                    omega)), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
                rw [hav_bv]
                change wp Γ Q X (.group _ _) m
                refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i64]) (mL : Mem 64) =>
                    let ⟨zi, ⟨⟩⟩ := args
                    zi.toNat ≤ 776 ∧ rem = 776 - zi.toNat ∧
                    ∃ zs : List (BitVec 8), zs.length = 776 ∧
                      (∀ k < zi.toNat, zs.getD k 0#8 = 0#8) ∧
                      (array (t := i8) workBase zs ⋆
                        region (workBase + 776#64) (avail - 776) ⋆
                        bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR) mL) ?_ ?_
                · intro J rem ⟨zi, ⟨⟩⟩ mL hrec ⟨hzi_le, _, zs, hzs_len, hzs0_k, hmL⟩
                  ar_hstraight
                  refine FC.Head.head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
                  · ar_hstraight
                    simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc
                    rw [show ((776 : BitVec 64)).toNat = 776 from rfl] at hc
                    have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine wp_store_sep (c0_store_array8 (a := workBase) (i := zi) (xs := zs)
                        (R := region (workBase + 776#64) (avail - 776) ⋆
                          bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)
                        (BitVec.truncate 8 0#32) (by framecalc using hmL)
                        (by rw [hzs_len]; exact hc))
                      fun m_st hm_st => ?_
                    ar_hstraight
                    rw [show BitVec.truncate 8 0#32 = 0#8 from rfl] at hm_st
                    exact hrec (776 - (zi + 1#64).toNat) (zi + 1#64, ⟨⟩) m_st (by omega)
                      ⟨by omega, by rw [hzi1], zs.set zi.toNat 0#8, by simp [hzs_len],
                       fun k hk => by
                         rw [hzi1] at hk
                         rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
                         · rw [getD_eq_getElem (zs.set zi.toNat 0#8) 0#8
                             (by rw [List.length_set, hzs_len]; omega),
                             List.getElem_set_ne (by omega)]
                           have hk0 := hzs0_k k hlt
                           rwa [getD_eq_getElem zs 0#8 (by omega)] at hk0
                         · rw [getD_eq_getElem (zs.set zi.toNat 0#8) 0#8
                             (by rw [List.length_set, hzs_len]; omega),
                             List.getElem_set_self (by rw [List.length_set, hzs_len]; exact hc)],
                       by framecalc⟩
                  · simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not] at hc
                    rw [show ((776 : BitVec 64)).toNat = 776 from rfl] at hc
                    have hzi_eq : zi.toNat = 776 := by omega
                    have hzs_rep : zs = List.replicate 776 0#8 := by
                      refine List.ext_getElem (by rw [hzs_len, List.length_replicate])
                        (fun k hk1 _ => ?_)
                      simp only [List.getElem_replicate]
                      have hk' := hzs0_k k (by omega)
                      rwa [getD_eq_getElem zs 0#8 (by omega)] at hk'
                    rw [hzs_rep] at hmL
                    have hmL_ctx := array_zero776_to_arCtxMem (cx := workBase)
                      (R := region (workBase + 776#64) (avail - 776) ⋆
                        bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆ padR)
                      (m := mL) (by framecalc using hmL)
                    ar_hsteps_nogrp
                    let s0 : ArCtxState :=
                      { zeroArCtxState with
                        w := workBase, wlen := BitVec.ofNat 64 avail, top := 776#64 }
                    have hwb_toNat : workBase.toNat = workPtr.toNat + padNat := by
                      dsimp only [workBase]
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : workPtr.toNat + padNat < 2 ^ 64)]
                    have hwb_pos : 0 < workBase.toNat := by omega
                    have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
                    dsimp only [Arg.val]
                    apply wp_call_of_spec
                    refine hMain _ _ _ _ ⟨s0, aigBytes, artBytes, padR,
                      hwb_pos, rfl, by rw [hav64]; omega,
                      by dsimp only [s0]; rw [hav64, hwb_toNat]; omega,
                      haigLen, hartLen, hartFit,
                      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                      by dsimp only [Arg.val, s0]; rw [hav64]; framecalc,
                      fun ok m' hok ⟨s', hm'⟩ => ?_⟩
                    have hm'_reg : (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
                        region workPtr workLen.toNat ⋆ R) m' := by
                      dsimp only [Arg.val, s0, padR, workBase] at hm' ⊢; rw [hav64] at hm'
                      have : workLen.toNat ≤ 2 ^ 64 := by omega
                      have : padNat + (776 + (avail - 776)) = workLen.toNat := by omega
                      framecalc [→ arCtxMem_to_region]
                    cases ok
                    · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
                      ar_hstraight
                      exact hQ 0#64 m' (fun h => absurd h (by decide)) hm'_reg
                    · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
                      ar_hstraight
                      exact hQ 20#64 m' (fun _ => hok rfl) hm'_reg
                · intro J hJ; ar_hsteps_nogrp
                  exact hJ 776 (0#64, ⟨⟩) m ⟨Nat.zero_le _, Nat.sub_zero _, zs0, hzs0,
                    fun k hk => absurd hk (Nat.not_lt_zero k), by framecalc using hm_arr⟩

/-! ## 3. Strengthened Closed Environment `ariscaWfEnv` & `ModuleOk` -/

/-- Driver rows with top 3 entries upgraded to carry `ariscaAigWfProp`. -/
@[expose] public def ariscaDriverWfSpecs : List SpecEntry :=
  Spec.Driver.specs.take 11 ++
  [ ⟨"arisca_check_aig", [i64, i64, i64], [.bool], ariscaCheckAigWfSpec, true⟩
  , ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainWfSpec, true⟩
  , ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], ariscaCheckBytesWfSpec, true⟩ ]

/-- Closed `45`-row specification table for `ariscaModule` carrying `ariscaAigWfProp`. -/
@[expose] public def ariscaWfSpecTable : List SpecEntry :=
  Spec.Header.specs ++ Spec.Parse.specs ++ Spec.Poly.specs ++ ariscaDriverWfSpecs

/-- Closed `Env` for `ariscaModule` with `AigRep.outs_wf` and multiplier dimension bounds. -/
@[expose] public def ariscaWfEnv : T.Env := T.Env.ofTable ariscaWfSpecTable

private theorem ariscaWfSpecTable_nodup : (ariscaWfSpecTable.map SpecEntry.name).Nodup := by
  have h : ariscaWfSpecTable.map SpecEntry.name = ariscaSpecTable.map SpecEntry.name := rfl
  rw [h]; exact ariscaSpecTable_nodup

private theorem ariscaWfSpecTable_noExit : ∀ e ∈ ariscaWfSpecTable, e.noExit = true := by
  intro e he
  simp only [ariscaWfSpecTable, ariscaDriverWfSpecs, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with (((h | h) | h) | (h | rfl | rfl | rfl))
  · exact List.all_eq_true.mp Spec.Header.specs_noExit e h
  · exact List.all_eq_true.mp Spec.Parse.specs_noExit e h
  · exact List.all_eq_true.mp Spec.Poly.specs_noExit e h
  · exact List.all_eq_true.mp Spec.Driver.specs_noExit e (List.mem_of_mem_take h)
  · rfl
  · rfl
  · rfl

/-- Every function in `ariscaModule` ignores exit continuations in `ariscaWfEnv`. -/
public theorem ariscaWfEnv_inlNoExit : ∀ g ∈ ariscaModule.fns, InlNoExit ariscaWfEnv g :=
  fun g _ => T.Env.ofTable_noExit ariscaWfSpecTable_noExit g.name g.as g.rs

private theorem ariscaWfEnv_sat_self : ariscaWfEnv.Sat ariscaWfSpecTable :=
  T.Env.Sat.ofTable_self ariscaWfSpecTable_nodup

private theorem ariscaWfEnv_sat_driver_weak : ariscaWfEnv.Sat Spec.Driver.specs := by
  intro e he xs m Q X hspec
  have hdrv : ariscaWfEnv.Sat ariscaDriverWfSpecs := Env.Sat.right ariscaWfEnv_sat_self
  simp only [Spec.Driver.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · exact hdrv _ (by simp [ariscaDriverWfSpecs, Spec.Driver.specs]) xs m Q X hspec
  · rcases xs with ⟨cx, art, artLen, ⟨⟩⟩
    rcases hspec with ⟨s, g, aig, olit, artBytes, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, hQ⟩
    exact hdrv ⟨"arisca_check_aig", [i64, i64, i64], [.bool], ariscaCheckAigWfSpec, true⟩
      (by simp [ariscaDriverWfSpecs]) _ _ _ _
      ⟨s, g, aig, olit, artBytes, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, fun ok m' hok hm' =>
          hQ ok m' (fun h => (hok h).1) hm'⟩
  · rcases xs with ⟨cx, aig, aigLen, art, artLen, ⟨⟩⟩
    rcases hspec with ⟨s, aigBytes, artBytes, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      h12, h13, h14, h15, h16, h17, h18, hQ⟩
    exact hdrv ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainWfSpec, true⟩
      (by simp [ariscaDriverWfSpecs]) _ _ _ _
      ⟨s, aigBytes, artBytes, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, fun ok m' hok hm' =>
          hQ ok m' (fun h => let ⟨g, hp, hwf⟩ := hok h; ⟨g, hp, hwf.1⟩) hm'⟩
  · rcases xs with ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩
    rcases hspec with ⟨aigBytes, artBytes, R, h1, h2, h3, hQ⟩
    exact hdrv ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaCheckBytesWfSpec, true⟩ (by simp [ariscaDriverWfSpecs]) _ _ _ _
      ⟨aigBytes, artBytes, R, h1, h2, h3, fun ret m' h20 hm' =>
        hQ ret m' (fun h => let ⟨g, hp, hwf⟩ := h20 h; ⟨g, hp, hwf.1⟩) hm'⟩

/-- Closed `ModuleOk` for `ariscaModule` against the strengthened `ariscaWfEnv`. -/
public theorem ariscaWfEnv_moduleOk : ModuleOk ariscaWfEnv ariscaModule := by
  have h012 := Env.Sat.left ariscaWfEnv_sat_self
  have h01 := Env.Sat.left h012
  have hHdr := Env.Sat.left h01
  have hPrs := Env.Sat.right h01
  have hPly := Env.Sat.right h012
  have hDrvWf := Env.Sat.right ariscaWfEnv_sat_self
  have hH := Proofs.Header.cert ariscaWfEnv (Env.Sat.nil ariscaWfEnv) hHdr
  have hP := Proofs.Parse.cert ariscaWfEnv hHdr hPrs
  have hPo := Proofs.Poly.cert ariscaWfEnv hHdr hPly
  have hDWeak := Proofs.Driver.cert ariscaWfEnv h012 ariscaWfEnv_sat_driver_weak
  have hParseAig := Spec.Parse.has_ar_parse_aig hPrs
  have hParseArt := Spec.Parse.has_ar_parse_art_header_and_tables hPrs
  have hNW := Spec.Header.has_ar_next_word hHdr
  have hCneg := Spec.Header.has_ar_cneg hHdr
  have hBuildSp0 := Spec.Poly.has_ar_build_sp0 hPly
  have hBuildR := Spec.Poly.has_ar_build_R hPly
  have hApply := Spec.Poly.has_ar_apply hPly
  have hSetupDyn := Spec.Driver.has_ar_setup_dynamic ariscaWfEnv_sat_driver_weak
  have hGate := Spec.Driver.has_ar_do_gate ariscaWfEnv_sat_driver_weak
  have hCone := Spec.Driver.has_ar_do_cone ariscaWfEnv_sat_driver_weak
  have hCheckAigWf : ariscaWfEnv.Has "arisca_check_aig" ariscaCheckAigWfSpec :=
    fun xs m Q X h => hDrvWf ⟨"arisca_check_aig", [i64, i64, i64], [.bool],
      ariscaCheckAigWfSpec, true⟩ (by simp [ariscaDriverWfSpecs]) xs m Q X h
  have hCheckMainWf : ariscaWfEnv.Has "ar_check_main" arCheckMainWfSpec :=
    fun xs m Q X h => hDrvWf ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool],
      arCheckMainWfSpec, true⟩ (by simp [ariscaDriverWfSpecs]) xs m Q X h
  have hDWf : TableImpl ariscaWfEnv Src.Driver.fns ariscaDriverWfSpecs := by
    simp only [TableImpl, Src.Driver.fns, Src.Driver.arisca_driver_fns,
      ariscaDriverWfSpecs, Spec.Driver.specs] at hDWeak ⊢
    rcases hDWeak with ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, _⟩
    exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
      SpecEntry.Impl.of (arisca_check_aig_wf_impl ariscaWfEnv hParseArt hSetupDyn hGate hCone
        hBuildSp0 hNW hBuildR hApply hCneg),
      SpecEntry.Impl.of (ar_check_main_wf_impl ariscaWfEnv hParseAig hCheckAigWf),
      SpecEntry.Impl.of (arisca_check_bytes_wf_impl ariscaWfEnv hCheckMainWf),
      trivial⟩
  have hHP := TableImpl.append_sigs hH Proofs.Header.specs_sigs hP
  have hHPPo := TableImpl.append_sigs hHP
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.Parse.specs_sigs]) hPo
  have hAll := TableImpl.append_sigs hHPPo
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.Parse.specs_sigs,
      Proofs.Poly.specs_sigs]) hDWf
  have hImpl : TableImpl ariscaWfEnv ariscaModule.fns ariscaWfSpecTable := by
    simpa only [ariscaModule_fns, ariscaFns, ariscaWfSpecTable] using hAll
  exact Module.moduleOk_of_checkAcyclic ariscaModule_checkAcyclic ariscaModule_wf
    (Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic ariscaModule_checkAcyclic) hImpl)

private theorem ariscaWfEnv_check_bytes :
    ∀ xs m Q X, ariscaCheckBytesWfSpec xs m Q X →
      ariscaWfEnv "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
  fun xs m Q X h =>
    T.Env.ofTable_of_mem
      (e := ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        ariscaCheckBytesWfSpec, true⟩)
      (by simp [ariscaWfSpecTable, ariscaDriverWfSpecs])
      ariscaWfSpecTable_nodup h

/-! ## 4. Certificate-Opaque Multiplier `BenchAbi` Corollaries (`spec = 0`, `spec = 1`) -/

section AbiWf

variable (A : BenchAbi) [PostPairOk A.T]

/-- Strengthened end-to-end `BenchAbi` theorem carrying `ariscaAigWfProp` (`AigRep.outs_wf` +
multiplier dimension bounds). -/
public theorem arisca_check_bytes_wf_abi
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    (aigBytes artBytes : List UInt8)
    (haig : aig_len.toNat = aigBytes.length)
    (hart : art_len.toNat = artBytes.length)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = aig_ptr) (h1 : A.argAt 1 s = aig_len)
    (h2 : A.argAt 2 s = art_ptr) (h3 : A.argAt 3 s = art_len)
    (h4 : A.argAt 4 s = work_ptr) (h5 : A.argAt 5 s = work_len)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧
            ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
          A.exitFrame s (cert.bound "arisca_check_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  have hspec : ariscaWfEnv "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (aig_ptr, aig_len, art_ptr, art_len, work_ptr, work_len, ()) m
      (fun r m' =>
        (r.1 = 20#64 →
          ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧
            ariscaAigWfProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) ∧
        (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆
          region work_ptr work_len.toNat) m')
      (fun _ _ _ _ => False) :=
    ariscaWfEnv_check_bytes _ _ _ _
      ⟨aigBytes, artBytes, emp, haig, hart, by rwa [sep_emp],
        fun _ _ h20 hm' => ⟨h20, by rwa [sep_emp] at hm'⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (arisca_entry_eventually_of_moduleOk_abi A cert hleg hh ariscaWfEnv ariscaWfEnv_moduleOk
      ariscaWfEnv_inlNoExit k₀ hc hu aig_ptr aig_len art_ptr art_len work_ptr work_len
      hspec s ra R h0 h1 h2 h3 h4 h5 hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', m', ⟨h20, hm'⟩, hdmem⟩
  exact ⟨hpc, h20, hcs, hsp', sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hdmem⟩

/-- Certificate-opaque unsigned-multiplier corollary (`wordAt artBytes 2 = 0`): acceptance
(`ret = 20#64`) certifies `AigRep.outs_wf`, non-vacuous dimensions (`g.I % 2 = 0 ∧ 2 ≤ g.I ∧
1 ≤ g.outs.length ∧ g.outs.length ≤ 128`), and exact unsigned multiplication modulo `2^|O|`. -/
public theorem arisca_check_bytes_unsigned_mul_abi
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    (aigBytes artBytes : List UInt8)
    (haig : aig_len.toNat = aigBytes.length)
    (hart : art_len.toNat = artBytes.length)
    (hspec : wordAt artBytes 2 = 0)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = aig_ptr) (h1 : A.argAt 1 s = aig_len)
    (h2 : A.argAt 2 s = art_ptr) (h3 : A.argAt 3 s = art_len)
    (h4 : A.argAt 4 s = work_ptr) (h5 : A.argAt 5 s = work_len)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧
            (∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
            g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128 ∧
            ∀ ρ : Nat → Bool,
              BitVec.ofNat g.outs.length (outWord g ρ) =
                BitVec.ofInt g.outs.length (inWord false (g.I / 2) ρ 0) *
                  BitVec.ofInt g.outs.length (inWord false (g.I / 2) ρ (g.I / 2))))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  refine eventually_weaken _ _ _ _ ?_
    (arisca_check_bytes_wf_abi A cert hleg hh k₀ hc hu aig_ptr aig_len art_ptr art_len
      work_ptr work_len aigBytes artBytes haig hart s ra R h0 h1 h2 h3 h4 h5 hsp hmem)
  rintro st ⟨hpc, h20, _⟩
  refine ⟨hpc, fun hret => ?_⟩
  obtain ⟨g, hp, hcirc, houts, hdim⟩ := h20 hret
  rw [hspec] at hcirc hdim
  have hne2 : (BitVec.ofNat 32 0 : BitVec 32) ≠ 2#32 := by decide
  obtain ⟨hie, hi2, ho1, ho128⟩ := hdim hne2
  simp only [ariscaCircuitProp, hne2, ↓reduceIte] at hcirc
  exact ⟨g, hp, houts, hie, hi2, ho1, ho128, by simpa using hcirc.2⟩

/-- Certificate-opaque signed-multiplier corollary (`wordAt artBytes 2 = 1`): acceptance
(`ret = 20#64`) certifies `AigRep.outs_wf`, non-vacuous dimensions (`g.I % 2 = 0 ∧ 2 ≤ g.I ∧
1 ≤ g.outs.length ∧ g.outs.length ≤ 128`), and exact signed multiplication modulo `2^|O|`. -/
public theorem arisca_check_bytes_signed_mul_abi
    (cert : LinkedCert A.T A.L A.lt A.hcl ariscaModule [] [] 0 2048)
    (hleg : LegalSigAll A.lt ariscaModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    (aigBytes artBytes : List UInt8)
    (haig : aig_len.toNat = aigBytes.length)
    (hart : art_len.toNat = artBytes.length)
    (hspec : wordAt artBytes 2 = 1)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (h0 : A.argAt 0 s = aig_ptr) (h1 : A.argAt 1 s = aig_len)
    (h2 : A.argAt 2 s = art_ptr) (h3 : A.argAt 3 s = art_len)
    (h4 : A.argAt 4 s = work_ptr) (h5 : A.argAt 5 s = work_len)
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      (bytes aig_ptr aigBytes ⋆ bytes art_ptr artBytes ⋆ region work_ptr work_len.toNat) ⋆
      A.entryFrame s ra (cert.bound "arisca_check_bytes") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ g : Aig,
            parseAig (toNatBytes aigBytes) = some g ∧
            (∀ j < g.outs.length, g.outs.getD j 0 / 2 ≤ g.M) ∧
            g.I % 2 = 0 ∧ 2 ≤ g.I ∧ 1 ≤ g.outs.length ∧ g.outs.length ≤ 128 ∧
            ∀ ρ : Nat → Bool,
              BitVec.ofNat g.outs.length (outWord g ρ) =
                BitVec.ofInt g.outs.length (inWord true (g.I / 2) ρ 0) *
                  BitVec.ofInt g.outs.length (inWord true (g.I / 2) ρ (g.I / 2))))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "arisca_check_bytes")) := by
  refine eventually_weaken _ _ _ _ ?_
    (arisca_check_bytes_wf_abi A cert hleg hh k₀ hc hu aig_ptr aig_len art_ptr art_len
      work_ptr work_len aigBytes artBytes haig hart s ra R h0 h1 h2 h3 h4 h5 hsp hmem)
  rintro st ⟨hpc, h20, _⟩
  refine ⟨hpc, fun hret => ?_⟩
  obtain ⟨g, hp, hcirc, houts, hdim⟩ := h20 hret
  rw [hspec] at hcirc hdim
  have hne2 : (BitVec.ofNat 32 1 : BitVec 32) ≠ 2#32 := by decide
  obtain ⟨hie, hi2, ho1, ho128⟩ := hdim hne2
  simp only [ariscaCircuitProp, hne2, ↓reduceIte] at hcirc
  exact ⟨g, hp, houts, hie, hi2, ho1, ho128, by simpa using hcirc.2⟩

end AbiWf

end LeanQbe.T.Examples.Arisca.Proofs.FullWf
