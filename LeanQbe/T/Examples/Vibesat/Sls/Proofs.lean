/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Wasm.Pipeline
public import LeanQbe.T.Examples.Vibesat.Sls.WasmBytes
public import LeanQbe.T.Examples.Vibesat.Sls.Src
public import LeanQbe.T.Examples.Vibesat.Sls.Spec
public import LeanQbe.T.Examples.Vibesat.Sls.ProofsExport
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr32
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# End-to-End FrameCalc WP & Wasm-SFI Soundness Proofs for `Vibesat.Sls` (`Vibesat.Sls.Proofs`)

Proves (`<= std3`, `0` sorry):
1. `vibesat_sls_export_vsl1_wp` (from `Vibesat.Sls.ProofsExport`): read-only export into `VSL1`.
2. `vibesat_sls_apply_vso1_wp`: bounds-checked read of `VSO1` output from Wasm linear memory,
   seeding `phases`/`phases_target`/`phases_best` and writing normalized candidate literal values
   into `walk_vals`.
3. `vibesat_sls_wasm_fuel_wp` / `vibesat_sls_wasm_wp`: end-to-end Paradigm-C Wasm-SFI host driver
   preserving `SearchMem`, `SearchSparseInv`, `ArrLensOk`, `M6Geom`, and `wasmOptFrame`.
4. `cert : TableImpl`: assembled `4`-row specification certificate for `Vibesat.Sls.Src.fns`.
5. `sls_wasmSandboxEnv_satisfies_extern`, `slsValid_semScc_satisfies_extern`, and
   `slsHostile_semScc_satisfies_extern`: `0`-guest-WP-LOC Wasm-SFI bridge connecting both the valid
   `CCAnr`/PAWS guest and the hostile guest to `vibesatSlsExternSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Sls.Proofs

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Sls.WasmBytes
open LeanQbe.T.Examples.Vibesat.Sls.Src
open LeanQbe.T.Examples.Vibesat.Sls.Spec
open Kraken.Bedrock2.Test

/-! ## 1. Region Split/Merge Helpers -/

private theorem region_split_bytes {base : BitVec 64} {len cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : len ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hm : (region base cap ⋆ F) m) :
    ∃ wmem : List UInt8, wmem.length = len ∧
      (bytes base wmem ⋆ region (base + BitVec.ofNat 64 len) (cap - len) ⋆ F) m := by
  have hcap_eq : cap = len + (cap - len) := by omega
  rw [hcap_eq, region_split (by omega)] at hm
  have hm' : (region base len ⋆ (region (base + BitVec.ofNat 64 len) (cap - len) ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨wmem, hwlen, hbytes⟩ := region_sep_elim hm'
  exact ⟨wmem, hwlen, sep_cast hbytes (by ac_rfl)⟩

private theorem bytes_merge_region {base : BitVec 64} {wmem : List UInt8} {len cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hwlen : wmem.length = len) (hle : len ≤ cap)
    (hcap : cap ≤ 2 ^ 64)
    (hm : (bytes base wmem ⋆ region (base + BitVec.ofNat 64 len) (cap - len) ⋆ F) m) :
    (region base cap ⋆ F) m := by
  have hm' : (bytes base wmem ⋆ (region (base + BitVec.ofNat 64 len) (cap - len) ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hreg1 : (region base len ⋆ (region (base + BitVec.ofNat 64 len) (cap - len) ⋆ F)) m := by
    rw [sep_iff] at hm' ⊢
    obtain ⟨m1, m2, hu, hd, hb, hr⟩ := hm'
    exact ⟨m1, m2, hu, hd, hwlen ▸ bytes_to_region hb, hr⟩
  have hcap_eq : cap = len + (cap - len) := by omega
  rw [hcap_eq, region_split (by omega)]
  exact sep_cast hreg1 (by ac_rfl)

/-! ## 2. `StateLens` Workspace & `vibesat_sls_apply_vso1` WP Proof -/

private c0_state_lens! SlsAppWs (h : FullHdr) where
  [wv : u8 at h.walk_vals, ph : u8 at h.phases,
   pt : u8 at h.phases_target, pb : u8 at h.phases_best]

private abbrev slsAppWsOf (wv ph pt pb : List (BitVec 8)) : SlsAppWs :=
  ⟨fun | .wv => wv | .ph => ph | .pt => pt | .pb => pb⟩

private abbrev SlsAppMem (hp : BitVec 64) (h : FullHdr)
    (wv ph pt pb : List (BitVec 8)) (memBase : BitVec 64) (wmem : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  SlsAppWs.At h (slsAppWsOf wv ph pt pb) ⋆ (Eq (h.At hp) ⋆ (bytes memBase wmem ⋆ R))

fc_unfold SlsAppMem

private theorem slsAppWs_at_eq (h : FullHdr) (vs : ArrVals) :
    SlsAppWs.At h (slsAppWsOf vs.walk_vals vs.phases vs.phases_target vs.phases_best) =
      ArrSet h slsApplyArrs vs := by
  simp [SlsAppWs.At, Ws.At, SlsAppWs.lens, SetLens.toStateLens, SlsAppWs.Tag.all,
    Ws.sepL, SlsAppWs.pred, SlsAppWs.get,
    slsApplyArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]

private theorem slsAppMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {memBase : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h slsApplyArrs vs ⋆ bytes memBase wmem ⋆ R) m) :
    SlsAppMem hp h vs.walk_vals vs.phases vs.phases_target vs.phases_best memBase wmem R m := by
  unfold SlsAppMem; rw [slsAppWs_at_eq]; exact sep_cast hm (by ac_rfl)

private theorem slsAppMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wv' ph' pt' pb' : List (BitVec 8)}
    {memBase : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SlsAppMem hp h wv' ph' pt' pb' memBase wmem R m) :
    (Eq (h.At hp) ⋆ ArrSet h slsApplyArrs
      ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set .phases_best pb') ⋆
      bytes memBase wmem ⋆ R) m := by
  let vs' := ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set
    .phases_best pb')
  have heq : SlsAppWs.At h (slsAppWsOf wv' ph' pt' pb') = ArrSet h slsApplyArrs vs' := by
    simpa [vs', ArrVals.set] using slsAppWs_at_eq h vs'
  unfold SlsAppMem at hm; rw [heq] at hm; exact sep_cast hm (by ac_rfl)

private theorem slsApp_arrLens {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h slsApplyArrs vs) :
    vs.walk_vals.length = 2 * h.max_vars.toNat ∧
    vs.phases.length = h.max_vars.toNat ∧
    vs.phases_target.length = h.max_vars.toNat ∧
    vs.phases_best.length = h.max_vars.toNat :=
  ⟨hlen .walk_vals (by decide), hlen .phases (by decide),
   hlen .phases_target (by decide), hlen .phases_best (by decide)⟩

private theorem sls_call_rd32 {Γ : Env} (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    {hp memBase off : BitVec 64} {h : FullHdr} {wv ph pt pb : List (BitVec 8)}
    {w : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64]}
    {k : Tup Val [i32] → Expr Val Cont rt}
    (hm : SlsAppMem hp h wv ph pt pb memBase w R m)
    (hargs : vals args = (memBase, off, ()) := by rfl)
    (hoff : off.toNat + 4 ≤ w.length) (hlen : w.length < 2 ^ 64)
    (hk : wp Γ Q X (k (rdU32At w off.toNat, ())) m) :
    wp Γ Q X (Expr.call "vg_rd32" args k) m := by
  refine wp_call_of_spec _ _ (hargs ▸ hRd32 (memBase, off, ()) m _ X
    ⟨w, SlsAppWs.At h (slsAppWsOf wv ph pt pb) ⋆ Eq (h.At hp) ⋆ R,
     hoff, hlen, by unfold SlsAppMem at hm; unfold wasmMemBytes; exact sep_cast hm (by ac_rfl), hk⟩)

private theorem sls_call_rd8 {Γ : Env} (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    {hp memBase off : BitVec 64} {h : FullHdr} {wv ph pt pb : List (BitVec 8)}
    {w : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64]}
    {k : Tup Val [i32] → Expr Val Cont rt}
    (hm : SlsAppMem hp h wv ph pt pb memBase w R m)
    (hargs : vals args = (memBase, off, ()) := by rfl)
    (hoff : off.toNat + 1 ≤ w.length) (hlen : w.length < 2 ^ 64)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 w off.toNat).toNat, ())) m) :
    wp Γ Q X (Expr.call "vg_rd8" args k) m := by
  refine wp_call_of_spec _ _ (hargs ▸ hRd8 (memBase, off, ()) m _ X
    ⟨w, SlsAppWs.At h (slsAppWsOf wv ph pt pb) ⋆ Eq (h.At hp) ⋆ R,
     hoff, hlen, by unfold SlsAppMem at hm; unfold wasmMemBytes; exact sep_cast hm (by ac_rfl), hk⟩)

private theorem slsAppMem_unfold_arrays {hp : BitVec 64} {h : FullHdr}
    {wv ph pt pb : List (BitVec 8)} {memBase : BitVec 64} {w : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} :
    SlsAppMem hp h wv ph pt pb memBase w R m ↔
    (array (t := i8) h.walk_vals wv ⋆ array (t := i8) h.phases ph ⋆
      array (t := i8) h.phases_target pt ⋆ array (t := i8) h.phases_best pb ⋆
      Eq (h.At hp) ⋆ bytes memBase w ⋆ R) m := by
  have heq : SlsAppWs.At h (slsAppWsOf wv ph pt pb) =
      (array (t := i8) h.walk_vals wv ⋆ array (t := i8) h.phases ph ⋆
        array (t := i8) h.phases_target pt ⋆ array (t := i8) h.phases_best pb) := by
    simp [SlsAppWs.At, Ws.At, SlsAppWs.lens, SetLens.toStateLens, SlsAppWs.Tag.all,
      Ws.sepL, SlsAppWs.pred, SlsAppWs.get, sep_emp]
    ac_rfl
  unfold SlsAppMem; rw [heq]
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

public theorem vibesat_sls_apply_vso1_wp (Γ : Env)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec) :
    ∀ a m Q X, slsApplyVso1Spec a m Q X →
      Func.wp Γ vibesat_sls_apply_vso1_body a m Q X := by
  rintro ⟨hp, memBase, memBytes, outOff, ⟨⟩⟩ m Q X
    ⟨h, vs, wmem, R, hb, hlen, hwlen, hmb_lt, hm_raw, hQ⟩
  have hm0 : SlsAppMem hp h vs.walk_vals vs.phases vs.phases_target vs.phases_best
      memBase wmem R m := slsAppMem_of_arrSet hm_raw
  clear hm_raw
  obtain ⟨hwv_len, hph_len, hpt_len, hpb_len⟩ := slsApp_arrLens hlen
  have hret1_init : Q (1#64, ()) m :=
    hQ 1#64 vs.walk_vals vs.phases vs.phases_target vs.phases_best m (Or.inl rfl)
      rfl rfl rfl rfl (slsAppMem_to_arrSet hm0)
  unfold Func.wp vibesat_sls_apply_vso1_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret1_init
    · ftactic => exact hret1_init
    · ftactic => exact hret1_init
    · ftactic => exact hret1_init
    · ftactic => exact hret1_init
    · ftactic =>
      have hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat := by
        have : ¬ h.max_vars.toNat < h.cur_vars.toNat := (by assumption); omega
      have hoff_le : outOff.toNat ≤ memBytes.toNat := by
        have : ¬ memBytes.toNat < outOff.toNat := (by assumption); omega
      have hoff_16 : outOff.toNat + 16 ≤ memBytes.toNat := by
        have hnot : ¬ (2 ^ 64 - outOff.toNat + memBytes.toNat) % 2 ^ 64 <
            BitVec.toNat (16 : BitVec 64) := by assumption
        have h16 : BitVec.toNat (16 : BitVec 64) = 16 := rfl
        rw [h16] at hnot
        have h1 : 2 ^ 64 - outOff.toNat + memBytes.toNat =
            (memBytes.toNat - outOff.toNat) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hnot; omega
      refine sls_call_rd32 hRd32 hm0 (off := outOff) rfl (by omega) (by omega) ?_
      sym => fsteps_nogrp; ftactic =>
      have h4 : (outOff + 4#64).toNat = outOff.toNat + 4 := by bv_omega
      refine sls_call_rd32 hRd32 hm0 (off := outOff + 4#64) rfl (by omega) (by omega) ?_
      sym => fsteps_nogrp; ftactic =>
      have h8 : (outOff + 8#64).toNat = outOff.toNat + 8 := by bv_omega
      refine sls_call_rd32 hRd32 hm0 (off := outOff + 8#64) rfl (by omega) (by omega) ?_
      sym =>
        fsteps_nogrp
        · ftactic => exact hret1_init
        · ftactic => exact hret1_init
        · ftactic => exact hret1_init
        · ftactic =>
          have hoff_cv : outOff.toNat + 16 + h.cur_vars.toNat ≤ memBytes.toNat := by
            have hnot : ¬ (2 ^ 64 - BitVec.toNat (16 : BitVec 64) +
                (2 ^ 64 - outOff.toNat + memBytes.toNat)) % 2 ^ 64 < h.cur_vars.toNat := by
              assumption
            have h16 : BitVec.toNat (16 : BitVec 64) = 16 := rfl
            rw [h16] at hnot
            have h1 : 2 ^ 64 - 16 + (2 ^ 64 - outOff.toNat + memBytes.toNat) =
                (memBytes.toNat - outOff.toNat - 16) + 2 ^ 64 * 2 := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hnot; omega
          refine wp_while_state (ts := [i64]) (fun v : BitVec 64 => (v, ()))
            (fun v => h.cur_vars.toNat - v.toNat)
            (fun v m1 => ∃ wv1 ph1 pt1 pb1,
              wv1.length = vs.walk_vals.length ∧ ph1.length = vs.phases.length ∧
              pt1.length = vs.phases_target.length ∧ pb1.length = vs.phases_best.length ∧
              v.toNat ≤ h.cur_vars.toNat ∧
              SlsAppMem hp h wv1 ph1 pt1 pb1 memBase wmem R m1) ?_ ?_
          · intro Jv hJv; sym => fsteps_nogrp; ftactic =>
            exact ⟨vs.walk_vals, vs.phases, vs.phases_target, vs.phases_best,
              rfl, rfl, rfl, rfl, Nat.zero_le _, hm0⟩
          · rintro Jv v m1 ⟨wv1, ph1, pt1, pb1, hwv1, hph1, hpt1, hpb1, hv_le, hm1⟩ hJv
            rw [Blocks.get]; sym =>
              fsteps_nogrp
              · ftactic =>
                have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
                have hoff_v : (outOff + 16#64 + v).toNat + 1 ≤ wmem.length := by
                  rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                refine sls_call_rd8 hRd8 hm1 (off := outOff + 16#64 + v) rfl hoff_v (by omega) ?_
                have hv_ph : v.toNat < ph1.length := by omega
                have hv_pt : v.toNat < pt1.length := by omega
                have hv_pb : v.toNat < pb1.length := by omega
                have h2v : (v <<< 1#64).toNat = 2 * v.toNat := bv64_shl1_toNat v (by omega)
                have h2v_lt : 2 * v.toNat < wv1.length := by omega
                have h2v1_lt : 2 * v.toNat + 1 < wv1.length := by omega
                have hv1 : (v + 1#64).toNat = v.toNat + 1 := by bv_omega
                refine wp_join_state (ts := [i32]) (fun p : BitVec 32 => (p, ()))
                  (fun _ mp => m1 = mp) ?_ ?_
                · rintro _ p mp rfl
                  rw [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state (ts := [i32]) (fun np : BitVec 32 => (np, ()))
                    (fun _ mnp => m1 = mnp) ?_ ?_
                  · rintro _ np mnp rfl
                    rw [Blocks.get]
                    have hm1_arr := slsAppMem_unfold_arrays.mp hm1
                    clear hm1
                    sym =>
                      fsteps_nogrp
                      · ftactic => bv_omega
                      · ftactic =>
                        refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, by bv_omega,
                          slsAppMem_unfold_arrays.mpr (by framecalc)⟩ <;> omega
                  · intro Jnp hJnp; sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rfl
                · intro Jp hJp
                  refine wp_join0 (fun m0 => m1 = m0) ?_ ?_
                  · rintro _ m0 rfl; rw [Blocks.get]; sym => fsteps_nogrp; ftactic => rfl
                  · intro Jp0 hJp0; sym =>
                      fsteps_nogrp
                      · ftactic => rfl
                      · ftactic => rfl
                      · ftactic => rfl
              · ftactic =>
                refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
                  (fun r mr => (r = 1#64 ∨ r = 10#64) ∧ m1 = mr) ?_ ?_
                · rintro _ r mr ⟨hr, rfl⟩
                  rw [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                  exact hQ r wv1 ph1 pt1 pb1 m1 hr hwv1 hph1 hpt1 hpb1 (slsAppMem_to_arrSet hm1)
                · intro Jr hJr; sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨Or.inr rfl, rfl⟩
                    · ftactic => exact ⟨Or.inl rfl, rfl⟩

/-! ## 3. `vibesat_sls_wasm_fuel` & `vibesat_sls_wasm` WP Proofs -/

private theorem slsExportArrs_subset_searchArrs : slsExportArrs ⊆ searchArrs := by decide
private theorem slsExportArrs_nodup : slsExportArrs.Nodup := by decide
private theorem slsApplyArrs_subset_searchArrs : slsApplyArrs ⊆ searchArrs := by decide
private theorem slsApplyArrs_nodup : slsApplyArrs.Nodup := by decide

private theorem searchMem_carve_sub (sub : List ArrayFieldTag) (hsub : sub ⊆ searchArrs)
    (hnd : sub.Nodup) {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (SearchMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (searchArrs.filter (· ∉ sub)) vs ⋆
        swpSchedRegion h ⋆ R)) m := by
  unfold SearchMem at hm
  rw [ArrSet.carve sub hsub searchArrs_nodup hnd] at hm
  exact sep_cast hm (by ac_rfl)

private theorem searchMem_merge_sub (sub : List ArrayFieldTag) (hsub : sub ⊆ searchArrs)
    (hnd : sub.Nodup) {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs vs' : ArrVals}
    (heq : ∀ a ∈ searchArrs.filter (· ∉ sub), vs'.get a = vs.get a)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (searchArrs.filter (· ∉ sub)) vs ⋆
        swpSchedRegion h ⋆ R)) m) :
    (SearchMem hp h ext vs' ⋆ R) m := by
  have hfilt : ArrSet h (searchArrs.filter (· ∉ sub)) vs' =
      ArrSet h (searchArrs.filter (· ∉ sub)) vs := ArrSet.congr_vals heq
  unfold SearchMem
  rw [ArrSet.carve sub hsub searchArrs_nodup hnd, hfilt]
  exact sep_cast hm (by ac_rfl)

private theorem searchSparseInv_set_walk_vals {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {wv' : List (BitVec 8)} (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h (vs.set .walk_vals wv') := by
  rcases hsp with ⟨F_cur, hw⟩
  exact ⟨F_cur, { hw with witness := { hw.witness with } }⟩

private theorem searchSparseInv_set_phases {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {ph' : List (BitVec 8)} (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h (vs.set .phases ph') := by
  rcases hsp with ⟨F_cur, hw⟩
  exact ⟨F_cur, { hw with witness := { hw.witness with } }⟩

private theorem searchSparseInv_set_phases_target {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {pt' : List (BitVec 8)} (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h (vs.set .phases_target pt') := by
  rcases hsp with ⟨F_cur, hw⟩
  exact ⟨F_cur, { hw with witness := { hw.witness with } }⟩

private theorem searchSparseInv_set_phases_best {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {pb' : List (BitVec 8)} (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h (vs.set .phases_best pb') := by
  rcases hsp with ⟨F_cur, hw⟩
  exact ⟨F_cur, { hw with witness := { hw.witness with } }⟩

private theorem searchSparseInv_set_slsApply {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {wv' ph' pt' pb' : List (BitVec 8)} (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h
      ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set
        .phases_best pb') :=
  searchSparseInv_set_phases_best
    (searchSparseInv_set_phases_target
      (searchSparseInv_set_phases
        (searchSparseInv_set_walk_vals hsp)))

private theorem arrLensOk_set_one {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (t : ArrayFieldTag) (xs : List (Val t.elemTy))
    (hlen : ArrLensOk h as vs) (hxs : xs.length = (vs.get t).length) :
    ArrLensOk h as (vs.set t xs) := by
  intro a ha
  by_cases hat : a = t
  · subst hat; simpa only [ArrVals.get_set_self, hxs] using hlen a ha
  · simpa only [ArrVals.get_set_ne vs hat xs] using hlen a ha

private theorem arrLensOk_set_slsApply {h : FullHdr} {vs : ArrVals}
    {wv' ph' pt' pb' : List (BitVec 8)}
    (hlen : ArrLensOk h searchArrs vs)
    (hwv : wv'.length = vs.walk_vals.length)
    (hph : ph'.length = vs.phases.length)
    (hpt : pt'.length = vs.phases_target.length)
    (hpb : pb'.length = vs.phases_best.length) :
    ArrLensOk h searchArrs
      ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set .phases_best pb') :=
  arrLensOk_set_one .phases_best pb'
    (arrLensOk_set_one .phases_target pt'
      (arrLensOk_set_one .phases ph'
        (arrLensOk_set_one .walk_vals wv' hlen hwv) hph) hpt) hpb

private theorem slsApply_preserves_other (vs : ArrVals) (wv' ph' pt' pb' : List (BitVec 8)) :
    ∀ a ∈ searchArrs.filter (· ∉ slsApplyArrs),
      ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set
        .phases_best pb').get a = vs.get a := by
  intro a ha
  cases a <;> simp [slsApplyArrs, ArrVals.get, ArrVals.set] at ha ⊢ <;> rfl

private theorem sls_call_export_phase {Γ : Env}
    (hExp : Γ.Has "vibesat_sls_export_vsl1" slsExportVsl1Spec)
    {hp vmCtx memBase memLen memCap : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64, i64]}
    {k : Tup Val [.bool, i32, i32] → Expr Val Cont rt}
    (hb : SearchHdrBounds h) (hlen : ArrLensOk h searchArrs vs)
    (hLenLeCap : memLen.toNat ≤ memCap.toNat) (hCapLt32 : memCap.toNat < 2 ^ 32)
    (hargs : vals args = (hp, memBase, memLen, ()) := by rfl)
    (hm : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
      (SearchMem hp h ext vs ⋆ R)) m)
    (hk : ∀ (okVsl : Bool) (outOff maxFlips : BitVec 32) (m1 : Mem 64),
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
        (SearchMem hp h ext vs ⋆ R)) m1 →
      wp Γ Q X (k (okVsl, outOff, maxFlips, ())) m1) :
    wp Γ Q X (Expr.call "vibesat_sls_export_vsl1" args k) m := by
  have hm_reg : (region memBase memCap.toNat ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ SearchMem hp h ext vs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨wmem1, hwmem1, hm_b1⟩ := region_split_bytes hLenLeCap (by omega) hm_reg
  have hm_sm1 : (SearchMem hp h ext vs ⋆
      (bytes memBase wmem1 ⋆
        region (memBase + BitVec.ofNat 64 memLen.toNat) (memCap.toNat - memLen.toNat) ⋆
        cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R)) m := sep_cast hm_b1 (by ac_rfl)
  have hcarve1 := searchMem_carve_sub slsExportArrs slsExportArrs_subset_searchArrs
    slsExportArrs_nodup hm_sm1
  refine wp_call_of_spec _ _ (hargs ▸ hExp (hp, memBase, memLen, ()) m _ X
    ⟨h, vs, wmem1,
     region (memBase + BitVec.ofNat 64 memLen.toNat) (memCap.toNat - memLen.toNat) ⋆
       cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
       cell64 (vmCtx + 16#64) memCap ⋆ array64 (hp - 2304#64) ext ⋆
       ArrSet h (searchArrs.filter (· ∉ slsExportArrs)) vs ⋆ swpSchedRegion h ⋆ R,
     hb, Kissat.Proofs.Lib.arrLensOk_subset slsExportArrs_subset_searchArrs hlen,
     hwmem1, by omega, sep_cast hcarve1 (by ac_rfl), ?_⟩)
  intro okVsl outOff maxFlips wmem1' m1 hwmem1' hm1
  have hm1_sm : (SearchMem hp h ext vs ⋆
      (bytes memBase wmem1' ⋆
        region (memBase + BitVec.ofNat 64 memLen.toNat) (memCap.toNat - memLen.toNat) ⋆
        cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R)) m1 :=
    searchMem_merge_sub slsExportArrs slsExportArrs_subset_searchArrs slsExportArrs_nodup
      (fun _ _ => rfl) (sep_cast hm1 (by ac_rfl))
  have hm1_reg := bytes_merge_region hwmem1' hLenLeCap (by omega)
    (sep_cast hm1_sm (by ac_rfl) : (bytes memBase wmem1' ⋆
      region (memBase + BitVec.ofNat 64 memLen.toNat) (memCap.toNat - memLen.toNat) ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ (SearchMem hp h ext vs ⋆ R))) m1)
  exact hk okVsl outOff maxFlips m1 (sep_cast hm1_reg (by ac_rfl))

private theorem sls_call_apply_phase {Γ : Env}
    (hApp : Γ.Has "vibesat_sls_apply_vso1" slsApplyVso1Spec)
    {hp vmCtx memBase memLen' memCap : BitVec 64} {outOff : BitVec 32} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64, i64, i64]}
    {k : Tup Val [i64] → Expr Val Cont rt}
    (hb : SearchHdrBounds h) (hlen : ArrLensOk h searchArrs vs)
    (hLenLeCap' : memLen'.toNat ≤ memCap.toNat) (hCapLt32 : memCap.toNat < 2 ^ 32)
    (hargs : vals args = (hp, memBase, memLen', BitVec.setWidth 64 outOff, ()) := by rfl)
    (hm2 : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
      (SearchMem hp h ext vs ⋆ R)) m2)
    (hk : ∀ (r : BitVec 64) (wv' ph' pt' pb' : List (BitVec 8)) (m3 : Mem 64),
      (r = 1#64 ∨ r = 10#64) →
      wv'.length = vs.walk_vals.length → ph'.length = vs.phases.length →
      pt'.length = vs.phases_target.length → pb'.length = vs.phases_best.length →
      let vs' := ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set
        .phases_best pb')
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
        (SearchMem hp h ext vs' ⋆ R)) m3 →
      wp Γ Q X (k (r, ())) m3) :
    wp Γ Q X (Expr.call "vibesat_sls_apply_vso1" args k) m2 := by
  have hm2_reg : (region memBase memCap.toNat ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ SearchMem hp h ext vs ⋆ R)) m2 :=
    sep_cast hm2 (by ac_rfl)
  obtain ⟨wmem2, hwmem2, hm_b2⟩ := region_split_bytes hLenLeCap' (by omega) hm2_reg
  have hm_sm2 : (SearchMem hp h ext vs ⋆
      (bytes memBase wmem2 ⋆
        region (memBase + BitVec.ofNat 64 memLen'.toNat) (memCap.toNat - memLen'.toNat) ⋆
        cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R)) m2 := sep_cast hm_b2 (by ac_rfl)
  have hcarve2 := searchMem_carve_sub slsApplyArrs slsApplyArrs_subset_searchArrs
    slsApplyArrs_nodup hm_sm2
  refine wp_call_of_spec _ _
    (hargs ▸ hApp (hp, memBase, memLen', BitVec.setWidth 64 outOff, ()) m2 _ X
      ⟨h, vs, wmem2,
       region (memBase + BitVec.ofNat 64 memLen'.toNat) (memCap.toNat - memLen'.toNat) ⋆
         cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
         cell64 (vmCtx + 16#64) memCap ⋆ array64 (hp - 2304#64) ext ⋆
         ArrSet h (searchArrs.filter (· ∉ slsApplyArrs)) vs ⋆ swpSchedRegion h ⋆ R,
       hb, Kissat.Proofs.Lib.arrLensOk_subset slsApplyArrs_subset_searchArrs hlen,
       hwmem2, by omega, sep_cast hcarve2 (by ac_rfl), ?_⟩)
  intro r wv' ph' pt' pb' m3 hr hwv' hph' hpt' hpb' vs' hm3
  have hpres := slsApply_preserves_other vs wv' ph' pt' pb'
  have hm3_sm : (SearchMem hp h ext vs' ⋆
      (bytes memBase wmem2 ⋆
        region (memBase + BitVec.ofNat 64 memLen'.toNat) (memCap.toNat - memLen'.toNat) ⋆
        cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R)) m3 :=
    searchMem_merge_sub slsApplyArrs slsApplyArrs_subset_searchArrs
      slsApplyArrs_nodup hpres (sep_cast hm3 (by ac_rfl))
  have hm3_reg := bytes_merge_region hwmem2 hLenLeCap' (by omega)
    (sep_cast hm3_sm (by ac_rfl) : (bytes memBase wmem2 ⋆
      region (memBase + BitVec.ofNat 64 memLen'.toNat) (memCap.toNat - memLen'.toNat) ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ (SearchMem hp h ext vs' ⋆ R))) m3)
  exact hk r wv' ph' pt' pb' m3 hr hwv' hph' hpt' hpb' (sep_cast hm3_reg (by ac_rfl))

public theorem vibesat_sls_wasm_fuel_wp (Γ : Env)
    (hExp : Γ.Has "vibesat_sls_export_vsl1" slsExportVsl1Spec)
    (hWasm : Γ.Has "vibesat_wasm_sls" vibesatSlsExternSpec)
    (hApp : Γ.Has "vibesat_sls_apply_vso1" slsApplyVso1Spec) :
    ∀ a m Q X, slsWasmFuelSpec a m Q X →
      Func.wp Γ vibesat_sls_wasm_fuel_body a m Q X := by
  rintro ⟨hp, vmCtx, wasmFuel, ⟨⟩⟩ m Q X
    ⟨F0, h, ext, vs, memBase, memLen, memCap, R, hm6, hb, hlen, hsp, hvmBnd, hm, hQ⟩
  have hret1_init : Q (1#64, ()) m :=
    hQ 1#64 vs memLen m (Or.inl rfl) hlen hsp (Nat.le_refl _) (fun hnz => (hvmBnd hnz).1) hm
  by_cases hvm_eq : vmCtx = 0#64
  · subst hvm_eq; unfold Func.wp vibesat_sls_wasm_fuel_body
    sym => fsteps_nogrp; ftactic => exact hret1_init
  · obtain ⟨hLenLeCap, hCapLt32⟩ := hvmBnd hvm_eq
    have hm_hdr : (Eq (h.At hp) ⋆ (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h searchArrs vs ⋆ swpSchedRegion h ⋆ R))) m := by
      unfold SearchMem wasmOptFrame WasmVmCellMem at hm
      simp only [hvm_eq, ↓reduceIte] at hm; exact sep_cast hm (by ac_rfl)
    clear hm
    have hret1_vm : ∀ (memLen' : BitVec 64) (m' : Mem 64),
        memLen.toNat ≤ memLen'.toNat → memLen'.toNat ≤ memCap.toNat →
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
          (SearchMem hp h ext vs ⋆ R)) m' →
        Q (1#64, ()) m' := fun memLen' m' hle hcap hFr =>
      hQ 1#64 vs memLen' m' (Or.inl rfl) hlen hsp hle (fun _ => hcap) (by
        unfold wasmOptFrame WasmVmCellMem; simp only [hvm_eq, ↓reduceIte]
        exact sep_cast hFr (by ac_rfl))
    unfold Func.wp vibesat_sls_wasm_fuel_body
    sym =>
      fsteps_nogrp
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic =>
        have hm_vm : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
            cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
            (SearchMem hp h ext vs ⋆ R)) m := by
          unfold SearchMem; exact sep_cast hm_hdr (by ac_rfl)
        clear hm_hdr
        refine sls_call_export_phase hExp hb hlen hLenLeCap hCapLt32 rfl hm_vm
          fun okVsl outOff maxFlips m1 hm1_vm => ?_
        clear hm_vm
        sym =>
          fsteps_nogrp
          · ftactic =>
            refine wp_call_of_spec _ _
              (hWasm (vmCtx, wasmFuel, 16384#32, outOff, maxFlips, ()) m1 _ X
                ⟨memBase, memLen, memCap, fun mx => (SearchMem hp h ext vs ⋆ R) mx,
                 ⟨hLenLeCap, hm1_vm⟩, ?_⟩)
            rintro ⟨wSt, _wRem, wLen, ⟨⟩⟩ m2 ⟨_hTrap, _hCyc, memLen', hLenLe', hWmem2⟩
            clear hm1_vm
            unfold WasmMemInv at hWmem2; simp only [ite_true] at hWmem2
            rcases hWmem2 with ⟨hLenLeCap', hm2_vm⟩
            change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
              cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
              (SearchMem hp h ext vs ⋆ R)) m2 at hm2_vm
            sym =>
              fsteps_nogrp
              · ftactic => exact hret1_vm memLen' m2 hLenLe' hLenLeCap' hm2_vm
              · ftactic => exact hret1_vm memLen' m2 hLenLe' hLenLeCap' hm2_vm
              · ftactic =>
                refine sls_call_apply_phase hApp hb hlen hLenLeCap' hCapLt32 rfl hm2_vm
                  fun r wv' ph' pt' pb' m3 hr hwv' hph' hpt' hpb' hm3_vm => ?_
                sym => fsteps_nogrp; ftactic =>
                exact hQ r _ memLen' m3 hr
                  (arrLensOk_set_slsApply hlen hwv' hph' hpt' hpb')
                  (searchSparseInv_set_slsApply hsp) hLenLe' (fun _ => hLenLeCap')
                  (by unfold wasmOptFrame WasmVmCellMem; simp only [hvm_eq, ↓reduceIte]
                      exact sep_cast hm3_vm (by ac_rfl))
          · ftactic => exact hret1_vm memLen m1 (Nat.le_refl _) hLenLeCap hm1_vm

public theorem vibesat_sls_wasm_wp (Γ : Env)
    (hFuel : Γ.Has "vibesat_sls_wasm_fuel" slsWasmFuelSpec) :
    ∀ a m Q X, slsWasmSpec a m Q X →
      Func.wp Γ vibesat_sls_wasm_body a m Q X := by
  rintro ⟨hp, vmCtx, ⟨⟩⟩ m Q X hPre
  unfold Func.wp vibesat_sls_wasm_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hFuel (hp, vmCtx, 80000000#64, ()) m Q X hPre)

/-! ## 4. Assembled `TableImpl` Certificate (`Vibesat.Sls`) -/

/-- External dependency table required by `Vibesat.Sls.Src.fns` (Kissat `arena_next`,
`vg_{rd8,rd32,wr8,wr16,wr32}`, and the Wasm-SFI guest `vibesat_wasm_sls`). -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_arena_next", [i64, i32], [i32], arenaNextSpec, true⟩
  , ⟨"vg_rd8", [i64, i64], [i32], vgRd8Spec, true⟩
  , ⟨"vg_rd32", [i64, i64], [i32], vgRd32Spec, true⟩
  , ⟨"vg_wr8", [i64, i64, i32], [], vgWr8Spec, true⟩
  , ⟨"vg_wr16", [i64, i64, i32], [], vgWr16Spec, true⟩
  , ⟨"vg_wr32", [i64, i64, i32], [], vgWr32Spec, true⟩
  , ⟨"vibesat_wasm_sls", [i64, i64, i32, i32, i32], [i32, i64, i32], vibesatSlsExternSpec, true⟩ ]

public theorem specs_sigs :
    Spec.specs.map SpecEntry.sig = Src.fns.map Fn.sig := by
  decide

public theorem cert (Γ : Env) (hDeps : Γ.Sat deps) (hSelf : Γ.Sat Spec.specs) :
    TableImpl Γ Src.fns Spec.specs := by
  have hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec :=
    Env.Sat.has hDeps (by unfold deps; exact List.mem_cons_self) arenaNextSpec_xfree
  have hRd8 : Γ.Has "vg_rd8" vgRd8Spec :=
    Env.Sat.has hDeps (by unfold deps; exact .tail _ List.mem_cons_self) vgRd8Spec_xfree
  have hRd32 : Γ.Has "vg_rd32" vgRd32Spec :=
    Env.Sat.has hDeps (by unfold deps; exact .tail _ (.tail _ List.mem_cons_self)) vgRd32Spec_xfree
  have hWr8 : Γ.Has "vg_wr8" vgWr8Spec :=
    Env.Sat.has hDeps
      (by unfold deps; exact .tail _ (.tail _ (.tail _ List.mem_cons_self))) vgWr8Spec_xfree
  have hWr16 : Γ.Has "vg_wr16" vgWr16Spec :=
    Env.Sat.has hDeps
      (by unfold deps; exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      vgWr16Spec_xfree
  have hWr32 : Γ.Has "vg_wr32" vgWr32Spec :=
    Env.Sat.has hDeps
      (by unfold deps; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
      vgWr32Spec_xfree
  have hWasm : Γ.Has "vibesat_wasm_sls" vibesatSlsExternSpec :=
    Env.Sat.has hDeps
      (by unfold deps; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        List.mem_cons_self)))))) vibesatSlsExternSpec_xfree
  have hExp : Γ.Has "vibesat_sls_export_vsl1" slsExportVsl1Spec :=
    Env.Sat.has hSelf (by unfold Spec.specs; exact List.mem_cons_self) slsExportVsl1Spec_xfree
  have hApp : Γ.Has "vibesat_sls_apply_vso1" slsApplyVso1Spec :=
    Env.Sat.has hSelf (by unfold Spec.specs; exact .tail _ List.mem_cons_self)
      slsApplyVso1Spec_xfree
  have hFuel : Γ.Has "vibesat_sls_wasm_fuel" slsWasmFuelSpec :=
    Env.Sat.has hSelf (by unfold Spec.specs; exact .tail _ (.tail _ List.mem_cons_self))
      slsWasmFuelSpec_xfree
  exact ⟨⟨⟨rfl, rfl, rfl⟩, vibesat_sls_export_vsl1_wp Γ hArenaNext hWr32 hWr16 hWr8⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sls_apply_vso1_wp Γ hRd32 hRd8⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sls_wasm_fuel_wp Γ hExp hWasm hApp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sls_wasm_wp Γ hFuel⟩,
    trivial⟩

/-! ## 5. Paradigm-C Wasm-SFI Guest Bridge (`0` Guest WP Proof LOC) -/

private theorem sls_wasmFnSpec_of_eq {hasMem : Bool} {ft : WFuncTy}
    (hm : hasMem = true)
    (ht : ft = { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (ha : [i64, i64, i32, i32, i32] = wasmAbiParams ft)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (vmCtx fuel : BitVec 64) (a b c : BitVec 32) {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vibesatSlsExternSpec (vmCtx, fuel, a, b, c, ()) m Q X) :
    WasmFnSpec hasMem ft fuel.toNat
      (ha ▸ ((vmCtx, fuel, a, b, c, ()) : Tup Val [i64, i64, i32, i32, i32]))
      m (hb ▸ Q) X := by
  subst hm ht
  have ha' : ha = rfl := rfl
  have hb' : hb = rfl := rfl
  subst ha' hb'
  rcases hspec with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  exact ⟨Nat.le_refl _, memBase, memLen, memCap, R, hinv, hpost⟩

/-- Any `vibesatSlsExternSpec` call obligation embeds directly into `WasmSandboxEnv` at
`i = fuel.toNat` (`0` guest WP LOC, independent of guest internals). -/
public theorem sls_wasmSandboxEnv_satisfies_extern (wm : WModule) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_sls") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vibesatSlsExternSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat "vibesat_wasm_sls" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a, b, c, ⟨⟩⟩
  have ha : [i64, i64, i32, i32, i32] = wasmAbiParams (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiParams, hty]
  have hb : [i32, i64, i32] = wasmAbiResults (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiResults, wasmRetSig, hty]
  exact ⟨wf, hwf, ha, hb, hnm.symm, sls_wasmFnSpec_of_eq hmem hty ha hb vmCtx fuel a b c hspec⟩

/-- End-to-end Wasm-SFI soundness for the valid `CCAnr`/PAWS SLS guest (`0` guest WP LOC). -/
public theorem slsValid_semScc_satisfies_extern {wm : WModule} {mod : Module}
    (h : slsValidLoweredRes = .ok (wm, mod))
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_sls")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hsig : ("vibesat_wasm_sls", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      mod.fns.map Fn.sig)
    (Γext : Env) :
    (Env.semScc mod Γext).Has "vibesat_wasm_sls" vibesatSlsExternSpec := by
  intro xs m Q X hspec
  have hsb := sls_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hspec
  have hle := slsValid_decodeNormalizeAndLowerWasm_semScc h Γext xs.2.1.toNat
  exact hle "vibesat_wasm_sls" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X ⟨hsig, hsb⟩

/-- End-to-end Wasm-SFI soundness for the hostile SLS guest (`0` guest WP LOC). -/
public theorem slsHostile_semScc_satisfies_extern {wm : WModule} {mod : Module}
    (h : slsHostileLoweredRes = .ok (wm, mod))
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_sls")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hsig : ("vibesat_wasm_sls", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      mod.fns.map Fn.sig)
    (Γext : Env) :
    (Env.semScc mod Γext).Has "vibesat_wasm_sls" vibesatSlsExternSpec := by
  intro xs m Q X hspec
  have hsb := sls_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hspec
  have hle := slsHostile_decodeNormalizeAndLowerWasm_semScc h Γext xs.2.1.toNat
  exact hle "vibesat_wasm_sls" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X ⟨hsig, hsb⟩

end LeanQbe.T.Examples.Vibesat.Sls.Proofs
