/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Shared Pure Helpers for `Proofs.Compact` (`Proofs.Compact.Basic`)

Pure `BitVec` indexing, shift/width arithmetic, and slice-permutation lemmas shared across
`Proofs/Compact/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open LeanQbe.T

/-! ## 1. Pure `BitVec` Arithmetic & Indexing Bridges -/

public theorem bv64_mul4_mod4 {k : BitVec 64} (hk : k.toNat < 2 ^ 62) :
    (k * 4#64).toNat % 4 = 0 := by
  have hk' : k.toNat * 4 < 2 ^ 64 := by have : 2 ^ 62 * 4 = 2 ^ 64 := rfl; omega
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hk']
  omega

public theorem bv64_mul8_div8 {k : BitVec 64} (hk : k.toNat < 2 ^ 61) :
    (k * 8#64).toNat / 8 = k.toNat := by
  have hk' : k.toNat * 8 < 2 ^ 64 := by have : 2 ^ 61 * 8 = 2 ^ 64 := rfl; omega
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hk']
  omega

public theorem bv64_mul8_mod8 {k : BitVec 64} (hk : k.toNat < 2 ^ 61) :
    (k * 8#64).toNat % 8 = 0 := by
  have hk' : k.toNat * 8 < 2 ^ 64 := by have : 2 ^ 61 * 8 = 2 ^ 64 := rfl; omega
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hk']
  omega

/-! ## 2. Slice Permutation & In-Place Set Helpers -/

public theorem slice_set_lo_pres {α : Type} {ws ws0 : List α} {n dst : Nat} {v : α}
    (hd : dst < n) (hn : n ≤ ws.length) (hv : ∃ j, j < n ∧ some v = ws0[j]?)
    (hlen : ws.length = ws0.length)
    (hhi : ∀ k, n ≤ k → ws[k]? = ws0[k]?)
    (hlo : ∀ k, k < n → ∃ j, j < n ∧ ws[k]? = ws0[j]?) :
    (ws.set dst v).length = ws0.length ∧
    (∀ k, n ≤ k → (ws.set dst v)[k]? = ws0[k]?) ∧
    (∀ k, k < n → ∃ j, j < n ∧ (ws.set dst v)[k]? = ws0[j]?) := by
  refine ⟨List.length_set.trans hlen, fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hhi k hk
  · by_cases hkd : k = dst
    · subst hkd; rcases hv with ⟨j, hj, hvj⟩
      rw [List.getElem?_set_self (by omega)]; exact ⟨j, hj, hvj⟩
    · rw [List.getElem?_set_ne (Ne.symm hkd)]; exact hlo k hk

/-! ## 3. Additional `BitVec` & Literal-Unmapping Helpers for `Compact-B` -/

public theorem bv32_lit_pack {nv : Nat} (hnv : nv < 2 ^ 30) (ot : BitVec 32) :
    ((BitVec.ofNat 32 nv <<< 1#32) ||| (ot &&& 1#32)).toNat = 2 * nv + ot.toNat % 2 := by
  have h1 : (BitVec.ofNat 32 nv <<< 1#32).toNat = 2 * nv := by grind
  have h2 : (ot &&& 1#32).toNat = ot.toNat % 2 := by grind
  rw [BitVec.toNat_or, h1, h2]
  rcases Nat.mod_two_eq_zero_or_one ot.toNat with hm | hm <;> rw [hm]
  · grind
  · apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem bv32_bin_word_props {l : BitVec 32} (hl : l.toNat < 0x7FFFFFFF) :
    ((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32 ≠ 0#32 ∧
    ((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 ∧
    (((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  have hm : l &&& 0x7FFFFFFF#32 = l := by grind
  have hdisj : (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 := rfl
  rw [hm]; refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := congrArg (·.getLsbD 31) h; simp at this
  · have := congrArg (· &&& 0x7FFFFFFF#32) h
    rw [BitVec.and_or_distrib_right, hm, hdisj] at this
    grind
  · rw [BitVec.and_or_distrib_right, hm, hdisj]; grind

public theorem bv32_clear_shrk_rsn (hdr : BitVec 32) (hng : (hdr &&& 0x00080000#32) = 0#32) :
    let h' := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32)
    (h' &&& 0x00800000#32) = 0#32 ∧ (h' &&& 0x00080000#32) = 0#32 :=
  ⟨(Common.bv32_clear_shrk_rsn3 hdr hng).1, (Common.bv32_clear_shrk_rsn3 hdr hng).2.1⟩

public theorem compactUnmapLit_div2 {inv : List (BitVec 32)} (l : Nat) :
    Examples.Kissat.Ref.compactUnmapLit inv l / 2 = (inv[l / 2]?.getD 0#32).toNat := by
  grind [Ref.compactUnmapLit]

public theorem compactUnmapLit_mod2 {inv : List (BitVec 32)} (l : Nat) :
    Examples.Kissat.Ref.compactUnmapLit inv l % 2 = l % 2 := by
  grind [Ref.compactUnmapLit]

public theorem compactUnmapLit_inj {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)} (h : Spec.Compact.CompactBijOk old_cv ncv vals map inv)
    {l1 l2 : Nat} (hl1 : l1 < 2 * ncv) (hl2 : l2 < 2 * ncv)
    (heq : Examples.Kissat.Ref.compactUnmapLit inv l1 =
      Examples.Kissat.Ref.compactUnmapLit inv l2) :
    l1 = l2 := by
  obtain ⟨ov1, _, _, hi1, hm1⟩ := h.inv_ok (l1 / 2) (by omega)
  obtain ⟨ov2, _, _, hi2, hm2⟩ := h.inv_ok (l2 / 2) (by omega)
  have := h.old_cv_lt; have := h.ncv_le
  grind [Ref.compactUnmapLit]

public theorem compact_watchSliceOk_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : Spec.Dense.WatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hw0 : wstk[p]? = some w0) :
    ((w0 &&& 0x80000000#32) ≠ 0#32 →
      w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (Ref.cnfOfClauses F_cur).EntailsClause
        (Ref.cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      Spec.Dense.WatchSliceOk F_cur cv al ar wstk lit (p + 1) (rem - 1)) ∧
    ((w0 &&& 0x80000000#32) = 0#32 →
      2 ≤ rem ∧ Spec.Dense.WatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2)) := by
  cases h with
  | empty => omega
  | @bin _ _ w1 hp hfl hne hlt hent htail =>
    rw [hw0] at hp; cases hp
    exact ⟨fun _ => ⟨hne, hlt, hent, htail⟩, fun hz => absurd hz hfl⟩
  | @large _ _ w1 cref hp hp1 hfl hlt href htail =>
    rw [hw0] at hp; cases hp
    exact ⟨fun hne => absurd hfl hne, fun _ => ⟨by omega, htail⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

public theorem compactFlushArrs_nodup : compactFlushArrs.Nodup := by decide
public theorem compactArrs_nodup : compactArrs.Nodup := by decide
public theorem compactFlushArrs_subset_compactArrs : compactFlushArrs ⊆ compactArrs := by decide
public theorem compactVarsArrs_subset_compactArrs : compactVarsArrs ⊆ compactArrs := by decide

namespace CompactCfgCompat

public theorem refl (h : FullHdr) : CompactCfgCompat h h :=
  ⟨rfl, Nat.le_refl _, Or.inl ⟨rfl, rfl⟩⟩

public theorem of_cfgEq {h h' : FullHdr} (hc : h.CfgEq h') : CompactCfgCompat h h' := by
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hc
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hc
  refine ⟨?_, by rw [hmv]; exact Nat.le_refl _, Or.inl ⟨hmv, hbva⟩⟩
  rw [← hmv, ← hbva]
  exact hc

public theorem max_vars_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.max_vars = h.max_vars :=
  congrArg FullHdrCfg.max_vars hc.cfg_eq

public theorem arena_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.arena = h.arena :=
  congrArg FullHdrCfg.arena hc.cfg_eq

public theorem swpSchedRegion_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    swpSchedRegion h' = swpSchedRegion h :=
  swpSchedRegion_congr hc.arena_eq hc.max_vars_eq

public theorem min_depth_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.min_depth = h.min_depth :=
  congrArg FullHdrCfg.min_depth hc.cfg_eq

public theorem arena_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.arena_cap = h.arena_cap :=
  congrArg FullHdrCfg.arena_cap hc.cfg_eq

public theorem wcap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.wcap = h.wcap :=
  congrArg FullHdrCfg.wcap hc.cfg_eq

public theorem delayed_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.delayed_cap = h.delayed_cap :=
  congrArg FullHdrCfg.delayed_cap hc.cfg_eq

public theorem red_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') : h'.red_cap = h.red_cap :=
  congrArg FullHdrCfg.red_cap hc.cfg_eq

public theorem extend_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.extend_cap = h.extend_cap :=
  congrArg FullHdrCfg.extend_cap hc.cfg_eq

public theorem scratch_cap_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') :
    h'.scratch_cap = h.scratch_cap :=
  congrArg FullHdrCfg.scratch_cap hc.cfg_eq

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : CompactCfgCompat h₁ h₂) (h₂₃ : CompactCfgCompat h₂ h₃) :
    CompactCfgCompat h₁ h₃ := by
  have hcfg : { h₃.cfg with mv := h₁.d.mv, bva_cap := h₁.bva_cap } = h₁.cfg := by
    have h1 := congrArg (fun c : FullHdrCfg => { c with mv := h₁.d.mv, bva_cap := h₁.bva_cap })
      h₂₃.cfg_eq
    simpa only using h1.trans h₁₂.cfg_eq
  refine ⟨hcfg, Nat.le_trans h₂₃.mv_le h₁₂.mv_le, ?_⟩
  rcases h₂₃.bva_upd with ⟨hm23, hb23⟩ | hsum23
  · rcases h₁₂.bva_upd with ⟨hm12, hb12⟩ | hsum12
    · exact Or.inl ⟨hm23.trans hm12, hb23.trans hb12⟩
    · exact Or.inr (by rw [hm23, hb23]; exact hsum12)
  · exact Or.inr (by rw [hsum23, h₁₂.max_vars_eq])

public theorem expectedArrLen_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') (a : ArrayFieldTag) :
    expectedArrLen h' a = expectedArrLen h a := by
  let h0 : FullHdr := { h' with d := { h'.d with mv := h.d.mv }, bva_cap := h.bva_cap }
  have hpe : expectedArrLen h0 a = expectedArrLen h' a := by cases a <;> rfl
  exact hpe.symm.trans (expectedArrLen_congr_hdr hc.cfg_eq a)

public theorem ptr_eq {h h' : FullHdr} (hc : CompactCfgCompat h h') (a : ArrayFieldTag) :
    ArrayFieldTag.ptr h' a = ArrayFieldTag.ptr h a := by
  let h0 : FullHdr := { h' with d := { h'.d with mv := h.d.mv }, bva_cap := h.bva_cap }
  have hc0 : h.CfgEq h0 := hc.cfg_eq
  have hp0 : ArrayFieldTag.ptr h0 a = ArrayFieldTag.ptr h a := ArrayFieldTag.ptr_congr_hdr hc0 a
  have hpe : ArrayFieldTag.ptr h0 a = ArrayFieldTag.ptr h' a := by cases a <;> rfl
  exact hpe.symm.trans hp0

public theorem arrSet_congr {h h' : FullHdr} (hc : CompactCfgCompat h h')
    {as : List ArrayFieldTag} {vs : ArrVals} :
    ArrSet h as vs = ArrSet h' as vs := by
  unfold ArrSet
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [arrAtom_eq_array, hc.ptr_eq a]

end CompactCfgCompat

namespace CompactHdrFrame

public theorem refl (h : FullHdr) : CompactHdrFrame h h :=
  ⟨CompactCfgCompat.refl h, rfl, rfl, rfl, rfl, rfl⟩

public theorem of_dense {h h' : FullHdr} (hf : DenseHdrFrame h h') : CompactHdrFrame h h' :=
  ⟨CompactCfgCompat.of_cfgEq hf.cfg, hf.tmp_len, hf.min_clr_len, hf.delayed_len,
   hf.d_cur, hf.d_val⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : CompactHdrFrame h₁ h₂) (h₂₃ : CompactHdrFrame h₂ h₃) : CompactHdrFrame h₁ h₃ :=
  ⟨h₁₂.compat.trans h₂₃.compat, h₂₃.tmp_len.trans h₁₂.tmp_len,
   h₂₃.min_clr_len.trans h₁₂.min_clr_len, h₂₃.delayed_len.trans h₁₂.delayed_len,
   h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val⟩

end CompactHdrFrame

public theorem compactVarsUpdHdr_compat {h : FullHdr}
    {ncv tgt_asg bst_asg n_unass qsi' : BitVec 64}
    (hncv : ncv.toNat ≤ h.max_vars.toNat) :
    CompactCfgCompat h (compactVarsUpdHdr h ncv tgt_asg bst_asg n_unass qsi') := by
  unfold compactVarsUpdHdr
  dsimp only
  by_cases hlt : ncv.toNat < h.d.mv.toNat
  · simp only [hlt, ↓reduceIte]
    refine ⟨rfl, Nat.le_of_lt hlt, Or.inr ?_⟩
    change ncv.toNat + (h.max_vars - ncv).toNat = h.max_vars.toNat
    have hsub : (h.max_vars - ncv).toNat = h.max_vars.toNat - ncv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hncv)]
    omega
  · simp only [hlt, ↓reduceIte]
    exact ⟨rfl, Nat.le_refl _, Or.inl ⟨rfl, rfl⟩⟩

end LeanQbe.T.Examples.Kissat.Spec.Compact
