/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Proofs1
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.AC.Proofs2`: Direct FrameCalc WP proofs for `ac_scan_hyps`, `ac_build_framed`,
`ac_check_mode0`, and `ac_step_mode1`

Verifies (`<= std3`, `0` sorry) the mid-level procedures of `ac_module`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Pure & Direct `i32`-Array WP Helpers -/

private theorem getElem_eq_idx2 {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by
  subst h; rfl

private theorem scanHypsRel_bounds {ps : List (BitVec 32)} (hpsLt : ps.length < 4294967296)
    {pos0 posEnd : Nat} {offsL : List (BitVec 32)}
    (hscan : ScanHypsRel ps pos0 posEnd offsL) :
    ∀ k (hk : k < offsL.length),
      ∃ hl : offsL[k].toNat < ps.length,
        ∃ hr : offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat < ps.length,
          offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat + 1 +
            ps[offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat].toNat ≤ ps.length := by
  induction hscan with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | @snoc pos offs0 _ hl hr hend ih =>
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hkLt : k < offs0.length
    · rw [List.getElem_append_left hkLt]; exact ih k hkLt
    · have hke : k = offs0.length := eq_of_lt_succ_not_lt hk hkLt
      subst hke
      have hget : (offs0 ++ [BitVec.ofNat 32 pos])[offs0.length] = BitVec.ofNat 32 pos := by
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      have hbv : (BitVec.ofNat 32 pos).toNat = pos := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl hpsLt)]
      simp only [hget, hbv]; exact ⟨hl, hr, hend⟩

public theorem ptr_b_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + cap * 4#64 = work + BitVec.ofNat 64 (4 * cap.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; rw [Nat.mul_comm]

public theorem ptr_tmp_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + 2#64 * cap * 4#64 = work + BitVec.ofNat 64 (8 * cap.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mul_right_comm]

public theorem ptr_offs_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + 3#64 * cap * 4#64 = work + BitVec.ofNat 64 (12 * cap.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mul_right_comm]

private theorem bv64_eq1_of_ne0 {r : BitVec 64} (h01 : r = 0#64 ∨ r = 1#64) (hne : r ≠ 0#64) :
    r = 1#64 := h01.resolve_left hne
private theorem bv64_setWidth32_eq (x : BitVec 64) :
    x.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem lt64_add_u32 {a : Nat} (ha : a < 2 ^ 60) (b : BitVec 32) : a + b.toNat < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add ha b.isLt) (by decide)

private theorem bv64_add_u32_toNat (a : BitVec 64) (b : BitVec 32) (ha : a.toNat < 2 ^ 60) :
    (a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, setWidth64_toNat_32, Nat.mod_eq_of_lt (lt64_add_u32 ha b)]

private theorem bv64_add1_u32_toNat (a : BitVec 64) (b : BitVec 32) (ha : a.toNat < 2 ^ 59) :
    (a + 1 + BitVec.setWidth 64 b).toNat = a.toNat + 1 + b.toNat := by
  have h1 : (a + 1).toNat = a.toNat + 1 :=
    bv64_add1_toNat a (Nat.lt_trans (Nat.succ_lt_succ ha) (by decide))
  have ha1 : a.toNat + 1 < 2 ^ 60 := Nat.lt_trans (Nat.succ_lt_succ ha) (by decide)
  rw [BitVec.toNat_add, h1, setWidth64_toNat_32, Nat.mod_eq_of_lt (lt64_add_u32 ha1 b)]

private theorem bv64_add_c_toNat (a : BitVec 64) (c : Nat) (ha : a.toNat < 2 ^ 60)
    (hc : c < 2 ^ 32) : (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have hc64 : (BitVec.ofNat 64 c).toNat = c :=
    Common.toNat_ofNat_lt64 (Nat.lt_trans hc (by decide))
  rw [BitVec.toNat_add, hc64, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add ha hc) (by decide))]

private theorem addr_mul4 (p x : BitVec 64) {n : Nat} (hx : x.toNat = n) :
    p + x * 4 = p + BitVec.ofNat 64 (4 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hx, show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mul_comm]

private theorem addr_mul4_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 4 = p + BitVec.ofNat 64 (4 * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_mul_mod, Nat.mul_comm]

private theorem wp_load32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 32 → Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_array i32_bytes_le_pow64 heq hi hm hk

private theorem wp_store32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {v : Arg Val i32} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (4 * i)) (hi : i < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array i32_bytes_le_pow64 heq hi hm hk

private theorem nat_sub_bv64_step {k n : Nat} {bv : BitVec 64}
    (hlt : k < n) (hbv : bv.toNat = k) (h60 : k < 2 ^ 60) :
    n - (bv + 1).toNat < n - k := by
  have h1 : (bv + 1).toNat = k + 1 :=
    hbv ▸ bv64_add1_toNat bv (hbv ▸ Nat.lt_trans (Nat.succ_lt_succ h60) (by decide))
  rw [h1]; exact Nat.sub_lt_sub_left hlt (Nat.lt_succ_self k)

/-! ## 2. `ac_scan_hyps` & `ac_build_framed` WP Proofs -/

private def scanHypsInv (prob offs nHyps pos : BitVec 64) (ps os : List (BitVec 32))
    (R : Mem 64 → Prop) (posCur k : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ os' : List (BitVec 32), os'.length = os.length ∧ k.toNat ≤ nHyps.toNat ∧
    ScanHypsRel ps pos.toNat posCur.toNat (os'.take k.toNat) ∧
    (array (t := i32) prob ps ⋆ array (t := i32) offs os' ⋆ R) ml

/-- `ac_scan_hyps` satisfies `scanHypsSpec`. -/
public theorem ac_scan_hyps_wp (Γ : Env) :
    ∀ xs m Q X, scanHypsSpec xs m Q X → Func.wp Γ ac_scan_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, pos, nHyps, offs, cap, ⟨⟩⟩ mem Q X
    ⟨ps, os, R, hm, hpwords, hcap, hpsLt, hosLt, hQ⟩
  have hfail : ∀ os' m', os'.length = os.length →
      (array (t := i32) prob ps ⋆ array (t := i32) offs os' ⋆ R) m' → Q (0#64, ()) m' :=
    fun os' m' hol hml => hQ 0#64 os' m' hol (Or.inl rfl) hml (fun h => absurd h (by decide))
  unfold Func.wp ac_scan_hyps_body
  fguard_ok (hfail os mem rfl hm) => hnCap0
  have hnCap : nHyps.toNat ≤ os.length := hcap ▸ hnCap0
  clear hcap hnCap0
  refine wp_loop_inv (ts := [i64, i64])
    (fun x ml => scanHypsInv prob offs nHyps pos ps os R x.1 x.2.1 ml)
    (fun x _ => nHyps.toNat - x.2.1.toNat) (fun J hJ => ?_) (fun J x ml hi ih => ?_)
  · fsteps_straight; exact hJ _ mem ⟨os, rfl, Nat.zero_le _, ScanHypsRel.nil, hm⟩
  · rcases x with ⟨posCur, k, ⟨⟩⟩; dsimp only at hi ih
    rcases hi with ⟨os', hol, hkLe, hscan, hml⟩; clear hm
    dsimp only [Blocks.get_here]
    fguard_split hkLt hkGe
    · fguard_ok (hfail os' ml hol hml) => hposLt0
      have hposNat : posCur.toNat < ps.length := hpwords ▸ hposLt0
      have hpos59 : posCur.toNat < 2 ^ 59 := Nat.lt_trans (Nat.lt_trans hposNat hpsLt) (by decide)
      fsteps_straight
      refine wp_load32 (addr_mul4 prob posCur rfl) hposNat (sep2_1 hml) ?_
      have hposR : (posCur + 1 + BitVec.setWidth 64 ps[posCur.toNat]).toNat =
          posCur.toNat + 1 + ps[posCur.toNat].toNat := bv64_add1_u32_toNat posCur _ hpos59
      fguard_ok (hfail os' ml hol hml) => _
      fguard_ok (hfail os' ml hol hml) => hposRLt0
      have hrNat : posCur.toNat + 1 + ps[posCur.toNat].toNat < ps.length :=
        hpwords ▸ hposR ▸ hposRLt0
      have hr59 : (posCur + 1 + BitVec.setWidth 64 ps[posCur.toNat]).toNat < 2 ^ 59 :=
        hposR ▸ Nat.lt_trans (Nat.lt_trans hrNat hpsLt) (by decide)
      fsteps_straight
      refine wp_load32 (addr_mul4 prob _ hposR) hrNat (sep2_1 hml) ?_
      have hposEnd : (posCur + 1 + BitVec.setWidth 64 ps[posCur.toNat] + 1 +
          BitVec.setWidth 64 ps[posCur.toNat + 1 + ps[posCur.toNat].toNat]).toNat =
          posCur.toNat + 1 + ps[posCur.toNat].toNat + 1 +
            ps[posCur.toNat + 1 + ps[posCur.toNat].toNat].toNat := by
        rw [bv64_add1_u32_toNat _ _ hr59, hposR]
      fguard_ok (hfail os' ml hol hml) => _
      fguard_ok (hfail os' ml hol hml) => hendLe0
      have hendNat : posCur.toNat + 1 + ps[posCur.toNat].toNat + 1 +
          ps[posCur.toNat + 1 + ps[posCur.toNat].toNat].toNat ≤ ps.length :=
        hpwords ▸ hposEnd ▸ hendLe0
      have hkLtOs : k.toNat < os'.length := hol.symm ▸ Nat.lt_of_lt_of_le hkLt hnCap
      have hk60 : k.toNat < 2 ^ 60 :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hkLt hnCap) (Nat.le_of_lt hosLt)
      have hk1 : (k + 1).toNat = k.toNat + 1 :=
        bv64_add1_toNat k (Nat.lt_trans (Nat.succ_lt_succ hk60) (by decide))
      fsteps_straight
      refine wp_store32 (addr_mul4 offs k rfl) hkLtOs (sep2_2 hml) fun m1 hm1 => ?_
      fsteps_straight
      refine ih _ m1 (nat_sub_bv64_step hkLt rfl hk60)
        ⟨_, len_set hol, hk1 ▸ hkLt, ?_, sep2_2_back hm1⟩
      dsimp only [Arg.val]
      rw [hk1, take_set_succ _ _ _ hkLtOs, bv64_setWidth32_eq, hposEnd]
      exact ScanHypsRel.snoc hscan hposNat hrNat hendNat
    · fsteps_straight
      have hkEq : k.toNat = nHyps.toNat := Nat.le_antisymm hkLe hkGe
      exact hQ 1#64 os' ml hol (Or.inr rfl) hml (fun _ => ⟨hnCap, posCur.toNat, hkEq ▸ hscan⟩)

private def framedPreInv (prob cert cpos out : BitVec 64) (ps cs os : List (BitVec 32))
    (R : Mem 64 → Prop) (preLen : Nat) (i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ os1 : List (BitVec 32), os1.length = os.length ∧ i.toNat ≤ preLen ∧
    os1.take i.toNat = slice32 cs (cpos.toNat + 4) i.toNat ∧
    (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) out os1 ⋆ R) ml

private def framedSufInv (prob cert cpos out w : BitVec 64) (ps cs os patVars : List (BitVec 32))
    (R : Mem 64 → Prop) (preLen sufLen : Nat) (j : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ os3 : List (BitVec 32), os3.length = os.length ∧ j.toNat ≤ sufLen ∧
    os3.take (w.toNat + j.toNat) =
      slice32 cs (cpos.toNat + 4) preLen ++ patVars ++
        slice32 cs (cpos.toNat + 4 + preLen) j.toNat ∧
    (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) out os3 ⋆ R) ml

/-- `ac_build_framed` satisfies `buildFramedSpec`. -/
public theorem ac_build_framed_wp (Γ : Env)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec) :
    ∀ xs m Q X, buildFramedSpec xs m Q X → Func.wp Γ ac_build_framed_body xs m Q X := by
  rintro ⟨prob, patPos, cert, cpos, out, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, os, R, hm, hpatLt, hpatEndD, hc3, hcEndD, hcap, hfp, hfc, hfo, hQ⟩
  have hpatEnd : patPos.toNat + 1 + ps[patPos.toNat].toNat ≤ ps.length := by
    rwa [getD_eq_getElem ps patPos.toNat 0#32 hpatLt] at hpatEndD
  have hc2Lt : cpos.toNat + 2 < cs.length := Nat.lt_of_succ_lt hc3
  have hcEnd :
      cpos.toNat + 4 + cs[cpos.toNat + 2].toNat + cs[cpos.toNat + 3].toNat ≤ cs.length := by
    rwa [getD_eq_getElem cs (cpos.toNat + 2) 0#32 hc2Lt,
      getD_eq_getElem cs (cpos.toNat + 3) 0#32 hc3] at hcEndD
  have hcpos60 : cpos.toNat < 2 ^ 60 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hc3) hfc
  have hcap60 : cap.toNat < 2 ^ 60 := hcap ▸ hfo
  have hc2Eq := bv64_add_c_toNat cpos 2 hcpos60 (by decide)
  have hc3Eq := bv64_add_c_toNat cpos 3 hcpos60 (by decide)
  unfold Func.wp ac_build_framed_body
  fsteps_straight
  refine wp_load32 (addr_mul4 cert _ hc2Eq) hc2Lt (sep3_2 hm) ?_
  fsteps_straight
  refine wp_load32 (addr_mul4 cert _ hc3Eq) hc3 (sep3_2 hm) ?_
  let preLen := cs[cpos.toNat + 2].toNat
  let sufLen := cs[cpos.toNat + 3].toNat
  fguard_ok (hQ _ os mem rfl hm fun h => absurd rfl h) => hpreLe0
  have hpreCap : preLen ≤ cap.toNat := by
    dsimp only [preLen]; rw [← setWidth64_toNat_32]; exact hpreLe0
  refine wp_loop_inv (ts := [i64])
    (fun x ml1 => framedPreInv prob cert cpos out ps cs os R preLen x.1 ml1)
    (fun x _ => preLen - x.1.toNat) (fun J1 hJ1 => ?_) (fun J1 x ml1 hi1 ih1 => ?_)
  · fsteps_straight
    exact hJ1 _ mem ⟨os, rfl, Nat.zero_le _, by
      change os.take 0 = slice32 cs (cpos.toNat + 4) 0
      simp only [List.take_zero, slice32_zero], hm⟩
  · rcases x with ⟨i, ⟨⟩⟩; dsimp only at hi1 ih1
    rcases hi1 with ⟨os1, hol1, hile1, htk1, hml1⟩; clear hm
    dsimp only [Blocks.get_here]
    fguard_split hiLt0 hiGe0
    · have hiLt : i.toNat < preLen := by rwa [setWidth64_toNat_32] at hiLt0
      have hiLtOs : i.toNat < os1.length := hol1.symm ▸ hcap ▸ Nat.lt_of_lt_of_le hiLt hpreCap
      have hc4iLt : cpos.toNat + 4 + i.toNat < cs.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt _) (le_of_add_le_left hcEnd)
      have hc4Eq : (cpos + 4).toNat = cpos.toNat + 4 := bv64_add_c_toNat cpos 4 hcpos60 (by decide)
      have hc4iEq : (cpos + 4 + i).toNat = cpos.toNat + 4 + i.toNat := by
        rw [BitVec.toNat_add, hc4Eq,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hc4iLt hfc) (by decide))]
      have hi60 : i.toNat < 2 ^ 60 :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hiLt hpreCap) (Nat.le_of_lt hcap60)
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        bv64_add1_toNat i (Nat.lt_trans (Nat.succ_lt_succ hi60) (by decide))
      fsteps_straight
      refine wp_load32 (addr_mul4 cert _ hc4iEq) hc4iLt (sep3_2 hml1) ?_
      refine wp_store32 (addr_mul4 out i rfl) hiLtOs (sep3_3 hml1) fun m1 hm1 => ?_
      fsteps_straight
      refine ih1 _ m1 (nat_sub_bv64_step hiLt rfl hi60)
        ⟨_, len_set hol1, hi1 ▸ hiLt, ?_, sep3_3_back hm1⟩
      dsimp only [Arg.val]
      rw [hi1, take_set_succ _ _ _ hiLtOs, htk1, slice32_snoc _ _ _ hc4iLt]
    · have hiEq : i.toNat = preLen :=
        Nat.le_antisymm hile1 (by rwa [setWidth64_toNat_32] at hiGe0)
      have htk1Pre : os1.take preLen = slice32 cs (cpos.toNat + 4) preLen := hiEq ▸ htk1
      clear ih1 hile1 hiGe0 htk1 hiEq
      fsteps_straight
      refine wp_load32 (addr_mul4 prob patPos rfl) hpatLt (sep3_1 hml1) ?_
      fsteps_straight
      have hpat1 : (patPos + 1).toNat = patPos.toNat + 1 :=
        bv64_add1_toNat patPos
          (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hpatLt hfp)) (by decide))
      refine call_step hFlat ⟨ps, os1, array (t := i32) cert cs ⋆ R, by fperm hml1,
        by dsimp only [vals, Tup.map, Arg.val]; rw [hpat1, setWidth64_toNat_32]; exact hpatEnd,
        by dsimp only [vals, Tup.map, Arg.val]; rw [setWidth64_toNat_32]; exact hpreCap,
        hol1.symm ▸ hcap.symm ▸ Nat.le_refl _, hfp, hol1.symm ▸ hfo, ?_⟩
      intro w os2 ml2 hol2 hm2 hwRes
      dsimp only [vals, Tup.map, Arg.val] at hm2 hwRes
      have hos2L : os2.length = os.length := hol2.trans hol1
      have hml2 : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
          array (t := i32) out os2 ⋆ R) ml2 := by fperm hm2
      clear hml1 hm2
      fguard_ok (hQ _ os2 ml2 hos2L hml2 fun h => absurd rfl h) => hwNe
      obtain ⟨patVars, hwGt, hwLe, hflatRun, hos2Tk⟩ := hwRes hwNe
      rw [setWidth64_toNat_32] at hwGt hos2Tk
      rw [hpat1, setWidth64_toNat_32] at hflatRun
      have hcapSub : (cap - w).toNat = cap.toNat - w.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr hwLe)
      fguard_ok (hQ _ os2 ml2 hos2L hml2 fun h => absurd rfl h) => hsufLe0
      have hsufCap : sufLen ≤ cap.toNat - w.toNat := by
        dsimp only [sufLen]; rwa [setWidth64_toNat_32, hcapSub] at hsufLe0
      have hos2Tk' : os2.take w.toNat = slice32 cs (cpos.toNat + 4) preLen ++ patVars := by
        rw [hos2Tk, htk1Pre]
      refine wp_loop_inv (ts := [i64])
        (fun x ml3 => framedSufInv prob cert cpos out w ps cs os patVars R preLen sufLen x.1 ml3)
        (fun x _ => sufLen - x.1.toNat) (fun J2 hJ2 => ?_) (fun J2 x ml3 hi2 ih2 => ?_)
      · fsteps_straight
        exact hJ2 _ ml2 ⟨os2, hos2L, Nat.zero_le _, by
          change os2.take w.toNat = slice32 cs (cpos.toNat + 4) preLen ++ patVars ++ []
          rw [List.append_nil, hos2Tk'], hml2⟩
      · rcases x with ⟨j, ⟨⟩⟩; dsimp only at hi2 ih2
        rcases hi2 with ⟨os3, hol3, hjle, htk3, hml3⟩; clear hml2
        dsimp only [Blocks.get_here]
        fguard_split hjLt0 hjGe0
        · have hjLt : j.toNat < sufLen := by rwa [setWidth64_toNat_32] at hjLt0
          have hwjLtCap : w.toNat + j.toNat < cap.toNat :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hjLt hsufCap) w.toNat)
              (Nat.le_of_eq (Nat.add_sub_of_le hwLe))
          have hltOs : w.toNat + j.toNat < os3.length := hol3.symm ▸ hcap ▸ hwjLtCap
          have hltCs : cpos.toNat + 4 + preLen + j.toNat < cs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hcEnd
          have hwjEq : (w + j).toNat = w.toNat + j.toNat :=
            bv64_add_toNat w j (Nat.lt_trans (Nat.lt_trans hwjLtCap hcap60) (by decide))
          have hc4pre : (cpos + 4 + BitVec.setWidth 64 cs[cpos.toNat + 2]).toNat =
              cpos.toNat + 4 + preLen := by
            have hc4Eq : (cpos + 4).toNat = cpos.toNat + 4 :=
              bv64_add_c_toNat cpos 4 hcpos60 (by decide)
            have hc4Le : cpos.toNat + 4 < 2 ^ 60 :=
              Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (le_of_add_le_left hcEnd)) hfc
            rw [BitVec.toNat_add, hc4Eq, setWidth64_toNat_32,
              Nat.mod_eq_of_lt (lt64_add_u32 hc4Le _)]
          have hc4prej : (cpos + 4 + BitVec.setWidth 64 cs[cpos.toNat + 2] + j).toNat =
              cpos.toNat + 4 + preLen + j.toNat := by
            rw [BitVec.toNat_add, hc4pre,
              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hltCs hfc) (by decide))]
          have hj60 : j.toNat < 2 ^ 60 :=
            Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans hwjLtCap hcap60)
          have hj1 : (j + 1).toNat = j.toNat + 1 :=
            bv64_add1_toNat j (Nat.lt_trans (Nat.succ_lt_succ hj60) (by decide))
          fsteps_straight
          refine wp_load32 (addr_mul4 cert _ hc4prej) hltCs (sep3_2 hml3) ?_
          refine wp_store32 (addr_mul4 out _ hwjEq) hltOs (sep3_3 hml3) fun m3 hm3 => ?_
          fsteps_straight
          refine ih2 _ m3 (nat_sub_bv64_step hjLt rfl hj60)
            ⟨_, len_set hol3, hj1 ▸ hjLt, ?_, sep3_3_back hm3⟩
          dsimp only [Arg.val]
          rw [hj1, ← Nat.add_assoc, take_set_succ _ _ _ hltOs, htk3,
            slice32_snoc _ _ _ hltCs, List.append_assoc]
        · have hjEq : j.toNat = sufLen :=
            Nat.le_antisymm hjle (by rwa [setWidth64_toNat_32] at hjGe0)
          fsteps_straight
          refine hQ _ os3 ml3 hol3 hml3 fun _ => ?_
          have hwsuf : (w + BitVec.setWidth 64 cs[cpos.toNat + 3]).toNat = w.toNat + sufLen :=
            bv64_add_u32_toNat w _ (Nat.lt_of_le_of_lt hwLe hcap60)
          have hwsufLe : w.toNat + sufLen ≤ cap.toNat := Nat.le_trans
            (Nat.add_le_add_left hsufCap w.toNat) (Nat.le_of_eq (Nat.add_sub_of_le hwLe))
          have hw1 : 1 ≤ w.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hwGt
          refine ⟨patVars, hwsuf.symm ▸ Nat.le_trans hw1 (Nat.le_add_right _ _),
            hwsuf.symm ▸ hwsufLe, ⟨hpatLt, hpatEnd, hflatRun⟩, ?_⟩
          rw [hwsuf, getD_eq_getElem cs (cpos.toNat + 2) 0#32 hc2Lt,
            getD_eq_getElem cs (cpos.toNat + 3) 0#32 hc3]
          rw [hjEq] at htk3; exact htk3

/-! ## 3. `ac_check_mode0` & `ac_step_mode1` WP Proofs -/

private theorem ac_mode0_fail {Q : Post [i64]} {prob work cap : BitVec 64}
    {ps s3 a' b' t' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hcapLt : cap.toNat < 2 ^ 58)
    (hQ : ∀ (r : BitVec 64) (s0' s1' s2' s3' : List (BitVec 32)) (mem' : Mem 64),
      s0'.length = cap.toNat → s1'.length = cap.toNat →
      s2'.length = cap.toNat → s3'.length = cap.toNat →
      (r = 0#64 ∨ r = 1#64) →
      (array (t := i32) prob ps ⋆ array (t := i32) work s0' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) s1' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) s2' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3' ⋆ R) mem' →
      (r = 1#64 → AcMode0Valid ps) → Q (r, ()) mem')
    (ha : a'.length = cap.toNat) (hb : b'.length = cap.toNat)
    (ht : t'.length = cap.toNat) (hs3 : s3.length = cap.toNat)
    (hm' : (array (t := i32) prob ps ⋆ array (t := i32) work a' ⋆
      array (t := i32) (work + cap * 4#64) b' ⋆ array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) s3 ⋆ R) m') :
    Q (0#64, ()) m' := by
  rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm'
  exact hQ 0#64 a' b' t' s3 m' ha hb ht hs3 (Or.inl rfl) hm' (fun h => absurd h (by decide))

/-- `ac_check_mode0` satisfies `mode0Spec`. -/
public theorem ac_check_mode0_wp (Γ : Env)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec)
    (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, mode0Spec xs m Q X → Func.wp Γ ac_check_mode0_body xs m Q X := by
  rintro ⟨prob, pwords, flags, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, s0, s1, s2, s3, R, hm, hpwords, hps5, hpsLt, hs0, hs1, hs2, hs3, hcapLt,
      hp0, hp1, hp2, hp3, hQ⟩
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
    ← ptr_offs_eq work cap hcapLt] at hm
  have hps60 : ps.length < 2 ^ 60 := nat_lt_pow60_of_lt32 hpsLt
  have hcap60 : cap.toNat < 2 ^ 60 := Nat.lt_trans hcapLt (by decide)
  have h4lt : 4 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  unfold Func.wp ac_check_mode0_body
  fsteps_straight
  refine wp_load32 (addr_mul4_imm prob 4) h4lt (sep5_1 hm) ?_
  fguard_ok (ac_mode0_fail hcapLt hQ hs0 hs1 hs2 hs3 hm) => _
  have hrhsPos : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4]).toNat = 5 + ps[4].toNat :=
    bv64_add_u32_toNat 5#64 ps[4] (by decide)
  fguard_ok (ac_mode0_fail hcapLt hQ hs0 hs1 hs2 hs3 hm) => hrhsLt0
  have hposR : 5 + ps[4].toNat < ps.length := hpwords ▸ hrhsPos ▸ hrhsLt0
  fsteps_straight
  refine wp_load32 (addr_mul4 prob _ hrhsPos) hposR (sep5_1 hm) ?_
  fguard_ok (ac_mode0_fail hcapLt hQ hs0 hs1 hs2 hs3 hm) => _
  have hp1Pos : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4] + 1).toNat = 5 + ps[4].toNat + 1 := by
    rw [bv64_add1_toNat _ (hrhsPos ▸ Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hposR hps60))
      (by decide)), hrhsPos]
  have hendEq : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4] + (1 : BitVec 64) +
      BitVec.setWidth 64 ps[5 + ps[4].toNat]).toNat =
      5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat := by
    rw [bv64_add1_u32_toNat _ _ (hrhsPos ▸ Nat.lt_trans (Nat.lt_trans hposR hpsLt) (by decide)),
      hrhsPos]
  fguard_ok (ac_mode0_fail hcapLt hQ hs0 hs1 hs2 hs3 hm) => hendLe0
  have hendB : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length :=
    hpwords ▸ hendEq ▸ hendLe0
  fsteps_straight
  refine call_step hFlat ⟨ps, s0,
    array (t := i32) (work + cap * 4#64) s1 ⋆ array (t := i32) (work + 2#64 * cap * 4#64) s2 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) s3 ⋆ R, by fperm hm,
    by dsimp only [vals, Tup.map, Arg.val]; rw [setWidth64_toNat_32]; exact Nat.le_of_lt hposR,
    Nat.zero_le _, hs0 ▸ Nat.le_refl _, hps60, hs0 ▸ hcap60, ?_⟩
  intro na a1 ml1 ha1 hm1 hnaRes
  dsimp only [vals, Tup.map, Arg.val] at hm1 hnaRes
  have ha1L : a1.length = cap.toNat := ha1.trans hs0
  fguard_ok (ac_mode0_fail hcapLt hQ ha1L hs1 hs2 hs3 (by fperm hm1)) => hnaNe
  obtain ⟨va, hnaGt, hnaLe, hflA, ha1Tk⟩ := hnaRes hnaNe
  fsteps_straight
  refine call_step hFlat ⟨ps, s1,
    array (t := i32) work a1 ⋆ array (t := i32) (work + 2#64 * cap * 4#64) s2 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) s3 ⋆ R, by fperm hm1,
    by dsimp only [vals, Tup.map, Arg.val]; rw [hp1Pos, setWidth64_toNat_32]; exact hendB,
    Nat.zero_le _, hs1 ▸ Nat.le_refl _, hps60, hs1 ▸ hcap60, ?_⟩
  intro nb b1 ml2 hb1 hm2 hnbRes
  dsimp only [vals, Tup.map, Arg.val] at hm2 hnbRes
  change (array (t := i32) prob ps ⋆ array (t := i32) (work + cap * 4#64) b1 ⋆ _) ml2 at hm2
  have hb1L : b1.length = cap.toNat := hb1.trans hs1
  fguard_ok (ac_mode0_fail hcapLt hQ ha1L hb1L hs2 hs3 (by fperm hm2)) => hnbNe
  obtain ⟨vb, hnbGt, hnbLe, hflB, hb1Tk⟩ := hnbRes hnbNe
  fsteps_straight
  refine call_step hNorm ⟨a1, s2,
    array (t := i32) prob ps ⋆ array (t := i32) (work + cap * 4#64) b1 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) s3 ⋆ R, by fperm hm2,
    hnaGt, ha1L ▸ hnaLe, hs2 ▸ hnaLe, ha1L ▸ hcap60, hs2 ▸ hcap60, ?_⟩
  intro na2 a2 t1 ml3 ha2 ht1 _ hna2Le hnA hm3
  dsimp only [vals, Tup.map, Arg.val] at hnA hm3
  change (array (t := i32) work a2 ⋆ array (t := i32) (work + 2#64 * cap * 4#64) t1 ⋆ _) ml3 at hm3
  have ha2L : a2.length = cap.toNat := ha2.trans ha1L
  have ht1L : t1.length = cap.toNat := ht1.trans hs2
  fsteps_straight
  refine call_step hNorm ⟨b1, t1,
    array (t := i32) prob ps ⋆ array (t := i32) work a2 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) s3 ⋆ R,
    by
      change (array (t := i32) (work + cap * 4#64) b1 ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) t1 ⋆ _) ml3
      fperm hm3,
    hnbGt, hb1L ▸ hnbLe, ht1L ▸ hnbLe, hb1L ▸ hcap60, ht1L ▸ hcap60, ?_⟩
  intro nb2 b2 t2 ml4 hb2 ht2 _ hnb2Le hnB hm4
  dsimp only [vals, Tup.map, Arg.val] at hnB hm4
  change (array (t := i32) (work + cap * 4#64) b2 ⋆
    array (t := i32) (work + 2#64 * cap * 4#64) t2 ⋆ _) ml4 at hm4
  have hb2L : b2.length = cap.toNat := hb2.trans hb1L
  have ht2L : t2.length = cap.toNat := ht2.trans ht1L
  fsteps_straight
  refine call_step hSeqEq ⟨a2, b2,
    array (t := i32) prob ps ⋆ array (t := i32) (work + 2#64 * cap * 4#64) t2 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) s3 ⋆ R, by fperm hm4,
    ha2L ▸ Nat.le_trans hna2Le hnaLe, hb2L ▸ Nat.le_trans hnb2Le hnbLe,
    ha2L ▸ hcap60, hb2L ▸ hcap60, ?_⟩
  intro rEq hr01 hrEq
  dsimp only [vals, Tup.map, Arg.val] at hrEq
  fsteps_straight
  have hmFinal : (array (t := i32) prob ps ⋆ array (t := i32) work a2 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) b2 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) t2 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3 ⋆ R) ml4 := by
    rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt, ← ptr_offs_eq work cap hcapLt]
    fperm hm4
  refine hQ rEq a2 b2 t2 s3 ml4 ha2L hb2L ht2L hs3 hr01 hmFinal fun hr1 => ?_
  have hflA' : ExprFlattensAt ps 4 va := by
    refine ⟨h4lt, Nat.le_of_lt hposR, ?_⟩
    rwa [setWidth64_toNat_32] at hflA
  have hflB' : ExprFlattensAt ps (5 + ps[4].toNat) vb := by
    refine ⟨hposR, hendB, ?_⟩
    rwa [hp1Pos, setWidth64_toNat_32] at hflB
  change a1.take na.toNat = va at ha1Tk; change b1.take nb.toNat = vb at hb1Tk
  exact ⟨hps5, by rw [hp0]; rfl, by rw [hp1]; rfl, flags, va, vb, a2.take na2.toNat,
    b2.take nb2.toNat, hp2, hp3, hflA', ⟨Nat.lt_of_succ_le hps5, hflB'⟩,
    ha1Tk ▸ hnA, hb1Tk ▸ hnB, hrEq hr1⟩

/-- `ac_step_mode1` satisfies `stepMode1Spec`. -/
public theorem ac_step_mode1_wp (Γ : Env)
    (hBuild : Γ.Has "ac_build_framed" buildFramedSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec) (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, stepMode1Spec xs m Q X → Func.wp Γ ac_step_mode1_body xs m Q X := by
  rintro ⟨prob, cert, cpos, work, cap, curLen, ⟨⟩⟩ mem Q X
    ⟨ps, cs, curL, candL, tmpL, offsL, startPos, endPos, R, hm,
      hps5, hpsLt, hcsLt, hcurL, hcandL, htmpL, hoffsL, hcapLt,
      hcurGe, hcurLe, hnHypsLe, hscanRel, hcpos3, hcEndD, hQ⟩
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
    ← ptr_offs_eq work cap hcapLt] at hm
  have h2lt : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  have h3lt : 3 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  have hps2Get := getD_eq_getElem ps 2 0#32 h2lt
  have hps3Get := getD_eq_getElem ps 3 0#32 h3lt
  rw [hps3Get] at hnHypsLe hscanRel
  have hscanBounds := scanHypsRel_bounds hpsLt hscanRel
  have hps60 := nat_lt_pow60_of_lt32 hpsLt
  have hcs60 : cs.length < 2 ^ 60 := Nat.lt_trans hcsLt (by decide)
  have hcap60 : cap.toNat < 2 ^ 60 := Nat.lt_trans hcapLt (by decide)
  have hcposLt : cpos.toNat < cs.length := Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hcpos3
  have hcpos1Lt : cpos.toNat + 1 < cs.length :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hcpos3
  have hcpos1Eq : (cpos + 1).toNat = cpos.toNat + 1 :=
    bv64_add1_toNat cpos (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hcposLt hcs60)) (by decide))
  have herr : ∀ a' b' t' m', a'.length = cap.toNat → b'.length = cap.toNat → t'.length = cap.toNat →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work a' ⋆
        array (t := i32) (work + cap * 4#64) b' ⋆ array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R) m' → Q (0#64, ()) m' := by
    intro a' b' t' m' ha hb ht hm'
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm'
    exact hQ 0#64 a' b' t' m' ha hb ht hm' (fun h => absurd rfl h)
  clear hscanRel hcurGe startPos endPos
  unfold Func.wp ac_step_mode1_body
  fsteps_straight
  refine wp_load32 (addr_mul4_imm prob 2) h2lt (by fperm hm) ?_
  fsteps_straight
  refine wp_load32 (addr_mul4_imm prob 3) h3lt (by fperm hm) ?_
  fsteps_straight
  refine wp_load32 (addr_mul4 cert cpos rfl) hcposLt (by fperm hm) ?_
  fsteps_straight
  refine wp_load32 (addr_mul4 cert _ hcpos1Eq) hcpos1Lt (by fperm hm) ?_
  fguard_ok (herr curL candL tmpL mem hcurL hcandL htmpL hm) => hhypLt0
  fguard_ok (herr curL candL tmpL mem hcurL hcandL htmpL hm) => hdirLe0
  have hhypNat : cs[cpos.toNat].toNat < ps[3].toNat := by
    rwa [setWidth64_toNat_32, setWidth64_toNat_32] at hhypLt0
  let hypIdx := cs[cpos.toNat].toNat
  have hhypTk : hypIdx < (offsL.take ps[3].toNat).length := by
    rw [List.length_take_of_le hnHypsLe]; exact hhypNat
  obtain ⟨hlTk, hrTk, hendTk⟩ := hscanBounds hypIdx hhypTk
  have hhypOffs : hypIdx < offsL.length := Nat.lt_of_lt_of_le hhypNat hnHypsLe
  have htkElem : (offsL.take ps[3].toNat)[hypIdx] = offsL[hypIdx]'hhypOffs := List.getElem_take
  simp only [htkElem] at hlTk hrTk hendTk
  fsteps_straight
  refine wp_load32 (addr_mul4 _ _ (setWidth64_toNat_32 _)) hhypOffs (by fperm hm) ?_
  fsteps_straight
  refine wp_load32 (addr_mul4 prob _ (setWidth64_toNat_32 _)) hlTk (by fperm hm) ?_
  let lPos := (offsL[hypIdx]'hhypOffs).toNat
  let rPos := lPos + 1 + ps[lPos].toNat
  let pat0 : BitVec 64 := BitVec.setWidth 64 (offsL[hypIdx]'hhypOffs)
  let pat1 : BitVec 64 := pat0 + 1 + BitVec.setWidth 64 (ps[lPos]'hlTk)
  have hpat0Nat : pat0.toNat = lPos := setWidth64_toNat_32 _
  have hpat1Nat : pat1.toNat = rPos := bv64_add1_u32_toNat _ _
    (hpat0Nat ▸ Nat.lt_trans (Nat.lt_trans hlTk hpsLt) (by decide))
  have hlEndD : pat0.toNat + 1 + (ps.getD pat0.toNat 0#32).toNat ≤ ps.length := by
    rw [hpat0Nat, getD_eq_getElem ps lPos 0#32 hlTk]; exact Nat.le_of_lt hrTk
  have hrEndD : pat1.toNat + 1 + (ps.getD pat1.toNat 0#32).toNat ≤ ps.length := by
    rw [hpat1Nat, getD_eq_getElem ps rPos 0#32 hrTk]; exact hendTk
  have hlPosEq : (offsL.take ps[3].toNat)[hypIdx].toNat = lPos := congrArg BitVec.toNat htkElem
  have hrPosEq : (offsL.take ps[3].toNat)[hypIdx].toNat + 1 +
      (ps[(offsL.take ps[3].toNat)[hypIdx].toNat]'(by rw [hlPosEq]; exact hlTk)).toNat = rPos := by
    rw [getElem_eq_idx2 ps _ hlTk hlPosEq, hlPosEq]
  let dir0 : Bool := BitVec.setWidth 64 cs[cpos.toNat + 1] == 0#64
  fsteps_straight
  fjoin_tup (fun (p : Tup Val [i64]) mJ => mem = mJ ∧
    p.1 = if dir0 then pat0 else pat1)
  · rintro ⟨patPos, ⟨⟩⟩ mJ ⟨rfl, hpatDef⟩
    fsteps_straight
    fjoin_tup (fun (p : Tup Val [i64]) mJ => mem = mJ ∧
      p.1 = if dir0 then pat1 else pat0)
    · rintro ⟨repPos, ⟨⟩⟩ mJ ⟨rfl, hrepDef⟩
      have hdirInfo : ∃ dir : Nat, dir ≤ 1 ∧
          patPos.toNat = (if dir = 0 then lPos else rPos) ∧
          repPos.toNat = (if dir = 0 then rPos else lPos) ∧
          patPos.toNat < ps.length ∧
          patPos.toNat + 1 + (ps.getD patPos.toNat 0#32).toNat ≤ ps.length ∧
          repPos.toNat < ps.length ∧
          repPos.toNat + 1 + (ps.getD repPos.toNat 0#32).toNat ≤ ps.length := by
        cases hd : dir0 <;> rw [hd] at hpatDef hrepDef <;>
          dsimp only [ite_true, ite_false] at hpatDef hrepDef
        · exact ⟨1, by decide, hpatDef ▸ hpat1Nat, hrepDef ▸ hpat0Nat,
            hpatDef ▸ hpat1Nat ▸ hrTk, hpatDef ▸ hrEndD,
            hrepDef ▸ hpat0Nat ▸ hlTk, hrepDef ▸ hlEndD⟩
        · exact ⟨0, by decide, hpatDef ▸ hpat0Nat, hrepDef ▸ hpat1Nat,
            hpatDef ▸ hpat0Nat ▸ hlTk, hpatDef ▸ hlEndD,
            hrepDef ▸ hpat1Nat ▸ hrTk, hrepDef ▸ hrEndD⟩
      rcases hdirInfo with ⟨dir, hdir, hPatEq, hRepEq, hpatLt, hpatEnd, hrepLt, hrepEnd⟩
      fsteps_straight
      refine call_step hBuild ⟨ps, cs, candL,
        array (t := i32) work curL ⋆ array (t := i32) (work + 2#64 * cap * 4#64) tmpL ⋆
          array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R, by fperm hm,
        hpatLt, hpatEnd, hcpos3, hcEndD, hcandL.symm, hps60, hcs60, hcandL ▸ hcap60, ?_⟩
      intro clen1 cand1 ml1 hcand1 hm1 hbuildPat
      dsimp only [vals, Tup.map, Arg.val] at hm1 hbuildPat
      have hcand1L := hcand1.trans hcandL
      fguard_ok (herr curL cand1 tmpL ml1 hcurL hcand1L htmpL (by fperm hm1)) => hne1
      obtain ⟨patVars, hcl1Ge, hcl1Le, hpatFlat, hcand1Tk⟩ := hbuildPat hne1
      fsteps_straight
      refine call_step hNorm ⟨cand1, tmpL,
        array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work curL ⋆
          array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R, by fperm hm1,
        hcl1Ge, hcand1L ▸ hcl1Le, htmpL ▸ hcl1Le, hcand1L ▸ hcap60, htmpL ▸ hcap60, ?_⟩
      intro clen2 cand2 tmp2 ml2 hcand2 htmp2 _ hcl2Le hcandNorm hm2
      dsimp only [vals, Tup.map, Arg.val] at hcandNorm hm2
      have hcand2L := hcand2.trans hcand1L; have htmp2L := htmp2.trans htmpL
      fsteps_straight
      refine call_step hSeqEq ⟨curL, cand2,
        array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
          array (t := i32) (work + 2#64 * cap * 4#64) tmp2 ⋆
          array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R, by fperm hm2,
        hcurL ▸ hcurLe, hcand2L ▸ Nat.le_trans hcl2Le hcl1Le, hcurL ▸ hcap60, hcand2L ▸ hcap60, ?_⟩
      intro rEq1 hrEq01 hrSeqEq
      dsimp only [vals, Tup.map, Arg.val] at hrSeqEq
      fguard_ok (herr curL cand2 tmp2 ml2 hcurL hcand2L htmp2L (by fperm hm2)) => hne0
      have hseqEq := hrSeqEq (bv64_eq1_of_ne0 hrEq01 hne0)
      fsteps_straight
      refine call_step hBuild ⟨ps, cs, curL,
        array (t := i32) (work + cap * 4#64) cand2 ⋆
          array (t := i32) (work + 2#64 * cap * 4#64) tmp2 ⋆
          array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R, by fperm hm2,
        hrepLt, hrepEnd, hcpos3, hcEndD, hcurL.symm, hps60, hcs60, hcurL ▸ hcap60, ?_⟩
      intro curNext1 cur2 ml3 hcur2 hm3 hbuildRep
      dsimp only [vals, Tup.map, Arg.val] at hm3 hbuildRep
      have hcur2L := hcur2.trans hcurL
      fguard_ok (herr cur2 cand2 tmp2 ml3 hcur2L hcand2L htmp2L (by fperm hm3)) => hne2
      obtain ⟨repVars, hcn1Ge, hcn1Le, hrepFlat, hcur2Tk⟩ := hbuildRep hne2
      fsteps_straight
      refine call_step hNorm ⟨cur2, tmp2,
        array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
          array (t := i32) (work + cap * 4#64) cand2 ⋆
          array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R, by fperm hm3,
        hcn1Ge, hcur2L ▸ hcn1Le, htmp2L ▸ hcn1Le, hcur2L ▸ hcap60, htmp2L ▸ hcap60, ?_⟩
      intro curNext2 cur3 tmp3 ml4 hcur3 htmp3 hcnGe hcnLe hnextNorm hm4
      dsimp only [vals, Tup.map, Arg.val] at hcnLe hnextNorm hm4
      fsteps_straight
      have hm4' : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
          array (t := i32) work cur3 ⋆
          array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) cand2 ⋆
          array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) tmp3 ⋆
          array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) offsL ⋆ R) ml4 := by
        rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt, ← ptr_offs_eq work cap hcapLt]
        fperm hm4
      refine hQ curNext2 cur3 cand2 tmp3 ml4 (hcur3.trans hcur2L) hcand2L (htmp3.trans htmp2L) hm4'
        fun _ => ⟨hcnGe, Nat.le_trans hcnLe hcn1Le, fun cur0 hch => ?_⟩
      rw [hps2Get, hps3Get] at hch ⊢; rw [hPatEq] at hpatFlat; rw [hRepEq] at hrepFlat
      exact ChainStepsRel.step hch hypIdx hhypTk (by rw [hlPosEq]; exact hlTk) dir hdir _
        patVars repVars _ (cand2.take clen2.toNat) (cur3.take curNext2.toNat)
        (by rw [hrPosEq, hlPosEq]; exact hpatFlat) (by rw [hrPosEq, hlPosEq]; exact hrepFlat)
        (hcand1Tk ▸ hcandNorm) hseqEq (hcur2Tk ▸ hnextNorm)
    · intro Js hJs
      fguard_split hEq hNe
      · fsteps_straight
        exact hJs (pat1, ()) mem ⟨rfl, by simp [dir0, hEq]⟩
      · fsteps_straight
        exact hJs (pat0, ()) mem ⟨rfl, by simp [dir0, hNe]⟩
  · intro Js hJs
    fguard_split hEq hNe
    · fsteps_straight
      exact hJs (pat0, ()) mem ⟨rfl, by simp [dir0, hEq]⟩
    · fsteps_straight
      exact hJs (pat1, ()) mem ⟨rfl, by simp [dir0, hNe]⟩

end LeanQbe.T.Examples.GrindCheckers.AC
