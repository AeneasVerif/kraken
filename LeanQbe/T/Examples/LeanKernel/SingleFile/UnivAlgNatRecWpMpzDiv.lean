/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 View-Preserving MPZ Division, Modulo, & GCD WPs
(`SingleFile/UnivAlgNatRecWpMpzDiv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shard proving exact `lkNatPairViewMem`
compiled C0 WPs for `lk_nat_divmod.body`, `lk_nat_div.body`, `lk_nat_mod.body`, and
`lk_nat_gcd.body` (preserving every input `LkHeapObj` header/capacity/slack verbatim, supporting
BOTH aliased `a = b` and disjoint `a ≠ b` operands!), plus direct `LkTwoZoneExtInv` +
`LkFreshMpzStep` lifts preserving strict `limbLenNat res < lkMaxMpzLimbs` unconditionally!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzDiv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.C0Grind
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridgeGcdPow
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpMpzDiv leaked arch imports: {arch.toList}"

/-! ## 1. Private Arithmetic, View, & Loop Helpers -/

private theorem wp_call_spec_md {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hhas : Γ.Has fn S)
    (hpre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := as) (bs := bs) fn args k) m :=
  wp_call_of_spec args k (hhas _ m _ X hpre)

private theorem lkNatOut_mono_md {rt : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {resVal : Nat} {p : BitVec 64} {F1 F2 : Mem 64 → Prop} {m' : Mem 64}
    (hF : ∀ m, F1 m → F2 m) (h : LkNatOut rt regs live rm resVal p F1 m') :
    LkNatOut rt regs live rm resVal p F2 m' := by
  unfold LkNatOut at h ⊢
  by_cases hsm : resVal ≤ lkMaxSmallNat
  · simp only [hsm, ↓reduceIte] at h ⊢
    rcases h with ⟨hp, regs', hgeom, hm⟩
    exact ⟨hp, regs', hgeom, by have h1 := sep_mono hF (by fperm hm : (F1 ⋆ _) m'); fperm h1⟩
  · simp only [hsm, ↓reduceIte] at h ⊢
    rcases h with ⟨hp, regs', hgeom, hm⟩ |
      ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hm⟩
    · exact Or.inl ⟨hp, regs', hgeom, by
        have h1 := sep_mono hF (by fperm hm : (F1 ⋆ _) m'); fperm h1⟩
    · exact Or.inr ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
        h13, h14, by have h1 := sep_mono hF (by fperm hm : (F1 ⋆ _) m'); fperm h1⟩

private theorem sep_or_l_md {P1 P2 Q : Mem 64 → Prop} {m : Mem 64} :
    ((fun m0 => P1 m0 ∨ P2 m0) ⋆ Q) m → (P1 ⋆ Q) m ∨ (P2 ⋆ Q) m := by
  intro h; rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1 | h2, hq⟩
  · exact Or.inl (sep_iff.mpr ⟨m1, m2, hu, hd, h1, hq⟩)
  · exact Or.inr (sep_iff.mpr ⟨m1, m2, hu, hd, h2, hq⟩)

private theorem lkNatView_scalar_props_md {o : BitVec 64} {n : Nat}
    (hwf : lkNatViewWf o n none) :
    n ≤ lkMaxSmallNat ∧ o = lkBox (BitVec.ofNat 64 n) ∧ isTaggedScalar o = true ∧
    (lkUnbox o).toNat = n := by
  obtain ⟨hle, rfl⟩ := hwf
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  exact ⟨hle, rfl, isTaggedScalar_lkBox _,
    by rw [lkBox_unbox_small _ (by rw [hbv]; exact hle), hbv]⟩

private theorem bv64_eq_one_iff_md {o : BitVec 64} {n : Nat}
    {v : Option (BitVec 32 × BitVec 64 × List (BitVec 64))} (hwf : lkNatViewWf o n v) :
    o = 1#64 ↔ n = 0 := by
  cases v with
  | none =>
    obtain ⟨hle, rfl, _, hu⟩ := lkNatView_scalar_props_md hwf
    constructor
    · intro h1; rw [h1] at hu; exact (by simpa [lkUnbox] using hu : 0 = n).symm
    · intro h0; subst h0; decide
  | some t =>
    obtain ⟨hgt, hns, _⟩ := hwf
    exact ⟨fun h1 => by rw [h1] at hns; exact Bool.noConfusion hns,
      fun h0 => by unfold lkMaxSmallNat at hgt; omega⟩

private theorem and_and_one_ne0_md {a b : BitVec 64}
    (ha : isTaggedScalar a = true) (hb : isTaggedScalar b = true) :
    ((a &&& b) &&& 1#64) ≠ 0#64 := by
  have ha1 : (a &&& 1#64) = 1#64 := by
    unfold isTaggedScalar at ha; apply BitVec.eq_of_toNat_eq
    have h1 : (a &&& 1#64).toNat ≠ 0 := fun h => by
      have : (a &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq h; simp [this] at ha
    have h2 : (a &&& 1#64).toNat = a.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have h3 : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have hb1 : (b &&& 1#64) = 1#64 := by
    unfold isTaggedScalar at hb; apply BitVec.eq_of_toNat_eq
    have h1 : (b &&& 1#64).toNat ≠ 0 := fun h => by
      have : (b &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq h; simp [this] at hb
    have h2 : (b &&& 1#64).toNat = b.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have h3 : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have hEq : ((a &&& b) &&& 1#64) = (a &&& 1#64) &&& (b &&& 1#64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp [Bool.and_assoc, Bool.and_left_comm]
  rw [hEq, ha1, hb1]; decide

private theorem and_and_one_eq0_left_md {a b : BitVec 64} (ha : isTaggedScalar a = false) :
    ((a &&& b) &&& 1#64) = 0#64 := by
  have ha0 : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp ha
  have hEq : ((a &&& b) &&& 1#64) = (a &&& 1#64) &&& b := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases (1#64 : BitVec 64).getLsbD i <;> rfl
  rw [hEq, ha0]; simp

private theorem and_and_one_eq0_right_md {a b : BitVec 64} (hb : isTaggedScalar b = false) :
    ((a &&& b) &&& 1#64) = 0#64 := by
  rw [BitVec.and_comm a b]; exact and_and_one_eq0_left_md hb

private theorem nat_gcd_mod_step_md (u v : Nat) : Nat.gcd v (u % v) = Nat.gcd u v := by
  rw [Nat.gcd_comm u v, Nat.gcd_rec v u, Nat.gcd_comm]

private theorem array64_tail_to_region_md {p : BitVec 64} {xs : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hge : xs.length * 8 ≤ cap) (hle : cap ≤ 2 ^ 64)
    (hm : (array64 p xs ⋆ region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
      R) m) : (region p cap ⋆ R) m := by
  have h := array64_shrink_prefix (k := 0) (Nat.zero_le _) hge hle hm
  simpa [array64, emp_sep] using h

private theorem log2_mono_md {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha0 : a = 0
  · subst ha0; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha0) h)

private theorem limbLenNat_mono_md {a b : Nat} (h : a ≤ b) : limbLenNat a ≤ limbLenNat b := by
  unfold limbLenNat
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hb0 : b ≠ 0 := by omega
    simp only [ha0, hb0, ↓reduceIte]
    have hlog := log2_mono_md h; omega

private theorem limbLenNat_of_liveNat_le_md {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hmpz : LkHeapMpzBoundLe H) (hn : LiveNatIn H p n) : limbLenNat n ≤ lkMaxMpzLimbs := by
  rcases hn with (⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, ho, _, hpay, _, _, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · have h1 : limbLenNat n ≤ 1 := by
      unfold limbLenNat; by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hlt : n.log2 < 64 := (Nat.log2_lt hn0).mpr (by unfold lkMaxSmallNat at hle; omega)
        omega
    unfold lkMaxMpzLimbs; omega
  · have hlen := limbLenNat_eq_of_nonzero_last hpos htop
    rw [hval] at hlen; rw [← hlen]; exact hmpz p e ma ms md ls lc ho hpay
  · cases hp

private theorem limbLenNat_of_liveNat_md {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hmpz : LkHeapMpzBoundWf H) (hn : LiveNatIn H p n) : limbLenNat n < lkMaxMpzLimbs := by
  rcases hn with (⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, ho, _, hpay, _, _, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · have h1 : limbLenNat n ≤ 1 := by
      unfold limbLenNat; by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hlt : n.log2 < 64 := (Nat.log2_lt hn0).mpr (by unfold lkMaxSmallNat at hle; omega)
        omega
    unfold lkMaxMpzLimbs; omega
  · have hlen := limbLenNat_eq_of_nonzero_last hpos htop
    rw [hval] at hlen; rw [← hlen]; exact hmpz p e ma ms md ls lc ho hpay
  · cases hp

private theorem lkNatPairView_disj_of_ne_val {a b : BitVec 64} {aVal bVal : Nat}
    {va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))} {G : Mem 64 → Prop} {m : Mem 64}
    (hwfA : lkNatViewWf a aVal va) (hwfB : lkNatViewWf b bVal vb) (hne : aVal ≠ bVal)
    (hm : (lkNatPairViewMem a b va vb ⋆ G) m) :
    ((lkNatViewMem a va ⋆ lkNatViewMem b vb) ⋆ G) m := by
  rcases sep_or_l_md hm with hAl | hDj
  · rw [sep_pure_l, sep_pure_l] at hAl; obtain ⟨rfl, rfl, _⟩ := hAl
    exfalso; cases va with
    | none =>
      have h1 := (lkNatView_scalar_props_md hwfA).2.2.2
      have h2 := (lkNatView_scalar_props_md hwfB).2.2.2; omega
    | some t =>
      have h1 := hwfA.2.2.2.2.2.2; have h2 := hwfB.2.2.2.2.2.2; omega
  · exact hDj

private theorem lk_alloc_mpz_copy_view_wp {Γ : Env}
    (hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec)
    {rt o : BitVec 64} {n : Nat} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {ms : BitVec 32} {md : BitVec 64} {ls : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : lkNatViewBoundLe o n (some (ms, md, ls)))
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatViewMem o (some (ms, md, ls)) ⋆
      F) m)
    (hQ : ∀ p m', LkNatOut rt regs live rm n p (lkNatViewMem o (some (ms, md, ls)) ⋆ F) m' →
      Q (p, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_alloc_mpz_limbs"
      (Arg.var rt, Arg.var md, Arg.var (ms.setWidth 64), ()) (fun p => .ret (Arg.var p.1, ())))
      m := by
  obtain ⟨⟨_, _, _, hsz, _, _, hval⟩, hlenMax⟩ := hwf
  have hms64 : (ms.setWidth 64).toNat = ls.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ms.isLt; omega), hsz]
  dsimp only [lkNatViewMem] at hm
  refine wp_call_spec_md hAllocLimbs ?_; dsimp only [vals, Arg.val, lkAllocMpzLimbsSpec]
  rw [ite_eq_right (by rw [hms64]; omega)]
  refine ⟨regs, live, rm, ls, cell (t := i32) (o + 12#64) ms ⋆ cell64 (o + 16#64) md ⋆ F,
    by rw [hms64]; exact Nat.le_refl _, by fperm hm, fun p m' hout => ?_⟩
  rw [hms64, List.take_length, hval] at hout; dsimp only [wp]
  exact hQ p m' (lkNatOut_mono_md (fun m0 h0 => by dsimp only [lkNatViewMem]; fperm h0) hout)

private theorem lk_divmod_tail_view_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    {rt qp rp dbPtr mdA wantMod na nb : BitVec 64}
    {regs regs2 : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {lsA bXs qXs rXs : List (BitVec 64)} {qcap rcap aVal bVal : Nat}
    {Rpair Rrest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hgeom : SameRegionsGeom regs regs2)
    (hqpNe : qp ≠ 0#64) (hqpMod : qp.toNat % 16 = 0) (hqpNone : live qp = none)
    (hrpNe : rp ≠ 0#64) (hrpMod : rp.toNat % 16 = 0) (hrpNeQp : rp ≠ qp) (hrpNone : live rp = none)
    (hnaPos : 0 < na.toNat) (hnbPos : 0 < nb.toNat)
    (hnaLen : na.toNat = lsA.length) (hnbLen : nb.toNat = bXs.length)
    (hnaMax : lsA.length ≤ lkMaxMpzLimbs) (hnbLeA : nb.toNat ≤ na.toNat)
    (hqLen : qXs.length = na.toNat) (hrLen : rXs.length = nb.toNat)
    (hqcapGe : na.toNat * 8 ≤ qcap) (hqcapLe : qcap ≤ 2 ^ 64)
    (hrcapGe : nb.toNat * 8 ≤ rcap) (hrcapLe : rcap ≤ 2 ^ 64)
    (hbTop : bXs[nb.toNat - 1]! ≠ 0#64)
    (hvalA : limbsVal lsA = aVal) (hvalB : limbsVal bXs = bVal)
    (hm : (array64 mdA lsA ⋆ array64 dbPtr bXs ⋆ array64 qp qXs ⋆ array64 rp rXs ⋆
      region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
      MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
      lkRtMetaMem rt rm ⋆ Rrest) m)
    (hCloseForQ : ∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop} {m' : Mem 64},
      rXs'.length = nb.toNat →
      (array64 mdA lsA ⋆ array64 dbPtr bXs ⋆ array64 rp rXs' ⋆ Rrest ⋆ G) m' →
      (region rp rcap ⋆ Rpair ⋆ G) m')
    (hCloseForR : ∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop} {m' : Mem 64},
      rXs'.length = nb.toNat →
      (array64 mdA lsA ⋆ array64 dbPtr bXs ⋆ array64 rp rXs' ⋆ Rrest ⋆ G) m' →
      (array64 rp rXs' ⋆ region (rp + BitVec.ofNat 64 (nb.toNat * 8)) (rcap - nb.toNat * 8) ⋆
        Rpair ⋆ G) m')
    (hQ : ∀ p m',
      LkNatOutOom rt regs live rm (if wantMod = 0#64 then aVal / bVal else aVal % bVal) p
        Rpair m' → Q (p, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
      (Arg.var mdA, Arg.var na, Arg.var dbPtr, Arg.var nb, Arg.var qp, Arg.var rp, ())
      (fun _ => .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var wantMod, Arg.imm 0#64, ()))
        (fun c => .jnz (Arg.var c.1)
          (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var rp, ())
            (fun _ => .call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
              (Arg.var rt, Arg.var qp, Arg.var na, ())
              (fun (p : Tup Val [i64]) => .ret (Arg.var p.1, ()))))
          (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var qp, ())
            (fun _ => .call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
              (Arg.var rt, Arg.var rp, Arg.var nb, ())
              (fun (p : Tup Val [i64]) => .ret (Arg.var p.1, ()))))))) m := by
  refine wp_call_spec_md hDivMod ?_; dsimp only [vals, Arg.val]
  have htkA : limbsVal (lsA.take na.toNat) = aVal := by rw [hnaLen, List.take_length, hvalA]
  have htkB : limbsVal (bXs.take nb.toNat) = bVal := by rw [hnbLen, List.take_length, hvalB]
  refine ⟨lsA, bXs, qXs, rXs,
    region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
    MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
    lkRtMetaMem rt rm ⋆ Rrest,
    hnaPos, hnbPos, by rw [hnaLen]; exact Nat.le_refl _, by rw [hnbLen]; exact Nat.le_refl _,
    by rw [hqLen]; exact Nat.le_refl _, by rw [hrLen]; exact Nat.le_refl _, hbTop,
    by fperm hm, ?_⟩
  intro qXs' rXs' m1 hqLen' hrLen' hqVal hrVal hm1
  rw [htkA, htkB] at hqVal hrVal
  have hqLen1 : qXs'.length = na.toNat := hqLen'.trans hqLen
  have hrLen1 : rXs'.length = nb.toNat := hrLen'.trans hrLen
  rw [← hqLen1, List.take_length] at hqVal
  rw [← hrLen1, List.take_length] at hrVal
  by_cases hwm : wantMod = 0#64
  · simp only [hwm, ↓reduceIte] at hQ
    have hm1q := hCloseForQ (m' := m1) hrLen1
      (G := array64 qp qXs' ⋆ region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
        MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
        lkRtMetaMem rt rm) (by fperm hm1)
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_spec_md hFree ?_; dsimp only [vals, Arg.val]
      refine ⟨regs2, AllocMap.insert (AllocMap.insert live qp qcap) rp rcap,
        array64 qp qXs' ⋆ region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
        lkRtMetaMem rt rm ⋆ Rpair, ?_⟩
      simp only [hrpNe, ↓reduceIte]
      refine ⟨rcap, AllocMap.insert_self _ rp rcap, by fperm hm1q, ?_⟩
      intro regs3 m2 hgeom3 hm2
      have hrpNoneIns : AllocMap.insert live qp qcap rp = none := by
        rw [AllocMap.insert_ne live hrpNeQp]; exact hrpNone
      rw [AllocMap.erase_insert_of_none hrpNoneIns] at hm2
      refine wp_call_spec_md hFinish ?_; dsimp only [vals, Arg.val]
      refine ⟨regs, regs3, live, rm, qXs', qcap, aVal / bVal, Rpair,
        sameRegionsGeom_trans hgeom hgeom3, hqpNe, hqpMod, hqpNone, hqLen1.symm,
        by omega, by rw [hqLen1]; exact hqcapGe, hqcapLe, hqVal,
        by rw [hqLen1]; fperm hm2, fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout)⟩
  · simp only [hwm, ↓reduceIte] at hQ
    have hm1r := hCloseForR (m' := m1) hrLen1
      (G := array64 qp qXs' ⋆ region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
        MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
        lkRtMetaMem rt rm) (by fperm hm1)
    have hm1qReg : (region qp qcap ⋆
        (array64 rp rXs' ⋆ region (rp + BitVec.ofNat 64 (nb.toNat * 8)) (rcap - nb.toNat * 8) ⋆
         MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
         lkRtMetaMem rt rm ⋆ Rpair)) m1 :=
      array64_tail_to_region_md (by rw [hqLen1]; exact hqcapGe) hqcapLe (by rw [hqLen1]; fperm hm1r)
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_spec_md hFree ?_; dsimp only [vals, Arg.val]
      refine ⟨regs2, AllocMap.insert (AllocMap.insert live qp qcap) rp rcap,
        array64 rp rXs' ⋆ region (rp + BitVec.ofNat 64 (nb.toNat * 8)) (rcap - nb.toNat * 8) ⋆
        lkRtMetaMem rt rm ⋆ Rpair, ?_⟩
      simp only [hqpNe, ↓reduceIte]
      have hqpLive : AllocMap.insert (AllocMap.insert live qp qcap) rp rcap qp = some qcap := by
        rw [AllocMap.insert_ne _ (Ne.symm hrpNeQp), AllocMap.insert_self]
      refine ⟨qcap, hqpLive, by fperm hm1qReg, ?_⟩
      intro regs3 m2 hgeom3 hm2
      have hliveEq : (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap).erase qp =
          AllocMap.insert live rp rcap := by
        funext q; by_cases hqr : q = rp
        · subst hqr; rw [AllocMap.erase_ne _ hrpNeQp, AllocMap.insert_self, AllocMap.insert_self]
        · by_cases hqq : q = qp
          · subst hqq; rw [AllocMap.erase_self, AllocMap.insert_ne _ (Ne.symm hrpNeQp), hqpNone]
          · rw [AllocMap.erase_ne _ hqq, AllocMap.insert_ne _ hqr, AllocMap.insert_ne _ hqq,
              AllocMap.insert_ne _ hqr]
      rw [hliveEq] at hm2
      refine wp_call_spec_md hFinish ?_; dsimp only [vals, Arg.val]
      refine ⟨regs, regs3, live, rm, rXs', rcap, aVal % bVal, Rpair,
        sameRegionsGeom_trans hgeom hgeom3, hrpNe, hrpMod, hrpNone, hrLen1.symm,
        by omega, by rw [hrLen1]; exact hrcapGe, hrcapLe, hrVal,
        by rw [hrLen1]; fperm hm2, fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout)⟩

private theorem lk_nat_divmod_view_slow_wp (Γ : Env)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqViewSpec) (hBle : Γ.Has "lk_nat_ble" lkNatBleViewSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt a b wantMod : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
    (msA : BitVec 32) (mdA : BitVec 64) (lsA : List (BitVec 64))
    (vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop)
    (hbPos : 0 < bVal) (hgtAB : bVal < aVal)
    (hbNe1 : b ≠ 1#64) (handEq0 : ((a &&& b) &&& 1#64) = 0#64)
    (hwfA : lkNatViewBoundLe a aVal (some (msA, mdA, lsA))) (hwfB : lkNatViewBoundLe b bVal vb)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R) m)
    (hQ : ∀ p m',
      LkNatOutOom rt regs live rm (if wantMod = 0#64 then aVal / bVal else aVal % bVal) p
        (lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_divmod.body (rt, a, b, wantMod, ()) m Q X := by
  have hwfA0 := hwfA
  obtain ⟨⟨hgtA, _, _, hszA, hposA, htopA, hvalA⟩, hlenMaxA⟩ := hwfA
  dsimp only [Func.wp, lk_nat_divmod, lk_nat_divmod_body]
  have hneAB : aVal ≠ bVal := by omega
  have hnotLeAB : ¬ aVal ≤ bVal := by omega
  have hDisj0 := lkNatPairView_disj_of_ne_val hwfA0.1 hwfB.1 hneAB (by fperm hm)
  have hna64 : (msA.setWidth 64).toNat = lsA.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
  have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
  have hnaNotGt : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64) = false := by
    unfold BitVec.ult; rw [hna64]; unfold lkMaxMpzLimbs at hlenMaxA
    simp [show ¬ 0x0FFFFFFF < lsA.length by omega]
  have hshlA : (msA.setWidth 64 <<< (3 : BitVec 64)).toNat = lsA.length * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna64,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  let nbVal : Nat := match vb with | none => 1 | some (_, _, lsB) => lsB.length
  let rwVal : Nat := match vb with | none => 2 | some (_, _, lsB) => lsB.length
  have hnbPos : 0 < nbVal := by
    cases vb with | none => exact Nat.zero_lt_one | some t => exact hwfB.1.2.2.2.2.1
  have hnbLeA : nbVal ≤ lsA.length := by
    cases vb with
    | none => exact hposA
    | some t =>
      have h1 := limbLenNat_eq_of_nonzero_last hposA htopA
      have h2 := limbLenNat_eq_of_nonzero_last hwfB.1.2.2.2.2.1 hwfB.1.2.2.2.2.2.1
      rw [hvalA] at h1; rw [hwfB.1.2.2.2.2.2.2] at h2
      have h3 := limbLenNat_mono_md (Nat.le_of_lt hgtAB); dsimp only [nbVal]; omega
  have hnbLeRw : nbVal ≤ rwVal := by cases vb <;> dsimp only [nbVal, rwVal] <;> omega
  have hrwLeMax : rwVal ≤ max 2 lsA.length := by
    cases vb with
    | none => exact Nat.le_max_left _ _
    | some _ => exact Nat.le_trans hnbLeA (Nat.le_max_right _ _)
  have hnbTo : (BitVec.ofNat 64 nbVal).toNat = nbVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hrwTo : (BitVec.ofNat 64 rwVal).toNat = rwVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hnbNe0 : BitVec.ofNat 64 nbVal ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnbTo] at this; change nbVal = 0 at this; omega
  have hnbNotGt : (msA.setWidth 64).ult (BitVec.ofNat 64 nbVal) = false := by
    unfold BitVec.ult; rw [hna64, hnbTo]; simp [show ¬ lsA.length < nbVal by omega]
  have hshlRw : (BitVec.ofNat 64 rwVal <<< (3 : BitVec 64)).toNat = rwVal * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hrwTo,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hmA_open : (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
      lkNatViewMem b vb ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m := by
    have h1 := hDisj0; dsimp only [lkNatViewMem] at h1 ⊢; fperm h1
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_spec_md hBeq ?_; dsimp only [vals, Arg.val]
    refine ⟨aVal, bVal, some (msA, mdA, lsA), vb,
      MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hwfA0, hwfB, by fperm hm, ?_⟩
    simp only [hneAB, ↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_spec_md hBle ?_; dsimp only [vals, Arg.val]
      refine ⟨aVal, bVal, some (msA, mdA, lsA), vb,
        MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hwfA0, hwfB, by fperm hm, ?_⟩
      simp only [hnotLeAB, ↓reduceIte]
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 nbVal ∧ m0 = m)
          (fun _ ⟨nb0, ⟨⟩⟩ m0 ⟨hnb0, hm0⟩ => ?_) (fun Js hJs => ?_)
        · dsimp only at hnb0; subst nb0; subst m0
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_md hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆
              lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R, by fperm hm, ?_⟩
            rintro qp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, qcap, hgeom1, hqpNe, hqpMod, hqcapGe, _, _, _, hqcapFit, hqpNone, hm1⟩)
            · sym => fsteps; ftactic =>
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm1⟩
            · change (msA.setWidth 64 <<< (3 : BitVec 64)).toNat ≤ qcap at hqcapGe
              rw [hshlA] at hqcapGe; have hqcapLe : qcap ≤ 2 ^ 64 := by omega
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 rwVal ∧ m0 = m1)
                  (fun _ ⟨rw0, ⟨⟩⟩ m0 ⟨hrw0, hm0⟩ => ?_) (fun Jr hJr => ?_)
                · dsimp only at hrw0; subst rw0; subst m0
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec_md hMalloc ?_; dsimp only [vals, Arg.val]
                    refine ⟨regs1, AllocMap.insert live qp qcap,
                      region qp qcap ⋆ lkRtMetaMem rt rm ⋆
                      lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R, by fperm hm1, ?_⟩
                    rintro rp m2 (⟨rfl, _, hm2⟩ |
                      ⟨regs2, rcap, hgeom2, hrpNe, hrpMod, hrcapGe, _, _, _, hrcapFit,
                        hrpNone, hm2⟩)
                    · sym => fsteps_nogrp; ftactic =>
                        refine wp_call_spec_md hFree ?_; dsimp only [vals, Arg.val]
                        refine ⟨regs1, AllocMap.insert live qp qcap,
                          lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R,
                          ?_⟩
                        simp only [hqpNe, ↓reduceIte]
                        refine ⟨qcap, AllocMap.insert_self live qp qcap, by fperm hm2, ?_⟩
                        intro regs3 m3 hgeom3 hm3; dsimp only [wp]
                        rw [AllocMap.erase_insert_of_none hqpNone] at hm3
                        exact hQ 0#64 m3 (Or.inl ⟨rfl, regs3,
                          sameRegionsGeom_trans hgeom1 hgeom3, by fperm hm3⟩)
                    · have hrpNeQp : rp ≠ qp := fun heq => by
                        subst heq; rw [AllocMap.insert_self] at hrpNone; nomatch hrpNone
                      have hrpNoneLive : live rp = none := by
                        rwa [AllocMap.insert_ne live hrpNeQp] at hrpNone
                      change (BitVec.ofNat 64 rwVal <<< (3 : BitVec 64)).toNat ≤ rcap at hrcapGe
                      rw [hshlRw] at hrcapGe; have hrcapLe : rcap ≤ 2 ^ 64 := by omega
                      obtain ⟨qXs, hqLen, hm2a⟩ :=
                        region_split_array64 (p := qp) (n := lsA.length) (cap := qcap)
                          (R := region rp rcap ⋆
                            MultiHeapInv rt regs2
                              (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
                            lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R)
                          hqcapGe hqcapLe (by fperm hm2)
                      obtain ⟨rXs0, hrLen0, hm2b⟩ :=
                        region_split_array64 (p := rp) (n := rwVal) (cap := rcap)
                          (R := array64 qp qXs ⋆
                            region (qp + BitVec.ofNat 64 (lsA.length * 8))
                              (qcap - lsA.length * 8) ⋆
                            MultiHeapInv rt regs2
                              (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
                            lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R)
                          hrcapGe hrcapLe (by fperm hm2a)
                      clear hm2 hm2a hm1
                      have hm2d := lkNatPairView_disj_of_ne_val hwfA0.1 hwfB.1 hneAB
                        (by fperm hm2b :
                          (lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ _) m2)
                      clear hm2b
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group
                          (fun p m3 => ∃ (bXs rXs : List (BitVec 64)) (Rrest : Mem 64 → Prop),
                            bXs.length = nbVal ∧ rXs.length = nbVal ∧
                            bXs[nbVal - 1]! ≠ 0#64 ∧ limbsVal bXs = bVal ∧
                            (array64 mdA lsA ⋆ array64 p.1 bXs ⋆ array64 qp qXs ⋆ array64 rp rXs ⋆
                             region (qp + BitVec.ofNat 64 (lsA.length * 8))
                               (qcap - lsA.length * 8) ⋆
                             MultiHeapInv rt regs2
                               (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
                             lkRtMetaMem rt rm ⋆ Rrest) m3 ∧
                            (∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop} {m' : Mem 64},
                              rXs'.length = nbVal →
                              (array64 mdA lsA ⋆ array64 p.1 bXs ⋆ array64 rp rXs' ⋆
                               Rrest ⋆ G) m' →
                              (region rp rcap ⋆
                               (lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R) ⋆ G) m') ∧
                            (∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop} {m' : Mem 64},
                              rXs'.length = nbVal →
                              (array64 mdA lsA ⋆ array64 p.1 bXs ⋆ array64 rp rXs' ⋆
                               Rrest ⋆ G) m' →
                              (array64 rp rXs' ⋆
                               region (rp + BitVec.ofNat 64 (nbVal * 8)) (rcap - nbVal * 8) ⋆
                               (lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆ R) ⋆ G) m') ∧
                            (∀ m', (array64 mdA lsA ⋆ array64 p.1 bXs ⋆ array64 qp qXs ⋆
                               array64 rp rXs ⋆
                               region (qp + BitVec.ofNat 64 (lsA.length * 8))
                                 (qcap - lsA.length * 8) ⋆
                               MultiHeapInv rt regs2
                                 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
                               lkRtMetaMem rt rm ⋆ Rrest) m' →
                              loadVal m' i64 (a + 16#64) = some mdA))
                          (fun _ ⟨db0, ⟨⟩⟩ m3 ⟨bXs, rXs, Rrest, hbL, hrL, hbTop, hvalB,
                            hm3, hCQ, hCR, hldMdA⟩ => ?_) (fun Jd hJd => ?_)
                        · dsimp only at hm3 hCQ hCR hldMdA
                          refine FC.Head.head_wp_add rfl rfl ⟨mdA, hldMdA m3 hm3, ?_⟩
                          exact lk_divmod_tail_view_wp hFree hDivMod hFinish
                            (lsA := lsA) (bXs := bXs) (qXs := qXs) (rXs := rXs)
                            (sameRegionsGeom_trans hgeom1 hgeom2)
                            hqpNe hqpMod hqpNone hrpNe hrpMod hrpNeQp hrpNoneLive
                            (by rw [hna64]; exact hposA) (by rw [hnbTo]; exact hnbPos)
                            hna64 (by rw [hnbTo, hbL]) hlenMaxA
                            (by rw [hna64, hnbTo]; exact hnbLeA)
                            (by rw [hna64]; exact hqLen) (by rw [hnbTo]; exact hrL)
                            (by rw [hna64]; exact hqcapGe) hqcapLe
                            (by rw [hnbTo]; omega) hrcapLe
                            (by rw [hnbTo]; exact hbTop) hvalA hvalB
                            (by rw [hna64]; fperm hm3)
                            (fun hrL' hm' => hCQ (by rwa [hnbTo] at hrL') hm')
                            (fun hrL' hm' => by rw [hnbTo]; exact hCR (by rwa [hnbTo] at hrL') hm')
                            hQ
                        · cases vb with
                          | none =>
                            obtain ⟨_, _, hbSc, hbU⟩ := lkNatView_scalar_props_md hwfB.1
                            have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
                            have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := hbU
                            have hubNe0 : (b >>> (1 : BitVec 64)) ≠ 0#64 := fun hz => by
                              rw [hz] at hshB; change 0 = bVal at hshB; omega
                            dsimp only [nbVal, rwVal] at hrLen0 hrcapGe ⊢
                            rcases rXs0 with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩ <;> simp at hrLen0
                            dsimp only [lkNatViewMem] at hm2d; rw [sep_emp] at hm2d
                            rw [array64_cons, array64_cons, array64_nil, sep_emp] at hm2d
                            let ub := b >>> (1 : BitVec 64)
                            have hmergeSc : ∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop}
                                {m' : Mem 64}, rXs'.length = 1 →
                                (array64 mdA lsA ⋆ array64 (rp + 8#64) [ub] ⋆ array64 rp rXs' ⋆
                                 (region (rp + 16#64) (rcap - 16) ⋆ cell (t := i32) (a + 12#64) msA
                                  ⋆ cell64 (a + 16#64) mdA ⋆ R) ⋆ G) m' →
                                (array64 rp (rXs' ++ [ub]) ⋆
                                 region (rp + BitVec.ofNat 64 ((rXs' ++ [ub]).length * 8))
                                   (rcap - (rXs' ++ [ub]).length * 8) ⋆
                                 (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R ⋆ G)) m' :=
                              fun {rXs' G m'} hr1 hm' => by
                                have h1 : (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆
                                    (R ⋆ array64 rp rXs' ⋆ array64 (rp + 8#64) [ub] ⋆
                                     region (rp + 16#64) (rcap - 16) ⋆ G)) m' :=
                                  sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
                                    (fun _ h => Or.inr (by
                                      dsimp only [lkNatViewMem]; rw [sep_emp]; exact h))
                                    (by dsimp only [lkNatViewMem]; fperm hm')
                                rw [array64_append, hr1, List.length_append,
                                  List.length_singleton, hr1]; fperm h1
                            sym => fsteps; ftactic =>
                              rename_i m3 hm3
                              refine ⟨[ub], [r0],
                                region (rp + 16#64) (rcap - 16) ⋆ cell (t := i32) (a + 12#64) msA ⋆
                                cell64 (a + 16#64) mdA ⋆ R, rfl, rfl,
                                by simpa [nbVal, ub, BitVec.ushiftRight_eq'] using hubNe0,
                                by simpa [limbsVal, ub, BitVec.ushiftRight_eq'] using hshB,
                                ?_, ?_, ?_, ?_⟩
                              · simp only [array64_cons, array64_nil, sep_emp]
                                dsimp only [ub, rwVal] at hm3 ⊢; fperm hm3
                              · intro rXs' G m' hrL' hm'
                                have hreg := array64_tail_to_region_md
                                  (by rw [List.length_append, List.length_singleton, hrL']; omega)
                                  hrcapLe (hmergeSc hrL' hm')
                                fperm hreg
                              · intro rXs' G m' hrL' hm'
                                have hshr := array64_shrink_prefix (k := 1) (by simp [hrL'])
                                  (by rw [List.length_append, List.length_singleton, hrL']; omega)
                                  hrcapLe (hmergeSc hrL' hm')
                                have htk : (rXs' ++ [ub]).take 1 = rXs' := by
                                  rw [List.take_append_of_le_length (by omega),
                                    show (1 : Nat) = rXs'.length from hrL'.symm, List.take_length]
                                rw [htk] at hshr; fperm hshr
                              · intro m' hm'
                                exact loadVal_cell64 (a := a + 16#64) (v := mdA) (m := m')
                                  (by fperm hm')
                          | some tB =>
                            rcases tB with ⟨msB, mdB, lsB⟩
                            have hbEv : (b &&& 1#64) = 0#64 :=
                              (isTaggedScalar_false_iff_and1_eq b).mp hwfB.1.2.1
                            dsimp only [nbVal, rwVal] at hrLen0 hrcapGe ⊢
                            dsimp only [lkNatViewMem] at hm2d
                            have hcloseBoth : ∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop}
                                {m' : Mem 64},
                                (array64 mdA lsA ⋆ array64 mdB lsB ⋆ array64 rp rXs' ⋆
                                 (region (rp + BitVec.ofNat 64 (lsB.length * 8))
                                   (rcap - lsB.length * 8) ⋆
                                  cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
                                  cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ R) ⋆
                                 G) m' →
                                (lkNatPairViewMem a b (some (msA, mdA, lsA))
                                   (some (msB, mdB, lsB)) ⋆
                                 (R ⋆ array64 rp rXs' ⋆
                                  region (rp + BitVec.ofNat 64 (lsB.length * 8))
                                    (rcap - lsB.length * 8) ⋆ G)) m' := fun {rXs' G m'} hm' =>
                              sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆
                                  lkNatViewMem b (some (msB, mdB, lsB)))
                                (fun _ h => Or.inr h) (by dsimp only [lkNatViewMem]; fperm hm')
                            sym => fsteps; ftactic =>
                              refine ⟨lsB, rXs0,
                                region (rp + BitVec.ofNat 64 (lsB.length * 8))
                                  (rcap - lsB.length * 8) ⋆
                                cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
                                cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ R,
                                rfl, hrLen0, hwfB.1.2.2.2.2.2.1, hwfB.1.2.2.2.2.2.2,
                                by fperm hm2d, ?_, ?_, ?_⟩
                              · intro rXs' G m' hrL' hm'
                                have hP1 := hcloseBoth hm'
                                have hreg := array64_tail_to_region_md (by rw [hrL']; exact hrcapGe)
                                  hrcapLe (by rw [hrL']; fperm hP1 :
                                    (array64 rp rXs' ⋆
                                     region (rp + BitVec.ofNat 64 (rXs'.length * 8))
                                       (rcap - rXs'.length * 8) ⋆
                                     (lkNatPairViewMem a b (some (msA, mdA, lsA))
                                       (some (msB, mdB, lsB)) ⋆ R ⋆ G)) m')
                                fperm hreg
                              · intro rXs' G m' _ hm'; have hP1 := hcloseBoth hm'; fperm hP1
                              · intro m' hm'
                                exact loadVal_cell64 (a := a + 16#64) (v := mdA) (m := m')
                                  (by fperm hm')
                · cases vb with
                  | none =>
                    have hbOdd : (b &&& 1#64) ≠ 0#64 :=
                      bne_iff_ne.mp (lkNatView_scalar_props_md hwfB.1).2.2.1
                    sym => fsteps; tactic => exact ⟨rfl, rfl⟩
                  | some tB =>
                    have hbEv : (b &&& 1#64) = 0#64 :=
                      (isTaggedScalar_false_iff_and1_eq b).mp hwfB.1.2.1
                    sym => fsteps; tactic => exact ⟨rfl, rfl⟩
        · cases vb with
          | none =>
            have hbOdd : (b &&& 1#64) ≠ 0#64 :=
              bne_iff_ne.mp (lkNatView_scalar_props_md hwfB.1).2.2.1
            sym => fsteps; tactic => exact ⟨rfl, rfl⟩
          | some tB =>
            rcases tB with ⟨msB, mdB, lsB⟩
            have hbEv : (b &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq b).mp hwfB.1.2.1
            have hmsEq : msB.setWidth 64 = BitVec.ofNat 64 lsB.length :=
              BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msB.isLt; omega),
                  hwfB.1.2.2.2.1, hnbTo])
            dsimp only [lkNatViewMem] at hDisj0
            sym => fsteps; tactic => exact ⟨hmsEq, rfl⟩

private theorem lk_gcd_iter_view_wp {Γ : Env}
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {up wp0 qpRaw rpRaw qp rp nuL nvL : BitVec 64}
    {mVal aVal bVal : Nat} {uXsL wXsL qXsL rXsL : List (BitVec 64)}
    {FrameBase : Mem 64 → Prop} {mL : Mem 64} {Q : Post [i64]} {X : XPost} {L : Cont [i64, i64]}
    (hqpEq : qpRaw = qp) (hrpEq : rpRaw = rp) (hmMax : mVal ≤ lkMaxMpzLimbs)
    (hnuLP : 0 < nuL.toNat) (hnuLLe : nuL.toNat ≤ mVal)
    (hnvPosL : 0 < nvL.toNat) (hnvLLe : nvL.toNat ≤ mVal)
    (huLL : uXsL.length = mVal) (hwLL : wXsL.length = mVal)
    (hqLL : qXsL.length = mVal) (hrLL : rXsL.length = mVal)
    (hwTopL : wXsL[nvL.toNat - 1]! ≠ 0#64)
    (hgcdInv : Nat.gcd (limbsVal (uXsL.take nuL.toNat)) (limbsVal (wXsL.take nvL.toNat)) =
      Nat.gcd aVal bVal)
    (hmL : (array64 up uXsL ⋆ array64 wp0 wXsL ⋆ array64 qp qXsL ⋆ array64 rp rXsL ⋆ FrameBase) mL)
    (hCont : ∀ (nr : Nat) (uXs2 wXs2 qXs' rXs' : List (BitVec 64)) (mL3 : Mem 64),
      nr ≤ mVal → uXs2.length = mVal → wXs2.length = mVal → qXs'.length = mVal →
      rXs'.length = mVal → limbsVal (wXs2.take nr) < limbsVal (wXsL.take nvL.toNat) →
      (0 < nr → wXs2[nr - 1]! ≠ 0#64) →
      Nat.gcd (limbsVal (uXs2.take nvL.toNat)) (limbsVal (wXs2.take nr)) = Nat.gcd aVal bVal →
      (array64 up uXs2 ⋆ array64 wp0 wXs2 ⋆ array64 qp qXs' ⋆ array64 rp rXs' ⋆ FrameBase) mL3 →
      L (nvL, BitVec.ofNat 64 nr, ()) mL3) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
      (Arg.var up, Arg.var nuL, Arg.var wp0, Arg.var nvL, Arg.var qpRaw, Arg.var rpRaw, ())
      (fun _ => .call (as := [i64, i64]) (bs := [i64]) "bn_trim" (Arg.var rpRaw, Arg.var nvL, ())
        (fun nr => .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var up, Arg.var wp0, Arg.var nvL, ())
          (fun _ => .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
            (Arg.var wp0, Arg.var rpRaw, Arg.var nr.1, ())
            (fun _ => .jump L (Arg.var nvL, Arg.var nr.1, ())))))) mL := by
  subst qpRaw; subst rpRaw
  have hvValPos : 0 < limbsVal (wXsL.take nvL.toNat) := by
    have htkLen : (wXsL.take nvL.toNat).length = nvL.toNat := List.length_take_of_le (by omega)
    have hne : wXsL.take nvL.toNat ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : (wXsL.take nvL.toNat).getLast hne ≠ 0#64 := by
      rw [List.getLast_eq_getElem]
      have hidx : (wXsL.take nvL.toNat).length - 1 < (wXsL.take nvL.toNat).length := by omega
      have hge : (wXsL.take nvL.toNat)[(wXsL.take nvL.toNat).length - 1]'hidx =
          wXsL[nvL.toNat - 1]'(by omega) := by simp [List.getElem_take, htkLen]
      rw [hge]; simpa [getElem!_pos wXsL (nvL.toNat - 1) (by omega)] using hwTopL
    exact Nat.lt_of_lt_of_le Nat.one_le_two_pow (limbsVal_ge_pow_of_nonzero_last hne hlast)
  refine wp_call_spec_md hDivMod ?_; dsimp only [vals, Arg.val]
  refine ⟨uXsL, wXsL, qXsL, rXsL, FrameBase, hnuLP, hnvPosL, by omega, by omega, by omega,
    by omega, hwTopL, by fperm hmL, ?_⟩
  intro qXs' rXs' mL1 hqL' hrL' _ hrVal hmL1
  have hqL1 : qXs'.length = mVal := hqL'.trans hqLL
  have hrL1 : rXs'.length = mVal := hrL'.trans hrLL
  refine wp_call_spec_md hTrim ?_; dsimp only [vals, Arg.val]
  refine ⟨rXs', array64 up uXsL ⋆ array64 wp0 wXsL ⋆ array64 qp qXs' ⋆ FrameBase,
    by omega, by fperm hmL1, ?_⟩
  let nr := trimLenLoop rXs' nvL.toNat
  have hnrLe : nr ≤ nvL.toNat := trimLenLoop_le rXs' nvL.toNat
  have hnrTo : (BitVec.ofNat 64 nr).toNat = nr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
  have hnrVal : limbsVal (rXs'.take nr) =
      limbsVal (uXsL.take nuL.toNat) % limbsVal (wXsL.take nvL.toNat) := by
    rw [← hrVal]; exact limbsVal_trimLenLoop rXs' nvL.toNat (by omega)
  refine wp_call_spec_md hCopy ?_; dsimp only [vals, Arg.val]
  refine ⟨uXsL, wXsL, array64 qp qXs' ⋆ array64 rp rXs' ⋆ FrameBase,
    by omega, by omega, by fperm hmL1, ?_⟩
  intro mL2 hmL2
  let uXs2 := wXsL.take nvL.toNat ++ uXsL.drop nvL.toNat
  have huL2 : uXs2.length = mVal := by
    dsimp only [uXs2]; rw [List.length_append, List.length_take_of_le (by omega), List.length_drop,
      huLL]; omega
  have huVal2 : limbsVal (uXs2.take nvL.toNat) = limbsVal (wXsL.take nvL.toNat) := by
    dsimp only [uXs2]
    rw [List.take_append_of_le_length
          (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  refine wp_call_spec_md hCopy ?_; dsimp only [vals, Arg.val]
  refine ⟨wXsL, rXs', array64 up uXs2 ⋆ array64 qp qXs' ⋆ FrameBase,
    by rw [hnrTo]; omega, by rw [hnrTo]; omega, by fperm hmL2, ?_⟩
  intro mL3 hmL3
  let wXs2 := rXs'.take nr ++ wXsL.drop nr
  have hwL2 : wXs2.length = mVal := by
    dsimp only [wXs2]; rw [List.length_append, List.length_take_of_le (by omega), List.length_drop,
      hwLL]; omega
  have hwVal2 : limbsVal (wXs2.take nr) =
      limbsVal (uXsL.take nuL.toNat) % limbsVal (wXsL.take nvL.toNat) := by
    dsimp only [wXs2]
    rw [List.take_append_of_le_length
          (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
      List.take_take, Nat.min_self, hnrVal]
  have hwTop2 : 0 < nr → wXs2[nr - 1]! ≠ 0#64 := fun hpos => by
    have hnz := trimLenLoop_nonzero rXs' nvL.toNat hpos
    have hlt : nr - 1 < (rXs'.take nr).length := by rw [List.length_take_of_le (by omega)]; omega
    have hget : wXs2[nr - 1]! = rXs'[nr - 1]! := by
      rw [getElem!_pos wXs2 (nr - 1) (by omega), getElem!_pos rXs' (nr - 1) (by omega)]
      dsimp only [wXs2]; rw [List.getElem_append_left hlt, List.getElem_take]
    rw [hget]; exact hnz
  rw [hnrTo] at hmL3; dsimp only [wp, vals, Arg.val]
  exact hCont nr uXs2 wXs2 qXs' rXs' mL3 (by omega) huL2 hwL2 hqL1 hrL1
    (by rw [hwVal2]; exact Nat.mod_lt _ hvValPos) hwTop2
    (by rw [huVal2, hwVal2, nat_gcd_mod_step_md, hgcdInv]) (by fperm hmL3)

private theorem lk_gcd_while_view_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    {rt up wp0 qpRaw rpRaw nuInit nvInit : BitVec 64}
    {regs regs2 : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {mVal ucap wcap aVal bVal : Nat} {uXs1 wXs1 qXs0 rXs0 : List (BitVec 64)}
    {Rpair : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hgeom : SameRegionsGeom regs regs2)
    (hqpE : qpRaw = wp0 + BitVec.ofNat 64 (mVal * 8))
    (hrpE : rpRaw = wp0 + BitVec.ofNat 64 (mVal * 8) + BitVec.ofNat 64 (mVal * 8))
    (hupNe : up ≠ 0#64) (hupMod : up.toNat % 16 = 0) (hupNone : live up = none)
    (hwpNe : wp0 ≠ 0#64) (hwpNeUp : wp0 ≠ up) (hwpNone : live wp0 = none)
    (hmMax : mVal ≤ lkMaxMpzLimbs)
    (hnuP : 0 < nuInit.toNat) (hnuLe : nuInit.toNat ≤ mVal) (hnvLe : nvInit.toNat ≤ mVal)
    (huL1 : uXs1.length = mVal) (hwL1 : wXs1.length = mVal)
    (hqL0 : qXs0.length = mVal) (hrL0 : rXs0.length = mVal)
    (hwTop1 : 0 < nvInit.toNat → wXs1[nvInit.toNat - 1]! ≠ 0#64)
    (hgcd0 : Nat.gcd (limbsVal (uXs1.take nuInit.toNat)) (limbsVal (wXs1.take nvInit.toNat)) =
      Nat.gcd aVal bVal)
    (hucapGe : mVal * 8 ≤ ucap) (hucapLe : ucap ≤ 2 ^ 64)
    (hwcapGe : (3 * mVal) * 8 ≤ wcap) (hwcapLe : wcap ≤ 2 ^ 64)
    (hm4 : (array64 up uXs1 ⋆ array64 wp0 wXs1 ⋆
      array64 (wp0 + BitVec.ofNat 64 (mVal * 8)) qXs0 ⋆
      array64 (wp0 + BitVec.ofNat 64 (mVal * 8) + BitVec.ofNat 64 (mVal * 8)) rXs0 ⋆
      (region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
       region (wp0 + BitVec.ofNat 64 ((3 * mVal) * 8)) (wcap - (3 * mVal) * 8) ⋆
       MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
       lkRtMetaMem rt rm ⋆ Rpair)) m4)
    (hQ : ∀ p m', LkNatOutOom rt regs live rm (Nat.gcd aVal bVal) p Rpair m' → Q (p, ()) m') :
    wp Γ Q X (.group (fun Ls => Blocks.cons (fun (st : Tup Val [i64, i64]) =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var st.2.1, Arg.imm 0#64, ())) (fun c =>
        .jnz (Arg.var c.1)
          (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
            (Arg.var up, Arg.var st.1, Arg.var wp0, Arg.var st.2.1,
             Arg.var qpRaw, Arg.var rpRaw, ())
            (fun _ => .call (as := [i64, i64]) (bs := [i64]) "bn_trim"
              (Arg.var rpRaw, Arg.var st.2.1, ())
              (fun nr => .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                (Arg.var up, Arg.var wp0, Arg.var st.2.1, ())
                (fun _ => .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (Arg.var wp0, Arg.var rpRaw, Arg.var nr.1, ())
                  (fun _ => .jump Ls.1 (Arg.var st.2.1, Arg.var nr.1, ()))))))
          (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var wp0, ())
            (fun _ => .call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
              (Arg.var rt, Arg.var up, Arg.var st.1, ())
              (fun p => .ret (Arg.var p.1, ())))))) Blocks.nil)
      (fun Ls => .jump Ls.1 (Arg.var nuInit, Arg.var nvInit, ()))) m4 := by
  let qp := wp0 + BitVec.ofNat 64 (mVal * 8)
  let rp := qp + BitVec.ofNat 64 (mVal * 8)
  let Frame := region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
    region (wp0 + BitVec.ofNat 64 ((3 * mVal) * 8)) (wcap - (3 * mVal) * 8) ⋆
    MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
    lkRtMetaMem rt rm ⋆ Rpair
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (BitVec 64) × List (BitVec 64) ×
      List (BitVec 64) × List (BitVec 64))
    (fun st => (st.1, st.2.1, ())) (fun st => limbsVal (st.2.2.2.1.take st.2.1.toNat))
    (fun st => 0 < st.1.toNat ∧ st.1.toNat ≤ mVal ∧ st.2.1.toNat ≤ mVal ∧
      st.2.2.1.length = mVal ∧ st.2.2.2.1.length = mVal ∧ st.2.2.2.2.1.length = mVal ∧
      st.2.2.2.2.2.length = mVal ∧
      (0 < st.2.1.toNat → st.2.2.2.1[st.2.1.toNat - 1]! ≠ 0#64) ∧
      Nat.gcd (limbsVal (st.2.2.1.take st.1.toNat)) (limbsVal (st.2.2.2.1.take st.2.1.toNat)) =
        Nat.gcd aVal bVal)
    (fun st => array64 up st.2.2.1 ⋆ array64 wp0 st.2.2.2.1 ⋆ array64 qp st.2.2.2.2.1 ⋆
      array64 rp st.2.2.2.2.2) Frame
    (fun _L hL => hL (nuInit, nvInit, uXs1, wXs1, qXs0, rXs0) m4
      ⟨hnuP, hnuLe, hnvLe, huL1, hwL1, hqL0, hrL0, hwTop1, hgcd0⟩ (by fperm hm4))
    fun _L ⟨nuL, nvL, uXsL, wXsL, qXsL, rXsL⟩ mL
      ⟨hnuLP, hnuLLe, hnvLLe, huLL, hwLL, hqLL, hrLL, hwTopL, hgcdInv⟩ hmL ih => ?_
  dsimp only [Blocks.get] at hnuLP hnuLLe hnvLLe huLL hwLL hqLL hrLL hwTopL hgcdInv hmL ⊢
  by_cases hnvPos : 0 < nvL.toNat
  · have hugt : (0#64 : BitVec 64).ult nvL = true := by unfold BitVec.ult; simp [hnvPos]
    sym => fsteps_nogrp; ftactic =>
      refine lk_gcd_iter_view_wp hDivMod hTrim hCopy hqpE hrpE hmMax hnuLP hnuLLe hnvPos hnvLLe
        huLL hwLL hqLL hrLL (hwTopL hnvPos) hgcdInv
        (by dsimp only [qp, rp] at hmL; fperm hmL)
        fun nr uXs2 wXs2 qXs' rXs' mL3 hnrLe huL2 hwL2 hqL1 hrL1 hdec hwTop2 hgcd2 hmL3 => ?_
      have hnrLt64 : nr < 2 ^ 64 :=
        Nat.lt_of_le_of_lt hnrLe (Nat.lt_of_le_of_lt hmMax (by unfold lkMaxMpzLimbs; decide))
      have hnrTo : (BitVec.ofNat 64 nr).toNat = nr := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnrLt64]
      exact ih (nvL, BitVec.ofNat 64 nr, uXs2, wXs2, qXs', rXs') mL3
        (by dsimp only; rw [hnrTo]; exact hdec)
        ⟨hnvPos, hnvLLe, by rw [hnrTo]; exact hnrLe, huL2, hwL2, hqL1, hrL1,
         fun hp => by rw [hnrTo] at hp ⊢; exact hwTop2 hp, by rw [hnrTo]; exact hgcd2⟩
        (by dsimp only [qp, rp]; fperm hmL3)
  · have hugt : (0#64 : BitVec 64).ult nvL = false := by unfold BitVec.ult; simp [hnvPos]
    have hnv0 : nvL.toNat = 0 := by omega
    have hgcdEnd : limbsVal (uXsL.take nuL.toNat) = Nat.gcd aVal bVal := by
      simpa [hnv0, limbsVal] using hgcdInv
    sym => fsteps_nogrp; ftactic =>
      have hmWreg : (region wp0 wcap ⋆
          (array64 up uXsL ⋆ region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
           MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
           lkRtMetaMem rt rm ⋆ Rpair)) mL := by
        have hjoinW : (array64 wp0 (wXsL ++ qXsL ++ rXsL) ⋆
            region (wp0 + BitVec.ofNat 64 ((wXsL ++ qXsL ++ rXsL).length * 8))
              (wcap - (wXsL ++ qXsL ++ rXsL).length * 8) ⋆
            (array64 up uXsL ⋆ region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
             MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
             lkRtMetaMem rt rm ⋆ Rpair)) mL := by
          rw [array64_append, array64_append, List.length_append, List.length_append,
            List.length_append, hwLL, hqLL, hrLL,
            show mVal + mVal + mVal = 3 * mVal by omega,
            show BitVec.ofNat 64 (8 * mVal) = BitVec.ofNat 64 (mVal * 8) by rw [Nat.mul_comm],
            show BitVec.ofNat 64 (8 * (mVal + mVal)) =
              BitVec.ofNat 64 (mVal * 8) + BitVec.ofNat 64 (mVal * 8) by
              rw [← BitVec.ofNat_add]; congr 1; omega, ← BitVec.add_assoc]
          dsimp only [Frame, qp, rp] at hmL; fperm hmL
        exact array64_tail_to_region_md (by simp [hwLL, hqLL, hrLL]; omega) hwcapLe hjoinW
      refine wp_call_spec_md hFree ?_; dsimp only [vals, Arg.val]
      refine ⟨regs2, AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap,
        array64 up uXsL ⋆ region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
        lkRtMetaMem rt rm ⋆ Rpair, ?_⟩
      simp only [hwpNe, ↓reduceIte]
      refine ⟨wcap, AllocMap.insert_self _ wp0 wcap, by fperm hmWreg, ?_⟩
      intro regs3 mEnd hgeom3 hmEnd
      have hwpNoneIns : AllocMap.insert live up ucap wp0 = none := by
        rw [AllocMap.insert_ne live hwpNeUp]; exact hwpNone
      rw [AllocMap.erase_insert_of_none hwpNoneIns] at hmEnd
      have hshr := array64_shrink_prefix (k := nuL.toNat) (by omega) (by rw [huLL]; exact hucapGe)
        hucapLe (by rw [huLL]; fperm hmEnd :
          (array64 up uXsL ⋆ region (up + BitVec.ofNat 64 (uXsL.length * 8))
            (ucap - uXsL.length * 8) ⋆
           (MultiHeapInv rt regs3 (AllocMap.insert live up ucap) ⋆ lkRtMetaMem rt rm ⋆ Rpair)) mEnd)
      have htkL : (uXsL.take nuL.toNat).length = nuL.toNat := List.length_take_of_le (by omega)
      refine wp_call_spec_md hFinish ?_; dsimp only [vals, Arg.val]
      refine ⟨regs, regs3, live, rm, uXsL.take nuL.toNat, ucap, Nat.gcd aVal bVal, Rpair,
        sameRegionsGeom_trans hgeom hgeom3, hupNe, hupMod, hupNone, htkL.symm,
        by omega, by rw [htkL]; omega, hucapLe, hgcdEnd, by rw [htkL]; fperm hshr,
        fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout)⟩

private theorem lk_gcd_copy_view_wp {Γ : Env} (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {o dst : BitVec 64} {v mVal : Nat} {ms : BitVec 32} {md : BitVec 64}
    {ls dstXs : List (BitVec 64)} {G : Mem 64 → Prop} {m0 : Mem 64}
    {rs : List Ty} {J : Cont []} {Q : Post rs} {X : XPost}
    (hwf : lkNatViewBoundLe o v (some (ms, md, ls))) (_hmMax : mVal ≤ lkMaxMpzLimbs)
    (hlenLe : ls.length ≤ mVal) (hdstL : dstXs.length = mVal)
    (hm0 : (lkNatViewMem o (some (ms, md, ls)) ⋆ array64 dst dstXs ⋆ G) m0)
    (hJ : ∀ (outXs : List (BitVec 64)) (m' : Mem 64),
      outXs.length = mVal → limbsVal (outXs.take ls.length) = v →
      outXs[ls.length - 1]! ≠ 0#64 →
      (lkNatViewMem o (some (ms, md, ls)) ⋆ array64 dst outXs ⋆ G) m' → J () m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var o, Arg.imm 16#64, ())) (fun p =>
      .load i64 (Arg.var p.1) (fun d =>
        .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var dst, Arg.var d, Arg.var (BitVec.ofNat 64 ls.length), ())
          (fun _ => .jump J ())))) m0 := by
  obtain ⟨⟨_, _, _, _, hpos, htop, hval⟩, hlenMax⟩ := hwf
  have hnTo : (BitVec.ofNat 64 ls.length).toNat = ls.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMax; omega)]
  dsimp only [lkNatViewMem] at hm0
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_spec_md hCopy ?_; dsimp only [vals, Arg.val]
    refine ⟨dstXs, ls, cell (t := i32) (o + 12#64) ms ⋆ cell64 (o + 16#64) md ⋆ G,
      by rw [hnTo, hdstL]; exact hlenLe, by rw [hnTo]; exact Nat.le_refl _, by fperm hm0, ?_⟩
    intro m' hm'; rw [hnTo, List.take_length] at hm'; dsimp only [wp]
    refine hJ (ls ++ dstXs.drop ls.length) m'
      (by rw [List.length_append, List.length_drop, hdstL]; omega)
      (by rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hval])
      (by rw [getElem!_pos _ (ls.length - 1)
            (by rw [List.length_append, List.length_drop, hdstL]; omega),
            List.getElem_append_left (by omega)]
          simpa [getElem!_pos ls (ls.length - 1) (by omega)] using htop)
      (by dsimp only [lkNatViewMem]; fperm hm')

private theorem lk_nat_gcd_view_slow_wp (Γ : Env)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqViewSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
    (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop)
    (_haPos : 0 < aVal) (hbPos : 0 < bVal) (hneAB : aVal ≠ bVal)
    (haNe1 : a ≠ 1#64) (hbNe1 : b ≠ 1#64) (handEq0 : ((a &&& b) &&& 1#64) = 0#64)
    (hwfA : lkNatViewBoundLe a aVal va) (hwfB : lkNatViewBoundLe b bVal vb)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m)
    (hQ : ∀ p m', LkNatOutOom rt regs live rm (Nat.gcd aVal bVal) p
      (lkNatPairViewMem a b va vb ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_gcd.body (rt, pool, a, b, ()) m Q X := by
  dsimp only [Func.wp, lk_nat_gcd, lk_nat_gcd_body]
  have hDisj0 := lkNatPairView_disj_of_ne_val hwfA.1 hwfB.1 hneAB (by fperm hm)
  let nuVal : Nat := match va with | none => 1 | some (_, _, ls) => ls.length
  let nvVal : Nat := match vb with | none => 1 | some (_, _, ls) => ls.length
  have hnuPos : 0 < nuVal := by
    cases va with | none => exact Nat.zero_lt_one | some _ => exact hwfA.1.2.2.2.2.1
  have hnvPos : 0 < nvVal := by
    cases vb with | none => exact Nat.zero_lt_one | some _ => exact hwfB.1.2.2.2.2.1
  have hnuMax : nuVal ≤ lkMaxMpzLimbs := by
    cases va with | none => dsimp only [nuVal]; unfold lkMaxMpzLimbs; omega | some _ => exact hwfA.2
  have hnvMax : nvVal ≤ lkMaxMpzLimbs := by
    cases vb with | none => dsimp only [nvVal]; unfold lkMaxMpzLimbs; omega | some _ => exact hwfB.2
  let mVal := max nuVal nvVal
  have hmMax : mVal ≤ lkMaxMpzLimbs := Nat.max_le.mpr ⟨hnuMax, hnvMax⟩
  have hnuTo : (BitVec.ofNat 64 nuVal).toNat = nuVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnuMax; omega)]
  have hnvTo : (BitVec.ofNat 64 nvVal).toNat = nvVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnvMax; omega)]
  have hmTo : (BitVec.ofNat 64 mVal).toNat = mVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
  have hnuNe0 : BitVec.ofNat 64 nuVal ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnuTo] at this; change nuVal = 0 at this; omega
  have hnvNe0 : BitVec.ofNat 64 nvVal ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnvTo] at this; change nvVal = 0 at this; omega
  have hmNotGt : (0x0FFFFFFF#64 : BitVec 64).ult (BitVec.ofNat 64 mVal) = false := by
    unfold BitVec.ult; rw [hmTo]; unfold lkMaxMpzLimbs at hmMax
    simp [show ¬ 0x0FFFFFFF < mVal by omega]
  have hshlM : (BitVec.ofNat 64 mVal <<< (3 : BitVec 64)).toNat = mVal * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hmTo,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
  have hshl3M : ((3#64 * BitVec.ofNat 64 mVal) <<< (3 : BitVec 64)).toNat = (3 * mVal) * 8 := by
    have h3m : (3#64 * BitVec.ofNat 64 mVal).toNat = 3 * mVal := by
      rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl, hmTo,
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, h3m,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
  have hmShlNat : BitVec.ofNat 64 mVal <<< (3 : Nat) = BitVec.ofNat 64 (mVal * 8) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_shiftLeft, hmTo, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
        BitVec.toNat_ofNat])
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_spec_md hBeq ?_; dsimp only [vals, Arg.val]
    refine ⟨aVal, bVal, va, vb, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
      hwfA, hwfB, by fperm hm, ?_⟩
    simp only [hneAB, ↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 nuVal ∧ m0 = m)
        (fun _ ⟨nu0, ⟨⟩⟩ m0 ⟨hnu0, hm0⟩ => ?_) (fun Ju hJu => ?_)
      · dsimp only at hnu0; subst nu0; subst m0
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 nvVal ∧ m0 = m)
            (fun _ ⟨nv0, ⟨⟩⟩ m0 ⟨hnv0, hm0⟩ => ?_) (fun Jv hJv => ?_)
          · dsimp only at hnv0; subst nv0; subst m0
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 mVal ∧ m0 = m)
                (fun _ ⟨m0v, ⟨⟩⟩ m0 ⟨hm0v, hm0⟩ => ?_)
                (fun Jm hJm => by
                  by_cases hgt : nvVal < nuVal
                  · have hult : (BitVec.ofNat 64 nvVal).ult (BitVec.ofNat 64 nuVal) = true := by
                      unfold BitVec.ult; rw [hnuTo, hnvTo]; simp [hgt]
                    have hmax : mVal = nuVal := Nat.max_eq_left (by omega)
                    sym => fsteps; tactic => exact ⟨by simp [hmax], rfl⟩
                  · have hult : (BitVec.ofNat 64 nvVal).ult (BitVec.ofNat 64 nuVal) = false := by
                      unfold BitVec.ult; rw [hnuTo, hnvTo]; simp [hgt]
                    have hmax : mVal = nvVal := Nat.max_eq_right (by omega)
                    sym => fsteps; tactic => exact ⟨by simp [hmax], rfl⟩)
              dsimp only at hm0v; subst m0v; subst m0
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_spec_md hMalloc ?_; dsimp only [vals, Arg.val]
                refine ⟨regs, live, lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R,
                  by fperm hm, ?_⟩
                rintro up m1 (⟨rfl, _, hm1⟩ |
                  ⟨regs1, ucap, hgeom1, hupNe, hupMod, hucapGe, _, _, _, hucapFit, hupNone, hm1⟩)
                · sym => fsteps; ftactic =>
                    exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm1⟩
                · change (BitVec.ofNat 64 mVal <<< (3 : BitVec 64)).toNat ≤ ucap at hucapGe
                  rw [hshlM] at hucapGe; have hucapLe : ucap ≤ 2 ^ 64 := by omega
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec_md hMalloc ?_; dsimp only [vals, Arg.val]
                    refine ⟨regs1, AllocMap.insert live up ucap,
                      region up ucap ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R,
                      by fperm hm1, ?_⟩
                    rintro wp0 m2 (⟨rfl, _, hm2⟩ |
                      ⟨regs2, wcap, hgeom2, hwpNe, hwpMod, hwcapGe, _, _, _, hwcapFit, hwpNone,
                        hm2⟩)
                    · sym => fsteps_nogrp; ftactic =>
                        refine wp_call_spec_md hFree ?_; dsimp only [vals, Arg.val]
                        refine ⟨regs1, AllocMap.insert live up ucap,
                          lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R, ?_⟩
                        simp only [hupNe, ↓reduceIte]
                        refine ⟨ucap, AllocMap.insert_self live up ucap, by fperm hm2, ?_⟩
                        intro regs3 m3 hgeom3 hm3; dsimp only [wp]
                        rw [AllocMap.erase_insert_of_none hupNone] at hm3
                        exact hQ 0#64 m3 (Or.inl ⟨rfl, regs3,
                          sameRegionsGeom_trans hgeom1 hgeom3, by fperm hm3⟩)
                    · have hwpNeUp : wp0 ≠ up := fun heq => by
                        subst heq; rw [AllocMap.insert_self] at hwpNone; nomatch hwpNone
                      have hwpNoneLive : live wp0 = none := by
                        rwa [AllocMap.insert_ne live hwpNeUp] at hwpNone
                      change ((3#64 * BitVec.ofNat 64 mVal) <<< (3 : BitVec 64)).toNat ≤ wcap
                        at hwcapGe
                      rw [hshl3M] at hwcapGe; have hwcapLe : wcap ≤ 2 ^ 64 := by omega
                      obtain ⟨uXs0, huLen0, hm2a⟩ :=
                        region_split_array64 (p := up) (n := mVal) (cap := ucap)
                          (R := region wp0 wcap ⋆
                            MultiHeapInv rt regs2
                              (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
                            lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R)
                          hucapGe hucapLe (by fperm hm2)
                      obtain ⟨wXs3, hwLen3, hm2b⟩ :=
                        region_split_array64 (p := wp0) (n := 3 * mVal) (cap := wcap)
                          (R := array64 up uXs0 ⋆
                            region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
                            MultiHeapInv rt regs2
                              (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
                            lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R)
                          hwcapGe hwcapLe (by fperm hm2a)
                      clear hm2 hm2a hm1
                      let wXs0 := wXs3.take mVal
                      let qXs0 := (wXs3.drop mVal).take mVal
                      let rXs0 := wXs3.drop (mVal + mVal)
                      have hwL0 : wXs0.length = mVal := by
                        dsimp only [wXs0]; rw [List.length_take_of_le (by omega)]
                      have hqL0 : qXs0.length = mVal := by
                        dsimp only [qXs0]; rw [List.length_take_of_le (by simp [hwLen3]; omega)]
                      have hrL0 : rXs0.length = mVal := by
                        dsimp only [rXs0]; rw [List.length_drop, hwLen3]; omega
                      let qp := wp0 + BitVec.ofNat 64 (mVal * 8)
                      let rp := qp + BitVec.ofNat 64 (mVal * 8)
                      let FrameRest : Mem 64 → Prop :=
                        region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
                        region (wp0 + BitVec.ofNat 64 ((3 * mVal) * 8)) (wcap - (3 * mVal) * 8) ⋆
                        MultiHeapInv rt regs2
                          (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
                        lkRtMetaMem rt rm ⋆ R
                      let FrameBase : Mem 64 → Prop := FrameRest ⋆ lkNatPairViewMem a b va vb
                      have hm2c : (array64 up uXs0 ⋆ array64 wp0 wXs0 ⋆ array64 qp qXs0 ⋆
                          array64 rp rXs0 ⋆ FrameBase) m2 := by
                        have hsp : wXs3 = wXs0 ++ (qXs0 ++ rXs0) := by
                          dsimp only [wXs0, qXs0, rXs0]
                          rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
                        rw [hsp, array64_append, array64_append, hwL0, hqL0,
                          show BitVec.ofNat 64 (8 * mVal) = BitVec.ofNat 64 (mVal * 8) by
                            rw [Nat.mul_comm]] at hm2b
                        dsimp only [qp, rp, FrameBase, FrameRest]; fperm hm2b
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group
                          (fun _ m3 => ∃ uXs1 : List (BitVec 64), uXs1.length = mVal ∧
                            limbsVal (uXs1.take nuVal) = aVal ∧
                            (array64 up uXs1 ⋆ array64 wp0 wXs0 ⋆ array64 qp qXs0 ⋆
                             array64 rp rXs0 ⋆ FrameBase) m3)
                          (fun _ _ m3 ⟨uXs1, huL1, huVal1, hm3⟩ => ?_) (fun Ji hJi => ?_)
                        · sym => fsteps_nogrp; ftactic =>
                            refine wp_join_group
                              (fun _ m4 => ∃ wXs1 : List (BitVec 64), wXs1.length = mVal ∧
                                limbsVal (wXs1.take nvVal) = bVal ∧ wXs1[nvVal - 1]! ≠ 0#64 ∧
                                (array64 up uXs1 ⋆ array64 wp0 wXs1 ⋆ array64 qp qXs0 ⋆
                                 array64 rp rXs0 ⋆ FrameBase) m4)
                              (fun _ _ m4 ⟨wXs1, hwL1, hwVal1, hwTop1, hm4⟩ => ?_)
                              (fun Jj hJj => ?_)
                            · sym => fsteps_nogrp; ftactic =>
                                exact lk_gcd_while_view_wp hFree hCopy hDivMod hTrim hFinish
                                  (sameRegionsGeom_trans hgeom1 hgeom2) (by rw [hmShlNat])
                                  (by rw [hmShlNat]) hupNe hupMod hupNone hwpNe hwpNeUp hwpNoneLive
                                  hmMax (by rw [hnuTo]; exact hnuPos)
                                  (by rw [hnuTo]; exact Nat.le_max_left _ _)
                                  (by rw [hnvTo]; exact Nat.le_max_right _ _) huL1 hwL1 hqL0 hrL0
                                  (fun _ => by rw [hnvTo]; exact hwTop1)
                                  (by rw [hnuTo, hnvTo, huVal1, hwVal1])
                                  hucapGe hucapLe hwcapGe hwcapLe
                                  (by dsimp only [FrameBase, FrameRest, qp, rp] at hm4; fperm hm4)
                                  hQ
                            · cases vb with
                              | none =>
                                obtain ⟨_, _, hbSc, hbU⟩ := lkNatView_scalar_props_md hwfB.1
                                have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
                                have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := hbU
                                have hubNe0 : (b >>> (1 : BitVec 64)) ≠ 0#64 := fun hz => by
                                  rw [hz] at hshB; change 0 = bVal at hshB; omega
                                rcases wXs0 with _ | ⟨w0, wTail⟩
                                · simp at hwL0; omega
                                · rw [array64_cons] at hm3
                                  sym => fsteps; ftactic =>
                                    rename_i m4 hm4
                                    refine ⟨(b >>> 1) :: wTail, by simpa using hwL0,
                                      by dsimp only [nvVal]
                                         simpa [limbsVal, BitVec.ushiftRight_eq'] using hshB,
                                      by dsimp only [nvVal]
                                         simpa [BitVec.ushiftRight_eq'] using hubNe0,
                                      by rw [array64_cons]; fperm hm4⟩
                              | some tB =>
                                rcases tB with ⟨msB, mdB, lsB⟩
                                have hbEv : (b &&& 1#64) = 0#64 :=
                                  (isTaggedScalar_false_iff_and1_eq b).mp hwfB.1.2.1
                                have hmB3 := lkNatPairView_disj_of_ne_val hwfA.1 hwfB.1 hneAB
                                  (by dsimp only [FrameBase] at hm3; fperm hm3)
                                sym => fsteps_nogrp; ftactic =>
                                  refine lk_gcd_copy_view_wp hCopy hwfB hmMax
                                    (Nat.le_max_right _ _) hwL0 (by fperm hmB3)
                                    fun wXs1 m4 hwL1 hwVal1 hwTop1 hm4 => hJj () m4
                                      ⟨wXs1, hwL1, hwVal1, hwTop1, ?_⟩
                                  have hP := sep_mono (P := lkNatViewMem a va ⋆
                                      lkNatViewMem b (some (msB, mdB, lsB)))
                                    (P' := lkNatPairViewMem a b va (some (msB, mdB, lsB)))
                                    (fun _ h => Or.inr h) (by fperm hm4)
                                  dsimp only [FrameBase]; fperm hP
                        · cases va with
                          | none =>
                            obtain ⟨_, _, haSc, haU⟩ := lkNatView_scalar_props_md hwfA.1
                            have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
                            have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := haU
                            rcases uXs0 with _ | ⟨u0, uTail⟩
                            · simp at huLen0; omega
                            · rw [array64_cons] at hm2c
                              sym => fsteps; ftactic =>
                                rename_i m3 hm3
                                refine ⟨(a >>> 1) :: uTail, by simpa using huLen0,
                                  by dsimp only [nuVal]
                                     simpa [limbsVal, BitVec.ushiftRight_eq'] using hshA,
                                  by rw [array64_cons]; fperm hm3⟩
                          | some tA =>
                            rcases tA with ⟨msA, mdA, lsA⟩
                            have haEv : (a &&& 1#64) = 0#64 :=
                              (isTaggedScalar_false_iff_and1_eq a).mp hwfA.1.2.1
                            have hmA2 := lkNatPairView_disj_of_ne_val hwfA.1 hwfB.1 hneAB
                              (by dsimp only [FrameBase] at hm2c; fperm hm2c)
                            sym => fsteps_nogrp; ftactic =>
                              refine lk_gcd_copy_view_wp hCopy hwfA hmMax (Nat.le_max_left _ _)
                                huLen0 (by fperm hmA2)
                                fun uXs1 m3 huL1 huVal1 _ hm3 => hJi () m3 ⟨uXs1, huL1, huVal1, ?_⟩
                              have hP := sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆
                                  lkNatViewMem b vb)
                                (P' := lkNatPairViewMem a b (some (msA, mdA, lsA)) vb)
                                (fun _ h => Or.inr h) (by fperm hm3)
                              dsimp only [FrameBase]; fperm hP
          · cases vb with
            | none =>
              have hbOdd : (b &&& 1#64) ≠ 0#64 :=
                bne_iff_ne.mp (lkNatView_scalar_props_md hwfB.1).2.2.1
              sym => fsteps; tactic => exact ⟨rfl, rfl⟩
            | some tB =>
              rcases tB with ⟨msB, mdB, lsB⟩
              have hbEv : (b &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq b).mp hwfB.1.2.1
              have hmsEq : msB.setWidth 64 = BitVec.ofNat 64 lsB.length :=
                BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msB.isLt; omega),
                    hwfB.1.2.2.2.1, hnvTo])
              dsimp only [lkNatViewMem] at hDisj0
              sym => fsteps; tactic => exact ⟨hmsEq, rfl⟩
      · cases va with
        | none =>
          have haOdd : (a &&& 1#64) ≠ 0#64 :=
            bne_iff_ne.mp (lkNatView_scalar_props_md hwfA.1).2.2.1
          sym => fsteps; tactic => exact ⟨rfl, rfl⟩
        | some tA =>
          rcases tA with ⟨msA, mdA, lsA⟩
          have haEv : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp hwfA.1.2.1
          have hmsEq : msA.setWidth 64 = BitVec.ofNat 64 lsA.length :=
            BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega),
                hwfA.1.2.2.2.1, hnuTo])
          dsimp only [lkNatViewMem] at hDisj0
          sym => fsteps; tactic => exact ⟨hmsEq, rfl⟩

public section

/-! ## 2. Exact View-Preserving Specifications (`divmod`, `div`, `mod`, `gcd`) -/

@[expose] def lkNatDivModViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, a, b, wantMod, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      let resVal := if wantMod = 0#64 then aVal / bVal else aVal % bVal
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m', LkNatOutOom rt regs live rm resVal p (lkNatPairViewMem a b va vb ⋆ R) m' →
        Q (p, ()) m'

@[expose] def lkNatDivViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m', LkNatOutOom rt regs live rm (aVal / bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' →
        Q (p, ()) m'

@[expose] def lkNatModViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m', LkNatOutOom rt regs live rm (aVal % bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' →
        Q (p, ()) m'

@[expose] def lkNatGcdViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m', LkNatOutOom rt regs live rm (Nat.gcd aVal bVal) p
        (lkNatPairViewMem a b va vb ⋆ R) m' → Q (p, ()) m'

theorem lkNatDivModViewSpec_xfree : lkNatDivModViewSpec.XFree := by xfree
theorem lkNatDivViewSpec_xfree : lkNatDivViewSpec.XFree := by xfree
theorem lkNatModViewSpec_xfree : lkNatModViewSpec.XFree := by xfree
theorem lkNatGcdViewSpec_xfree : lkNatGcdViewSpec.XFree := by xfree

/-! ## 3. Real Compiled C0 WPs (`lk_nat_divmod`, `lk_nat_div`, `lk_nat_mod`, `lk_nat_gcd`) -/

theorem lk_nat_divmod_view_wp (Γ : Env)
    (hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqViewSpec) (hBle : Γ.Has "lk_nat_ble" lkNatBleViewSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatDivModViewSpec xs m Q X → Func.wp Γ lk_nat_divmod.body xs m Q X := by
  rintro ⟨rt, a, b, wantMod, ⟨⟩⟩ m Q X
    ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_divmod, lk_nat_divmod_body]
  by_cases hb0 : bVal = 0
  · have hbEq1 : b = 1#64 := (bv64_eq_one_iff_md hwfB.1).mpr hb0
    by_cases hwm : wantMod = 0#64
    · have hres0 : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = 0 := by simp [hwm, hb0]
      sym => fsteps; ftactic =>
        refine Or.inr ?_; unfold LkNatOut
        simp only [hres0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega, ↓reduceIte]
        exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
    · have hresA : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = aVal := by
        simp [hwm, hb0]
      cases va with
      | none =>
        obtain ⟨ha, haEq, haSc, _⟩ := lkNatView_scalar_props_md hwfA.1
        have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
        sym => fsteps; ftactic =>
          refine Or.inr ?_; unfold LkNatOut; simp only [hresA, ha, ↓reduceIte]
          exact ⟨haEq, regs, sameRegionsGeom_refl regs, by fperm hm⟩
      | some tA =>
        rcases tA with ⟨msA, mdA, lsA⟩
        have haEv : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp hwfA.1.2.1
        have hDisj := lkNatPairView_disj_of_ne_val hwfA.1 hwfB.1
          (by have := hwfA.1.1; omega) (by fperm hm)
        have hmA : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            lkNatViewMem a (some (msA, mdA, lsA)) ⋆ (lkNatViewMem b vb ⋆ R)) m := by fperm hDisj
        have hmA_open := hmA; dsimp only [lkNatViewMem] at hmA_open
        sym => fsteps_nogrp; ftactic =>
          refine lk_alloc_mpz_copy_view_wp hAllocLimbs hwfA hmA fun p m' hout => ?_
          refine hQ p m' (Or.inr ?_); rw [hresA]
          exact lkNatOut_mono_md (fun m0 h0 =>
            sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆ lkNatViewMem b vb)
              (fun _ h => Or.inr h) (by fperm h0)) hout
  · have hbNe1 : b ≠ 1#64 := fun h => hb0 ((bv64_eq_one_iff_md hwfB.1).mp h)
    have hbPos : 0 < bVal := Nat.pos_of_ne_zero hb0
    cases va with
    | none =>
      obtain ⟨ha, haEq, haSc, haU⟩ := lkNatView_scalar_props_md hwfA.1
      cases vb with
      | none =>
        obtain ⟨hb, _, hbSc, hbU⟩ := lkNatView_scalar_props_md hwfB.1
        have handNe0 : ((a &&& b) &&& 1#64) ≠ 0#64 := and_and_one_ne0_md haSc hbSc
        have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := haU
        have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := hbU
        have hubNe0 : (b >>> (1 : BitVec 64)) ≠ 0#64 := fun hz => by
          rw [hz] at hshB; change 0 = bVal at hshB; omega
        let resVal := if wantMod = 0#64 then aVal / bVal else aVal % bVal
        have hresLe : resVal ≤ lkMaxSmallNat := by
          dsimp only [resVal]; split
          · exact Nat.le_trans (Nat.div_le_self _ _) ha
          · exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hbPos)) hb
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 resVal ∧ m0 = m)
            (fun _ ⟨r, ⟨⟩⟩ m0 ⟨hr, hm0⟩ => ?_) (fun Jr hJr => ?_)
          · dsimp only at hr; subst r; subst m0
            sym => fsteps; ftactic =>
              refine Or.inr ?_; unfold LkNatOut
              simp only [show (if wantMod = 0#64 then aVal / bVal else aVal % bVal) ≤
                lkMaxSmallNat from hresLe, ↓reduceIte]
              exact ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩
          · by_cases hwm : wantMod = 0#64
            · have hresLt64 : resVal < 2 ^ 64 := by unfold lkMaxSmallNat at hresLe; omega
              have hdivEq : (a >>> (1 : BitVec 64)) / (b >>> (1 : BitVec 64)) =
                  BitVec.ofNat 64 resVal := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_udiv, hshA, hshB, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hresLt64]; simp [resVal, hwm]
              sym => fsteps; tactic => exact ⟨by simpa [BitVec.ushiftRight_eq'] using hdivEq, rfl⟩
            · have hresLt64 : resVal < 2 ^ 64 := by unfold lkMaxSmallNat at hresLe; omega
              have hmodEq : (a >>> (1 : BitVec 64)) % (b >>> (1 : BitVec 64)) =
                  BitVec.ofNat 64 resVal := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_umod, hshA, hshB, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hresLt64]; simp [resVal, hwm]
              sym => fsteps; tactic => exact ⟨by simpa [BitVec.ushiftRight_eq'] using hmodEq, rfl⟩
      | some tB =>
        have handEq0 : ((a &&& b) &&& 1#64) = 0#64 := and_and_one_eq0_right_md hwfB.1.2.1
        have hltAB : aVal < bVal := by have := hwfB.1.1; omega
        have hneAB : aVal ≠ bVal := by omega
        have hleAB : aVal ≤ bVal := by omega
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_spec_md hBeq ?_; dsimp only [vals, Arg.val]
          refine ⟨aVal, bVal, none, some tB,
            MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hwfA, hwfB, by fperm hm, ?_⟩
          simp only [hneAB, ↓reduceIte]
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_md hBle ?_; dsimp only [vals, Arg.val]
            refine ⟨aVal, bVal, none, some tB,
              MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hwfA, hwfB, by fperm hm, ?_⟩
            simp only [hleAB, ↓reduceIte]
            by_cases hwm : wantMod = 0#64
            · have hres0 : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = 0 := by
                simp [hwm, Nat.div_eq_of_lt hltAB]
              sym => fsteps; ftactic =>
                refine Or.inr ?_; unfold LkNatOut
                simp only [hres0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega, ↓reduceIte]
                exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
            · have hresA : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = aVal := by
                simp [hwm, Nat.mod_eq_of_lt hltAB]
              have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
              sym => fsteps; ftactic =>
                refine Or.inr ?_; unfold LkNatOut; simp only [hresA, ha, ↓reduceIte]
                exact ⟨haEq, regs, sameRegionsGeom_refl regs, by fperm hm⟩
    | some tA =>
      rcases tA with ⟨msA, mdA, lsA⟩
      have handEq0 : ((a &&& b) &&& 1#64) = 0#64 := and_and_one_eq0_left_md hwfA.1.2.1
      by_cases hgtAB : bVal < aVal
      · exact lk_nat_divmod_view_slow_wp Γ hBeq hBle hMalloc hFree hDivMod hFinish rt a b wantMod
          m Q X regs live rm aVal bVal msA mdA lsA vb R hbPos hgtAB hbNe1 handEq0 hwfA hwfB
          hm hQ
      · sym => fsteps_nogrp; ftactic =>
          refine wp_call_spec_md hBeq ?_; dsimp only [vals, Arg.val]
          refine ⟨aVal, bVal, some (msA, mdA, lsA), vb,
            MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hwfA, hwfB, by fperm hm, ?_⟩
          by_cases heq : aVal = bVal
          · simp only [heq, ↓reduceIte]
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_group
                (fun p m0 => p.1 = (if wantMod = 0#64 then 3#64 else 1#64) ∧ m0 = m)
                (fun _ ⟨r, ⟨⟩⟩ m0 ⟨hr, hm0⟩ => by
                  dsimp only [Blocks.get, wp, vals, Arg.val] at hr ⊢; subst r; subst m0
                  refine hQ _ m (Or.inr ?_); unfold LkNatOut
                  by_cases hwm : wantMod = 0#64
                  · have hdiv1 : aVal / bVal = 1 := by rw [heq, Nat.div_self hbPos]
                    simp only [hwm, ↓reduceIte, hdiv1,
                      show 1 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega]
                    exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
                  · have hmod0 : aVal % bVal = 0 := by rw [heq, Nat.mod_self]
                    simp only [hwm, ↓reduceIte, hmod0,
                      show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega]
                    exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩)
                (fun J1 hJ1 => by
                  by_cases hwm : wantMod = 0#64
                  · sym => fsteps; tactic => simp [hwm]
                  · sym => fsteps; tactic => simp [hwm])
          · simp only [heq, ↓reduceIte]
            have hle : aVal ≤ bVal := by omega
            have hltAB : aVal < bVal := by omega
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_spec_md hBle ?_; dsimp only [vals, Arg.val]
              refine ⟨aVal, bVal, some (msA, mdA, lsA), vb,
                MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hwfA, hwfB, by fperm hm, ?_⟩
              simp only [hle, ↓reduceIte]
              by_cases hwm : wantMod = 0#64
              · have hres0 : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = 0 := by
                  simp [hwm, Nat.div_eq_of_lt hltAB]
                sym => fsteps; ftactic =>
                  refine Or.inr ?_; unfold LkNatOut
                  simp only [hres0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega,
                    ↓reduceIte]
                  exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
              · have hresA : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = aVal := by
                  simp [hwm, Nat.mod_eq_of_lt hltAB]
                have haEv : (a &&& 1#64) = 0#64 :=
                  (isTaggedScalar_false_iff_and1_eq a).mp hwfA.1.2.1
                have hDisj := lkNatPairView_disj_of_ne_val hwfA.1 hwfB.1 heq (by fperm hm)
                have hmA : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
                    lkNatViewMem a (some (msA, mdA, lsA)) ⋆ (lkNatViewMem b vb ⋆ R)) m := by
                  fperm hDisj
                have hmA_open := hmA; dsimp only [lkNatViewMem] at hmA_open
                sym => fsteps_nogrp; ftactic =>
                  refine lk_alloc_mpz_copy_view_wp hAllocLimbs hwfA hmA fun p m' hout => ?_
                  refine hQ p m' (Or.inr ?_); rw [hresA]
                  exact lkNatOut_mono_md (fun m0 h0 =>
                    sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆ lkNatViewMem b vb)
                      (fun _ h => Or.inr h) (by fperm h0)) hout

theorem lk_nat_div_view_wp (Γ : Env) (hDivMod : Γ.Has "lk_nat_divmod" lkNatDivModViewSpec) :
    ∀ xs m Q X, lkNatDivViewSpec xs m Q X → Func.wp Γ lk_nat_div.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X
    ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_div, lk_nat_div_body]
  refine wp_call_spec_md hDivMod ?_; dsimp only [vals, Arg.val, lkNatDivModViewSpec]
  exact ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm,
    fun p m' hout => by dsimp only [wp]; exact hQ p m' (by simpa using hout)⟩

theorem lk_nat_mod_view_wp (Γ : Env) (hDivMod : Γ.Has "lk_nat_divmod" lkNatDivModViewSpec) :
    ∀ xs m Q X, lkNatModViewSpec xs m Q X → Func.wp Γ lk_nat_mod.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X
    ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_mod, lk_nat_mod_body]
  refine wp_call_spec_md hDivMod ?_; dsimp only [vals, Arg.val, lkNatDivModViewSpec]
  exact ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm,
    fun p m' hout => by dsimp only [wp]; exact hQ p m' (by simpa using hout)⟩

theorem lk_nat_gcd_view_wp (Γ : Env)
    (hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqViewSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatGcdViewSpec xs m Q X → Func.wp Γ lk_nat_gcd.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_gcd, lk_nat_gcd_body]
  by_cases ha0 : aVal = 0
  · have haEq1 : a = 1#64 := (bv64_eq_one_iff_md hwfA.1).mpr ha0
    have hgcdB : Nat.gcd aVal bVal = bVal := by rw [ha0, Nat.gcd_zero_left]
    cases vb with
    | none =>
      obtain ⟨hb, hbEq, hbSc, _⟩ := lkNatView_scalar_props_md hwfB.1
      have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
      sym => fsteps; ftactic =>
        refine Or.inr ?_; unfold LkNatOut; simp only [hgcdB, hb, ↓reduceIte]
        exact ⟨hbEq, regs, sameRegionsGeom_refl regs, by fperm hm⟩
    | some tB =>
      rcases tB with ⟨msB, mdB, lsB⟩
      have hbEv : (b &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq b).mp hwfB.1.2.1
      have hDisj := lkNatPairView_disj_of_ne_val hwfA.1 hwfB.1
        (by have := hwfB.1.1; omega) (by fperm hm)
      have hmB : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          lkNatViewMem b (some (msB, mdB, lsB)) ⋆ (lkNatViewMem a va ⋆ R)) m := by fperm hDisj
      have hmB_open := hmB; dsimp only [lkNatViewMem] at hmB_open
      sym => fsteps_nogrp; ftactic =>
        refine lk_alloc_mpz_copy_view_wp hAllocLimbs hwfB hmB fun p m' hout => ?_
        refine hQ p m' (Or.inr ?_); rw [hgcdB]
        exact lkNatOut_mono_md (fun m0 h0 =>
          sep_mono (P := lkNatViewMem a va ⋆ lkNatViewMem b (some (msB, mdB, lsB)))
            (fun _ h => Or.inr h) (by fperm h0)) hout
  · have haNe1 : a ≠ 1#64 := fun h => ha0 ((bv64_eq_one_iff_md hwfA.1).mp h)
    have haPos : 0 < aVal := Nat.pos_of_ne_zero ha0
    by_cases hb0 : bVal = 0
    · have hbEq1 : b = 1#64 := (bv64_eq_one_iff_md hwfB.1).mpr hb0
      have hgcdA : Nat.gcd aVal bVal = aVal := by rw [hb0, Nat.gcd_zero_right]
      cases va with
      | none =>
        obtain ⟨ha, haEq, haSc, _⟩ := lkNatView_scalar_props_md hwfA.1
        have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
        sym => fsteps; ftactic =>
          refine Or.inr ?_; unfold LkNatOut; simp only [hgcdA, ha, ↓reduceIte]
          exact ⟨haEq, regs, sameRegionsGeom_refl regs, by fperm hm⟩
      | some tA =>
        rcases tA with ⟨msA, mdA, lsA⟩
        have haEv : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp hwfA.1.2.1
        have hDisj := lkNatPairView_disj_of_ne_val hwfA.1 hwfB.1
          (by have := hwfA.1.1; omega) (by fperm hm)
        have hmA : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            lkNatViewMem a (some (msA, mdA, lsA)) ⋆ (lkNatViewMem b vb ⋆ R)) m := by fperm hDisj
        have hmA_open := hmA; dsimp only [lkNatViewMem] at hmA_open
        sym => fsteps_nogrp; ftactic =>
          refine lk_alloc_mpz_copy_view_wp hAllocLimbs hwfA hmA fun p m' hout => ?_
          refine hQ p m' (Or.inr ?_); rw [hgcdA]
          exact lkNatOut_mono_md (fun m0 h0 =>
            sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆ lkNatViewMem b vb)
              (fun _ h => Or.inr h) (by fperm h0)) hout
    · have hbNe1 : b ≠ 1#64 := fun h => hb0 ((bv64_eq_one_iff_md hwfB.1).mp h)
      have hbPos : 0 < bVal := Nat.pos_of_ne_zero hb0
      by_cases hbothSc : va = none ∧ vb = none
      · obtain ⟨rfl, rfl⟩ := hbothSc
        obtain ⟨ha, _, haSc, haU⟩ := lkNatView_scalar_props_md hwfA.1
        obtain ⟨hb, _, hbSc, hbU⟩ := lkNatView_scalar_props_md hwfB.1
        have handNe0 : ((a &&& b) &&& 1#64) ≠ 0#64 := and_and_one_ne0_md haSc hbSc
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun st => (st.1, st.2, ())) (fun st => st.2.toNat)
            (fun st => st.1.toNat ≤ lkMaxSmallNat ∧ st.2.toNat ≤ lkMaxSmallNat ∧
              Nat.gcd st.1.toNat st.2.toNat = Nat.gcd aVal bVal)
            (fun _ => emp) (fun m' => m' = m)
            (fun _L hL => by
              dsimp only [wp, vals, Arg.val]
              exact hL (a >>> 1, b >>> 1) m
                ⟨by rw [show (a >>> 1).toNat = aVal from haU]; exact ha,
                 by rw [show (b >>> 1).toNat = bVal from hbU]; exact hb,
                 by rw [show (a >>> 1).toNat = aVal from haU,
                      show (b >>> 1).toNat = bVal from hbU]⟩ (by rw [emp_sep]))
            fun _L ⟨u, v⟩ mL ⟨huLe, hvLe, hgcdL⟩ hmL ih => ?_
          rw [emp_sep] at hmL; subst mL; dsimp only [Blocks.get] at huLe hvLe hgcdL ⊢
          by_cases hv0 : v = 0#64
          · have hgcdU : Nat.gcd aVal bVal = u.toNat := by rw [← hgcdL, hv0]; simp
            sym => fsteps; ftactic =>
              refine Or.inr ?_; unfold LkNatOut; simp only [hgcdU, huLe, ↓reduceIte]
              exact ⟨by change (u <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = _
                        rw [BitVec.ofNat_toNat]; rfl,
                regs, sameRegionsGeom_refl regs, by fperm hm⟩
          · have hvPos : 0 < v.toNat := Nat.pos_of_ne_zero fun h =>
              hv0 (BitVec.eq_of_toNat_eq h)
            sym => fsteps; ftactic =>
              refine ih (v, u % v) m
                (by dsimp only; rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hvPos)
                ⟨hvLe, by rw [BitVec.toNat_umod]
                          exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hvPos)) hvLe,
                 by rw [BitVec.toNat_umod, nat_gcd_mod_step_md, hgcdL]⟩ (by rw [emp_sep])
      · have handEq0 : ((a &&& b) &&& 1#64) = 0#64 := by
          cases va with
          | some _ => exact and_and_one_eq0_left_md hwfA.1.2.1
          | none =>
            cases vb with
            | none => exact absurd ⟨rfl, rfl⟩ hbothSc
            | some _ => exact and_and_one_eq0_right_md hwfB.1.2.1
        by_cases heq : aVal = bVal
        · have hgcdA : Nat.gcd aVal bVal = aVal := by rw [heq, Nat.gcd_self]
          cases va with
          | none =>
            exfalso; cases vb with
            | none => exact hbothSc ⟨rfl, rfl⟩
            | some _ => have := hwfA.1.1; have := hwfB.1.1; omega
          | some tA =>
            rcases tA with ⟨msA, mdA, lsA⟩
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_spec_md hBeq ?_; dsimp only [vals, Arg.val]
              refine ⟨aVal, bVal, some (msA, mdA, lsA), vb,
                MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hwfA, hwfB, by fperm hm, ?_⟩
              simp only [heq, ↓reduceIte]
              rcases sep_or_l_md (by fperm hm :
                (lkNatPairViewMem a b (some (msA, mdA, lsA)) vb ⋆
                  (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAl | hDj
              · rw [sep_pure_l, sep_pure_l] at hAl; obtain ⟨rfl, rfl, hmA0⟩ := hAl
                have hmA : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
                    lkNatViewMem a (some (msA, mdA, lsA)) ⋆ R) m := by fperm hmA0
                have hmA_open := hmA; dsimp only [lkNatViewMem] at hmA_open
                sym => fsteps_nogrp; ftactic =>
                  refine lk_alloc_mpz_copy_view_wp hAllocLimbs hwfA hmA fun p m' hout => ?_
                  refine hQ p m' (Or.inr ?_); rw [hgcdA]
                  exact lkNatOut_mono_md (fun m0 h0 =>
                    sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
                      (fun _ h => Or.inl ⟨rfl, rfl, h⟩) h0) hout
              · have hmA : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
                    lkNatViewMem a (some (msA, mdA, lsA)) ⋆ (lkNatViewMem b vb ⋆ R)) m := by
                  fperm hDj
                have hmA_open := hmA; dsimp only [lkNatViewMem] at hmA_open
                sym => fsteps_nogrp; ftactic =>
                  refine lk_alloc_mpz_copy_view_wp hAllocLimbs hwfA hmA fun p m' hout => ?_
                  refine hQ p m' (Or.inr ?_); rw [hgcdA]
                  exact lkNatOut_mono_md (fun m0 h0 =>
                    sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆ lkNatViewMem b vb)
                      (fun _ h => Or.inr h) (by fperm h0)) hout
        · exact lk_nat_gcd_view_slow_wp Γ hBeq hMalloc hFree hCopy hDivMod hTrim hFinish rt pool
            a b m Q X regs live rm aVal bVal va vb R haPos hbPos heq haNe1 hbNe1 handEq0 hwfA
            hwfB hm hQ

/-! ## 4. Direct `LkTwoZoneExtInv` Lifts (`div`, `mod`, `gcd`) -/

/-- Lift `lkNatDivViewSpec` onto `LkTwoZoneExtInv` + `LkFreshMpzStep` (inductively closed on
`LkHeapMpzBoundLe` and preserving strict `limbLenNat (aVal / bVal) < lkMaxMpzLimbs` whenever
`LkHeapMpzBoundWf H` holds!). -/
theorem lkAlg_natDiv_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (aVal / bVal) →
      (LkHeapMpzBoundWf H → limbLenNat (aVal / bVal) < lkMaxMpzLimbs) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatDivViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le hmpz ha hb hm
  have hLimA := limbLenNat_of_liveNat_le_md hmpz ha
  have hResLe : limbLenNat (aVal / bVal) ≤ lkMaxMpzLimbs :=
    Nat.le_trans (limbLenNat_mono_md (Nat.div_le_self aVal bVal)) hLimA
  have hResLt : LkHeapMpzBoundWf H → limbLenNat (aVal / bVal) < lkMaxMpzLimbs := fun hStrict =>
    Nat.lt_of_le_of_lt (limbLenNat_mono_md (Nat.div_le_self aVal bVal))
      (limbLenNat_of_liveNat_md hStrict ha)
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (aVal / bVal) p m' (fun _ => hResLe) hout
  exact hQ p H' m' hStep hResLt hm'

/-- Lift `lkNatModViewSpec` onto `LkTwoZoneExtInv` + `LkFreshMpzStep` (inductively closed on
`LkHeapMpzBoundLe` and preserving strict `limbLenNat (aVal % bVal) < lkMaxMpzLimbs` whenever
`LkHeapMpzBoundWf H` holds!). -/
theorem lkAlg_natMod_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (aVal % bVal) →
      (LkHeapMpzBoundWf H → limbLenNat (aVal % bVal) < lkMaxMpzLimbs) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatModViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le hmpz ha hb hm
  have hLimA := limbLenNat_of_liveNat_le_md hmpz ha
  have hResLe : limbLenNat (aVal % bVal) ≤ lkMaxMpzLimbs :=
    Nat.le_trans (limbLenNat_mono_md (Nat.mod_le aVal bVal)) hLimA
  have hResLt : LkHeapMpzBoundWf H → limbLenNat (aVal % bVal) < lkMaxMpzLimbs := fun hStrict =>
    Nat.lt_of_le_of_lt (limbLenNat_mono_md (Nat.mod_le aVal bVal))
      (limbLenNat_of_liveNat_md hStrict ha)
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (aVal % bVal) p m' (fun _ => hResLe) hout
  exact hQ p H' m' hStep hResLt hm'

/-- Lift `lkNatGcdViewSpec` onto `LkTwoZoneExtInv` + `LkFreshMpzStep` (inductively closed on
`LkHeapMpzBoundLe` and preserving strict `limbLenNat (Nat.gcd aVal bVal) < lkMaxMpzLimbs` whenever
`LkHeapMpzBoundWf H` holds!). -/
theorem lkAlg_natGcd_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (Nat.gcd aVal bVal) →
      (LkHeapMpzBoundWf H → limbLenNat (Nat.gcd aVal bVal) < lkMaxMpzLimbs) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatGcdViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le hmpz ha hb hm
  have hLimA := limbLenNat_of_liveNat_le_md hmpz ha
  have hLimB := limbLenNat_of_liveNat_le_md hmpz hb
  have hGcdLe : Nat.gcd aVal bVal ≤ max aVal bVal := by
    by_cases ha0 : aVal = 0
    · rw [ha0, Nat.gcd_zero_left]; exact Nat.le_max_right _ _
    · exact Nat.le_trans (Nat.gcd_le_left bVal (Nat.pos_of_ne_zero ha0)) (Nat.le_max_left _ _)
  have hResLe : limbLenNat (Nat.gcd aVal bVal) ≤ lkMaxMpzLimbs := by
    by_cases hab : aVal ≤ bVal
    · rw [Nat.max_eq_right hab] at hGcdLe
      exact Nat.le_trans (limbLenNat_mono_md hGcdLe) hLimB
    · rw [Nat.max_eq_left (by omega)] at hGcdLe
      exact Nat.le_trans (limbLenNat_mono_md hGcdLe) hLimA
  have hResLt : LkHeapMpzBoundWf H → limbLenNat (Nat.gcd aVal bVal) < lkMaxMpzLimbs :=
    fun hStrict => by
      by_cases hab : aVal ≤ bVal
      · rw [Nat.max_eq_right hab] at hGcdLe
        exact Nat.lt_of_le_of_lt (limbLenNat_mono_md hGcdLe) (limbLenNat_of_liveNat_md hStrict hb)
      · rw [Nat.max_eq_left (by omega)] at hGcdLe
        exact Nat.lt_of_le_of_lt (limbLenNat_mono_md hGcdLe) (limbLenNat_of_liveNat_md hStrict ha)
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (Nat.gcd aVal bVal) p m' (fun _ => hResLe) hout
  exact hQ p H' m' hStep hResLt hm'

end

/-! ## 5. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 lkNatDivModViewSpec
#assert_std3 lkNatDivViewSpec
#assert_std3 lkNatModViewSpec
#assert_std3 lkNatGcdViewSpec
#assert_std3 lkNatDivModViewSpec_xfree
#assert_std3 lkNatDivViewSpec_xfree
#assert_std3 lkNatModViewSpec_xfree
#assert_std3 lkNatGcdViewSpec_xfree
#assert_std3 lk_nat_divmod_view_wp
#assert_std3 lk_nat_div_view_wp
#assert_std3 lk_nat_mod_view_wp
#assert_std3 lk_nat_gcd_view_wp
#assert_std3 lkAlg_natDiv_twoZoneExt
#assert_std3 lkAlg_natMod_twoZoneExt
#assert_std3 lkAlg_natGcd_twoZoneExt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzDiv
