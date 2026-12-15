/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtBody
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium Conjugation & `Re`/`Im`/`Abs2`
(`Flint/Proofs/CaSqrt.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `6` functions of `Flint/Src/Ca.lean` (Fns 29–34):
`ca_conj_ext_gen`, `ca_eval_mpoly_ca`, `ca_conj`, `ca_re`, `ca_im`, `ca_abs2`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem region144_to_caFullSlot {p : BitVec 64} {m : Mem 64} (hm : region p 144 m) :
    CaFullSlot p m := caHdrSlot_to_caFullSlot hm

public section

/-! ## 4. `ca_conj_wp` (Fn 31) -/


private theorem caConj_nf_rdAt {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st' : PoolState} {ar' : ArenaState} {cs' : CaCtxState} {fi : Nat} {poly : FmpqPoly}
    {zcs : FmpzPoly} {den : Nat} {R F' : Mem 64 → Prop} {m' : Mem 64}
    (hdenPos : 0 < den) (hzNorm : zPolyIsNormal zcs) (hzNil : zcs = [] → den = 1)
    (hzGcd : zcs ≠ [] → Nat.gcd (zPolyContent zcs) den = 1) (hPofZ : poly = qPolyOfZPoly zcs den)
    (h : (CaCtxFullAt L ctx st' ar' cs' ⋆
      CaUnaryPre L st' cs' resPtr xPtr (.nf fi poly) R ⋆ F') m') :
    ∃ (mS : Mem 64) (cPtr hdH : BitVec 64) (hs tail : List (BitVec 64)),
      memSub mS m' ∧ hs.length = zcs.length ∧ hs.length + tail.length < 2 ^ 58 ∧
      BigIntListDenotes st' hs zcs ∧ BigInt.Denotes st' hdH (den : Int) ∧
      (cell64 (xPtr + 32#64) cPtr ⋆ cell64 (xPtr + 40#64) hdH ⋆
       cell64 (xPtr + 48#64) (BitVec.ofNat 64 zcs.length) ⋆
       cell64 (xPtr + 56#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
       array64 cPtr (hs ++ tail)) mS := by
  obtain ⟨mL, _, rfl, hdF', hL, _⟩ := sep_iff.mp h
  obtain ⟨mCtx, mU, rfl, hdU, hCtx, hU⟩ := sep_iff.mp hL
  have hRd := caReadable_to_caReads_full (R := fun _ => True)
    (sep_iff.mpr ⟨mCtx, mU, rfl, hdU, hCtx, ⟨caUnaryPre_to_readable hU, True.intro⟩⟩)
  obtain ⟨mS, hS, zcs', den', hdp', hzn', hni', hgc', hp', cP, hdH, hs, tail, _, hsl, htl, hld,
    hdh, hCells⟩ := hRd.2.2.2
  obtain ⟨rfl, rfl⟩ := fmpqPoly_canonical_unique hdp' hdenPos hzn' hzNorm hni' hzNil hgc' hzGcd
    (hp'.symm.trans hPofZ)
  refine ⟨mS, cP, hdH, hs, tail, memSub_trans hS (memSub_union_left hdF'), hsl, htl, hld, hdh, ?_⟩
  simpa only [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide,
    show (32#64 : BitVec 64) + 16#64 = 48#64 by decide,
    show (32#64 : BitVec 64) + 24#64 = 56#64 by decide] using hCells

private theorem caConj_binPre_self {L : CaCtxLayout} {ctx p q : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 e2 : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullAt st q e2 ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs p p q e1 e2 (CaFullAt st q e2 ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e1 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (fperm% hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (fperm% hR))⟩

private theorem caConj_eval_mpoly_pre {L : CaCtxLayout} {ctx resPtr xPtr dst cgens pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {Nx Dx P : FmpzMpoly}
    {cvals : List CaElemRef} {R F : Mem 64 → Prop} {m : Mem 64}
    (hSel : (pPtr = xPtr + 64#64 ∧ P = Nx) ∨ (pPtr = xPtr + 104#64 ∧ P = Dx))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullArrayAt st cgens cvals ⋆
      CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullArrayAt st cgens cvals ⋆
      (fun mR => MpolySrcReads L st cs mR pPtr P ∧
        (CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ F) mR)) m := by
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp (fperm% hm :
    ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullArrayAt st cgens cvals) ⋆
      (CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ F)) m)
  have hSrc : MpolySrcReads L st cs mR pPtr P := by
    obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp hR
    exact Or.inr ⟨xPtr, fi, Nx, Dx,
      CaReadable.mono_mem (memSub_union_left hdU) (caUnaryPre_to_readable hU), hSel⟩
  have ht : ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullArrayAt st cgens cvals) ⋆
      (fun mR => MpolySrcReads L st cs mR pPtr P ∧
        (CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ F) mR)) m :=
    sep_iff.mpr ⟨mL, mR, hu, hd, hL, ⟨hSrc, hR⟩⟩
  fperm ht

private theorem ca_conj_wp_nf (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hConjGen : Γ.Has "ca_conj_ext_gen" caConjExtGenFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {fi : Nat} {poly : FmpqPoly} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hwfX : CaElemWf cs (.nf fi poly))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.nf fi poly) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx (.nf fi poly)) = 1 →
          caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ z : CComplex, caDen cs.toRef (.nf fi poly) = some z → True →
          caDen cs'.toRef xr = some (CComplex.cConj z)) →
        ((∃ tag, CaElemRef.nf fi poly = .special tag) → ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_conj.body (ctx, resPtr, xPtr, ()) m Q X := by
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack hm).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  have hRdX : CaReads st m xPtr (.nf fi poly) := by
    obtain ⟨mCtx, mU, hu, hd, hCtx, hU⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full (R := fun _ => True)
      (sep_iff.mpr ⟨mCtx, mU, hu, hd, hCtx, ⟨caUnaryPre_to_readable hU, True.intro⟩⟩)
  dsimp only [Func.wp, ca_conj, ca_conj_body]
  fsteps_straight
  refine wp_join0 (fun _ => False) (fun _ _ h => False.elim h) (fun _ _ => ?_)
  rcases hwfX with ⟨hfiLt, ⟨ext0, nfMod, hGetF⟩, hpolyNorm⟩
  have hfiNe0 : BitVec.ofNat 64 fi ≠ 0#64 := fun h => by
    have hfl : cs.fields.length < 2 ^ 64 := by
      rcases hcsWf.1 with ⟨_, _, _, _, _, _, hfc, _⟩; have := hcsWf.2.2.1; omega
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
    subst h1; rw [hcsWf.2.2.2.2.1] at hGetF; cases hGetF
  obtain ⟨_, hUnp⟩ := caCtxFullAt_unpack hm
  obtain ⟨Ff, hFld0⟩ := caFieldArrayAt_split_elem_sq hfiLt
    (fperm% hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  have hFldEq : cs.fields[fi]'hfiLt = .nf ext0 nfMod :=
    Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
  rw [hFldEq] at hFld0
  obtain ⟨mF, mOF, huF, hdF, ⟨extPtr, hFCells⟩, hOF⟩ := sep_iff.mp hFld0
  have hFFlat := sep_iff.mpr ⟨mF, mOF, huF, hdF, hFCells, hOF⟩
  have hExtWf := hcsWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt)
  rw [hFldEq] at hExtWf
  obtain ⟨_, z0, e0, hGetE0, hE0Kind, _, _, _⟩ := hExtWf.2
  obtain
    ⟨_, _, zcs, den, hdenPos, hzNorm, hzNil, hzGcd, hPofZ, _, _, _, _, _, _, htotLt0, _, _, _⟩ :=
      hRdX.2.2.2
  have hmKeep : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.nf fi poly) R) m :=
    hm
  have hRdAt := fun {st' ar' cs' F' m'} h =>
    caConj_nf_rdAt (L := L) (ctx := ctx) (resPtr := resPtr) (xPtr := xPtr) (fi := fi) (R := R)
      (st' := st') (ar' := ar') (cs' := cs') (F' := F') (m' := m')
      hdenPos hzNorm hzNil hzGcd hPofZ h
  fsteps_straight; refine wp_ld hRdX.2.1 ?_; fguard
  fsteps_straight; refine wp_ld hRdX.1 ?_; fguard
  fsteps_straight; refine wp_ld (caCtxFullAt_load_fields hmKeep) ?_
  fsteps_straight; refine wp_ld hRdX.1 ?_; fsteps_straight
  rw [show BitVec.ofNat 64 fi * 96 = BitVec.ofNat 64 (96 * fi) from bv64_mul_96_eq fi]
  refine wp_ld (caCtxFullAt_load_poly hmKeep) ?_
  fsteps_straight; refine wp_ld (caCtxFullAt_load_arena hmKeep) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hFFlat)) ?_; fguard; fsteps_straight
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hmKeep
    (fun cg ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (fperm% hm1) (fun acc ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (fperm% hm2) (fun cc ar3 m3 har3 hExt3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (fperm% hm3) (fun denC ar4 m4 har4 hExt4 hm4 => ?_)
  have hExt04 :=
    ArenaState.Extends.trans hExt1
      (ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4))
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (PP : Mem 64 → Prop)
    (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ PP ⋆ CaUnaryPre L st' cs' resPtr xPtr (.nf fi poly) R) m' →
        Q (0#64, ()) m' :=
    fun st' ar' cs' PP m' hSt' hm' => by
      fsep_apply [caUnaryPre_to_caFullSlot] at hm'
      exact hFail st' ar' cs' PP m' hSt' (fperm% hm')
  have hFailA : Q (0#64, ()) m4 :=
    hFailU st ar4 cs _ m4 (CaStep.of_arena hst har4 hExt04) (fperm% hm4)
  fguard_ok hFailA => h1Nz
  fguard_ok hFailA => h2Nz
  fguard_ok hFailA => h3Nz
  fguard_ok hFailA => h4Nz
  simp only [h1Nz, h2Nz, h3Nz, h4Nz, ↓reduceIte] at hm4
  fsep_apply! [region144_to_caFullSlot] at hm4
  have hExt0Lt : ext0 < cs.exts.length := (List.getElem?_eq_some_iff.mp hGetE0).1
  have hExt0Bv : (BitVec.ofNat 64 ext0).toNat = ext0 := by
    rcases hcsWf.1 with ⟨_, _, _, _, _, hec, _, _⟩; have := hcsWf.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨_, hU4⟩ :=
    caCtxFullAt_unpack (fperm% hm4 : (CaCtxFullAt L ctx st ar4 cs ⋆ _) m4)
  obtain ⟨_, hF4⟩ := caFieldArrayAt_split_elem_sq hfiLt
    (fperm% hU4 : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m4)
  rw [hFldEq] at hF4
  obtain ⟨mF4, mO4, hu4, hd4, ⟨ep4, hC4⟩, hO4⟩ := sep_iff.mp hF4
  have hFlat4 := sep_iff.mpr ⟨mF4, mO4, hu4, hd4, hC4, hO4⟩
  have hldExt0 : loadVal m4 i64 (ep4 + 0#64) = some (BitVec.ofNat 64 ext0) := by
    have h := loadVal_array64 (i := 0) (by simp : 0 < [BitVec.ofNat 64 ext0].length)
      (fperm% hFlat4 : (array64 ep4 [BitVec.ofNat 64 ext0] ⋆ _) m4)
    simpa only [Nat.mul_zero, List.getElem_cons_zero] using h
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hFlat4)) ?_; fsteps_straight
  rw [show ep4 + (0 : BitVec 64) * 8 = ep4 + 0#64 by bv_normalize]
  refine wp_ld hldExt0 ?_; fsteps_straight
  refine wp_call_spec hConjGen ?_; dsimp only [vals, Arg.val]
  refine
    ⟨L, st, ar4, cs, e0, _, hst, har4, by rw [hExt0Bv]; exact hGetE0, fperm% hm4,
    fun rcG stG arG csG cgE mG hrcG hStepG => ?_⟩
  dsimp only; refine ⟨fun h1G hwfCg hscCg hDenCg hmG => ?_, fun h0G hmG => ?_⟩
  · subst h1G; fguard; fsteps_straight
    have hStep0G := CaStep.trans (CaStep.of_arena hst har4 hExt04) hStepG
    have hcsGWf : csG.Wf L :=
      (caCtxFullAt_unpack (fperm% hmG : (CaCtxFullAt L ctx stG arG csG ⋆ _) mG)).1
    have hmG1 := sep_mono (P' := CaUnaryPre L stG csG resPtr xPtr (.nf fi poly) R)
      (fun _ h => caUnaryPre_mono hStepG.2.1 hStepG.2.2.2.2.1 h)
      (fperm% hmG : (CaUnaryPre L st cs resPtr xPtr (.nf fi poly) R ⋆ _) mG)
    obtain ⟨mSG, cPG, _, hsG, tailG, hSG, hslG, htlG, hldG, _, hCellsG⟩ :=
      hRdAt (m' := mG) (fperm% hmG1)
    have hzcsLt : zcs.length < 2 ^ 58 := by omega
    have hzcsNat : (BitVec.ofNat 64 zcs.length).toNat = zcs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine wp_ld (loadVal_of_memSub hSG (loadVal_cell64 (fperm% hCellsG))) ?_
    fguard => hlen0 hlenNz
    · have hzEmpty : zcs = [] := by
        have := congrArg BitVec.toNat hlen0; rw [hzcsNat] at this
        exact List.eq_nil_of_length_eq_zero this
      have hPolyEmpty : poly = [] := by rw [hPofZ, hzEmpty]; rfl
      fsep_apply [caUnaryPre_to_caFullSlot] at hmG1
      fsteps_straight
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stG, arG, csG, _, hStep0G.1, hStep0G.2.2.1, fperm% hmG1,
        fun arZ mZ harZ hExtZ hmZ => ?_⟩
      dsimp only; fsteps_straight
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mZ)
        (P := CaFullAt stG cg cgE ⋆ CaFullSlot acc ⋆ CaFullSlot cc ⋆ CaFullSlot denC) harZ
        (fperm% hmZ)
      refine (hQ 1#64 stG arF csG (.rat 0) mZ (Or.inr rfl)
        (CaStep.trans hStep0G
          (CaStep.of_arena hStep0G.1 harF (ArenaState.Extends.trans hExtZ hExtF)))).1 rfl
        trivial (fun _ => caFieldScale_zero hcsGWf) (fun z hz _ => ?_)
        (fun ⟨_, h⟩ => nomatch h) (fperm% hmF)
      simp only
        [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some, hPolyEmpty,
          evalQPolyC] at hz
      have := Option.some.inj hz; subst this
      simp only [caDen, CReal.ofRat_zero]; congr 1
      apply CComplex.ext <;> dsimp only [CComplex.cConj] <;> grind
    · have hzPos : 0 < zcs.length := Nat.pos_of_ne_zero (fun h => hlenNz (by rw [h]))
      have hlastBv : BitVec.ofNat 64 zcs.length - 1 = BitVec.ofNat 64 (zcs.length - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hzcsNat]; exact hzPos)), hzcsNat,
          show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
      have hldLast : loadVal mG i64 (cPG + BitVec.ofNat 64 (8 * (zcs.length - 1))) =
        some (hsG[zcs.length - 1]'(by omega)) := by
        have h :=
          loadVal_array64 (i := zcs.length - 1)
            (by simp; omega : zcs.length - 1 < (hsG ++ tailG).length)
          (fperm% hCellsG : (array64 cPG (hsG ++ tailG) ⋆ _) mSG)
        rw [List.getElem_append_left (by omega)] at h; exact loadVal_of_memSub hSG h
      fsteps_straight
      refine wp_ld (loadVal_of_memSub hSG (loadVal_cell64 (fperm% hCellsG))) ?_; fsteps_straight
      refine wp_ld (loadVal_of_memSub hSG (loadVal_cell64 (fperm% hCellsG))) ?_; fsteps_straight
      rw [hlastBv, show BitVec.ofNat 64 (zcs.length - 1) * 8 =
        BitVec.ofNat 64 (8 * (zcs.length - 1)) from bv64_mul_8_eq _]
      refine wp_ld hldLast ?_; fsteps_straight
      have hDenLast : BigInt.Denotes stG (hsG[zcs.length - 1]'(by omega))
        (zcs[zcs.length - 1]'(by omega)) :=
        bigIntListDenotes_getElem hldG (zcs.length - 1) (by omega) (by omega)
      refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
      refine
        ⟨L, stG, arG, csG, zcs[zcs.length - 1]'(by omega), _, hStep0G.1, hStep0G.2.2.1, hDenLast,
        fperm% hmG1, fun arZ mZ harZ hExtZ hmZ => ?_⟩
      dsimp only; fsteps_straight
      have hStep0Z := CaStep.trans hStep0G (CaStep.of_arena hStep0G.1 harZ hExtZ)
      -- Horner loop `i = zcs.length - 1` down to `0`
      let InvH : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
        fun ⟨i, stI, arI, csI, accE⟩ =>
          i < zcs.length ∧ CaStep st stI ar arI cs csI ∧ csG.Extends csI ∧
          CaElemWf csI accE ∧ caFieldScale csI (caElemFieldIdx accE) = 1 ∧
          caDen csI.toRef accE = some (evalZPolyC (zcs.drop i) (CComplex.cConj z0))
      let MemH : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Mem 64 → Prop :=
        fun ⟨_, stI, arI, csI, accE⟩ =>
          CaCtxFullAt L ctx stI arI csI ⋆ CaFullAt stI cg cgE ⋆ CaFullAt stI acc accE ⋆
          CaFullSlot cc ⋆ CaFullSlot denC ⋆ CaUnaryPre L stI csI resPtr xPtr (.nf fi poly) R
      refine wp_while_record
        (α := Nat × PoolState × ArenaState × CaCtxState × CaElemRef)
        (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => s.1) InvH MemH emp
        (fun Jh hJh => by
          fsteps_straight
          refine hJh
            (zcs.length - 1, stG, arZ, csG, .rat (zcs[zcs.length - 1]'(by omega) : Rat)) mZ
            ⟨by omega, hStep0Z, CaCtxState.Extends.refl csG, trivial, caFieldScale_zero hcsGWf,
              ?_⟩
            (by dsimp only [MemH]; fperm hmZ)
          rw [List.drop_eq_getElem_cons (by omega : zcs.length - 1 < zcs.length),
            List.drop_of_length_le (by omega : zcs.length ≤ zcs.length - 1 + 1)]
          simp only [caDen, evalZPolyC]; congr 1
          apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind)
        (fun Jh ⟨i, stI, arI, csI, accE⟩ mlI
          ⟨hiLt, hStepI, hcsGI, hwfAcc, hscAcc, hDenAcc⟩ hmlI ihH => ?_)
      have hiNat : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hcsIWf : csI.Wf L :=
        (caCtxFullAt_unpack
          (by dsimp only [MemH] at hmlI; fperm hmlI : (CaCtxFullAt L ctx stI arI csI ⋆ _) mlI)).1
      simp only [Blocks.get]; dsimp only [MemH] at hmlI
      fguard => hiGt0 hiEq0
      · have hiPos : 0 < i := by rw [hiNat] at hiGt0; exact hiGt0
        let j := i - 1
        have hjBv : BitVec.ofNat 64 i - 1 = BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hiNat]; exact hiPos)), hiNat,
            show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
        fsteps_straight; rw [hjBv]
        have hMulPre := caConj_binPre_self (p := acc) (q := cg) (m := mlI)
          (F := CaFullSlot cc ⋆ CaFullSlot denC ⋆ CaUnaryPre L stI csI resPtr xPtr (.nf fi poly) R)
          (fperm% hmlI)
        have hscCgI : caFieldScale csI (caElemFieldIdx cgE) = 1 := by
          rw [caFieldScale_elem_mono hcsGWf hcsGI hwfCg]; exact hscCg
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stI, arI, csI, accE, cgE, _, hStepI.1, hStepI.2.2.1, hwfAcc,
          caElemWf_mono_ctx hcsGI hwfCg, hMulPre, fun rcM stM arM csM accM mM hrcM hStepM => ?_⟩
        dsimp only; refine ⟨fun h1M hwfAM hscAM hDenAM _ _ hmM => ?_, fun h0M hmM => ?_⟩
        · subst h1M; fguard; fsteps_straight
          have hStep0M := CaStep.trans hStepI hStepM
          have hcsGM := CaCtxState.Extends.trans hcsGI hStepM.2.2.2.2.1
          have hcsMWf : csM.Wf L :=
            (caCtxFullAt_unpack (fperm% hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)).1
          have hmM1 :
            (CaCtxFullAt L ctx stM arM csM ⋆ CaFullAt stM cg cgE ⋆ CaFullAt stM acc accM ⋆
              CaFullSlot cc ⋆ CaFullSlot denC ⋆
                CaUnaryPre L stM csM resPtr xPtr (.nf fi poly) R) mM := by
            fsep_apply [CaFullAt.mono hStepM.2.1,
              caUnaryPre_mono hStepM.2.1 hStepM.2.2.2.2.1] at hmM
            fperm hmM
          have hDenM : caDen csM.toRef accM = some
              (CComplex.cMul (CComplex.cConj z0)
                (evalZPolyC (zcs.drop i) (CComplex.cConj z0))) := by
            rw [hE0Kind] at hDenCg; dsimp only [CaExtKind.denote] at hDenCg
            rw [hDenAM _ _ hDenAcc (caDen_mono_ctx hcsGWf hcsGI hDenCg)]
            congr 1; apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind
          obtain ⟨mSM, cPM, _, hsM, tailM, hSM, hslM, htlM, hldM, _, hCellsM⟩ :=
            hRdAt (m' := mM) (fperm% hmM1)
          have hldCj : loadVal mM i64 (cPM + BitVec.ofNat 64 (8 * j)) =
            some (hsM[j]'(by omega)) := by
            have h := loadVal_array64 (i := j) (by simp; omega : j < (hsM ++ tailM).length)
              (fperm% hCellsM : (array64 cPM (hsM ++ tailM) ⋆ _) mSM)
            rw [List.getElem_append_left (by omega)] at h; exact loadVal_of_memSub hSM h
          have hDenCj : BigInt.Denotes stM (hsM[j]'(by omega)) (zcs[j]'(by omega)) :=
            bigIntListDenotes_getElem hldM j (by omega) (by omega)
          refine wp_join0 (fun m' => ∃ st' ar' cs' acc',
              InvH (j, st', ar', cs', acc') ∧ (MemH (j, st', ar', cs', acc') ⋆ emp) m')
            (fun _ m' ⟨st', ar', cs', acc', hInv', hMem'⟩ => by
              simp only [Blocks.get]; fsteps_straight
              exact ihH (j, st', ar', cs', acc') m' (by omega) hInv' hMem')
            (fun Jskip hJskip => ?_)
          fsteps_straight
          refine wp_ld (loadVal_of_memSub hSM (loadVal_cell64 (fperm% hCellsM))) ?_
          fsteps_straight
          rw [show BitVec.ofNat 64 j * 8 = BitVec.ofNat 64 (8 * j) from bv64_mul_8_eq j]
          refine wp_ld hldCj ?_
          fguard => hNz hZ
          · fsteps_straight
            refine wp_ld (loadVal_of_memSub hSM (loadVal_cell64 (fperm% hCellsM))) ?_
            fsteps_straight
            rw [show BitVec.ofNat 64 j * 8 = BitVec.ofNat 64 (8 * j) from bv64_mul_8_eq j]
            refine wp_ld hldCj ?_; fsteps_straight
            refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stM, arM, csM, zcs[j]'(by omega), _, hStep0M.1, hStep0M.2.2.1, hDenCj,
              fperm% hmM1, fun arC mC harC hExtC hmC => ?_⟩
            dsimp only; fsteps_straight
            have hStep0C := CaStep.trans hStep0M (CaStep.of_arena hStep0M.1 harC hExtC)
            have hAddPre := caConj_binPre_self (p := acc) (q := cc) (m := mC)
              (F := CaFullAt stM cg cgE ⋆ CaFullSlot denC ⋆
                CaUnaryPre L stM csM resPtr xPtr (.nf fi poly) R) (fperm% hmC)
            have hscAM1 := hscAM hscAcc hscCgI
            refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
            refine
              ⟨L, stM, arC, csM, accM, .rat (zcs[j]'(by omega) : Rat), _, hStep0C.1,
                hStep0C.2.2.1,
              hwfAM, trivial, hAddPre, fun rcA stA arA csA accA mA hrcA hStepA => ?_⟩
            dsimp only; refine ⟨fun h1A hwfAA hscAA hDenAA _ hmA => ?_, fun h0A hmA => ?_⟩
            · subst h1A; fguard; fsteps_straight
              have hmA1 : (MemH (j, stA, arA, csA, accA) ⋆ emp) mA := by
                fsep_apply [caFullAt_to_caFullSlot (p := cc), CaFullAt.mono hStepA.2.1 (p := cg),
                  caUnaryPre_mono hStepA.2.1 hStepA.2.2.2.2.1] at hmA
                dsimp only [MemH]; fperm hmA
              refine hJskip mA ⟨stA, arA, csA, accA,
                ⟨by omega, CaStep.trans hStep0C hStepA,
                  CaCtxState.Extends.trans hcsGM hStepA.2.2.2.2.1,
                 hwfAA, hscAA hscAM1 (caFieldScale_zero hcsMWf), ?_⟩, hmA1⟩
              rw [hDenAA _ _ hDenM rfl trivial,
                caSqrt_evalZPolyC_horner_step zcs (CComplex.cConj z0) j (by omega),
                  show j + 1 = i by omega]
              congr 1; apply CComplex.ext <;> simp only [CComplex.cAdd] <;> grind
            · subst h0A; fguard; fsteps_straight
              fsep_apply [caUnaryPre_mono hStepA.2.1 hStepA.2.2.2.2.1] at hmA
              exact hFailU stA arA csA _ mA (CaStep.trans hStep0C hStepA) (fperm% hmA)
          · fsteps_straight
            have hzj0 : zcs[j]'(by omega) = 0 := (bigInt_denotes_zero_iff_sq hDenCj).mp hZ
            refine hJskip mM ⟨stM, arM, csM, accM,
              ⟨by omega, hStep0M, hcsGM, hwfAM, hscAM hscAcc hscCgI, ?_⟩,
              by dsimp only [MemH]; fperm hmM1⟩
            rw [hDenM, caSqrt_evalZPolyC_horner_step zcs (CComplex.cConj z0) j (by omega), hzj0,
              show j + 1 = i by omega]
            congr 1; apply CComplex.ext
            · dsimp only [CComplex.cAdd]; rw [Rat.intCast_zero, CReal.ofRat_zero]; grind
            · dsimp only [CComplex.cAdd]; grind
        · subst h0M; fguard; fsteps_straight
          fsep_apply [caUnaryPre_mono hStepM.2.1 hStepM.2.2.2.2.1] at hmM
          exact hFailU stM arM csM _ mM (CaStep.trans hStepI hStepM) (fperm% hmM)
      -- Horner loop done (`i = 0`): `ca_set_fmpz(ctx, den, x->nf.den); return ca_div(ctx, res,
      -- acc, den);`
      · have hi0 : i = 0 := by rw [hiNat] at hiEq0; omega
        subst i
        obtain ⟨mS0, _, hdH0, _, _, hS0, _, _, _, hDenD0, hCells0⟩ :=
          hRdAt (m' := mlI) (fperm% hmlI)
        fsteps_straight
        refine wp_ld (loadVal_of_memSub hS0 (loadVal_cell64 (fperm% hCells0))) ?_; fsteps_straight
        refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stI, arI, csI, (den : Int), _, hStepI.1, hStepI.2.2.1, hDenD0,
          fperm% hmlI, fun arD mD harD hExtD hmD => ?_⟩
        dsimp only; fsteps_straight
        have hStep0D := CaStep.trans hStepI (CaStep.of_arena hStepI.1 harD hExtD)
        fsep_apply [caUnaryPre_to_caFullSlot] at hmD
        have hDivPre : (CaCtxFullAt L ctx stI arD csI ⋆
            CaBinPre L stI csI resPtr acc denC accE (.rat (den : Rat))
              (CaFullAt stI acc accE ⋆ CaFullAt stI denC (.rat (den : Rat)) ⋆
               CaFullAt stI cg cgE ⋆ CaFullSlot cc ⋆ R)) mD :=
          caFullSlot_readable_to_binPre_ctx (fperm% hmD)
            (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stI denC (.rat (den : Rat)) ⋆
              CaFullAt stI cg cgE ⋆ CaFullSlot cc ⋆ R) (fperm% hR)))
            (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stI acc accE ⋆
              CaFullAt stI cg cgE ⋆ CaFullSlot cc ⋆ R) (fperm% hR)))
        refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stI, arD, csI, accE, .rat (den : Rat), _, hStep0D.1, hStep0D.2.2.1,
          hwfAcc, trivial, hDivPre, fun rcV stV arV csV xrV mV hrcV hStepV => ?_⟩
        dsimp only; refine ⟨fun h1V hwfV hscV hDenV _ _ _ hmV => ?_, fun h0V hmV => ?_⟩
        · subst h1V; fsteps_straight
          obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mV)
            (P := CaFullAt stI acc accE ⋆ CaFullAt stI denC (.rat (den : Rat)) ⋆
              CaFullAt stI cg cgE ⋆ CaFullSlot cc) hStepV.2.2.1 (fperm% hmV)
          refine (hQ 1#64 stV arF csV xrV mV (Or.inr rfl)
            (CaStep.trans (CaStep.trans hStep0D hStepV) (CaStep.of_arena hStepV.1 harF hExtF))).1
              rfl
            hwfV (fun _ => hscV hscAcc (caFieldScale_zero hcsIWf)) (fun z hz _ => ?_)
            (fun ⟨_, h⟩ => nomatch h) (fperm% hmF)
          rw [List.drop_zero] at hDenAcc
          have hDenRatNe : (den : Rat) ≠ 0 := by
            intro h; have := congrArg Rat.num h; simp at this; omega
          rw [hDenV _ (den : Rat) hDenAcc rfl hDenRatNe]
          have hzEq : z = evalQPolyC poly z0 := by
            simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some,
              CaFieldEntry.toRef, CaFieldRef.env, hGetE0, hE0Kind, CaExtKind.denote] at hz
            exact (Option.some.inj hz).symm
          rw [hzEq, cConj_evalQPolyC, hPofZ, evalQPolyC_eq_evalZPolyC_div hzNorm hdenPos]
        · subst h0V; fsteps_straight
          exact hFail stV arV csV _ mV (CaStep.trans hStep0D hStepV) (fperm% hmV)
  · subst h0G; fguard; fsteps_straight
    fsep_apply [caUnaryPre_mono hStepG.2.1 hStepG.2.2.2.2.1] at hmG
    exact hFailU stG arG csG _ mG (CaStep.trans (CaStep.of_arena hst har4 hExt04) hStepG)
      (fperm% hmG)

private def CaVscAt (isVieta : Bool) (st : PoolState) (vsc : BitVec 64) (sc : Int) :
    Mem 64 → Prop :=
  if isVieta then CaFullAt st vsc (.rat (sc : Rat)) else CaFullSlot vsc

private theorem CaVscAt.mono {isVieta : Bool} {s1 s2 : PoolState} {vsc : BitVec 64} {sc : Int}
    {m0 : Mem 64} (hE : s1.Extends s2) (h : CaVscAt isVieta s1 vsc sc m0) :
    CaVscAt isVieta s2 vsc sc m0 := by
  unfold CaVscAt at h ⊢; cases isVieta <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h
  · exact CaFullAt.mono hE h

private theorem ca_conj_wp_mpolyQ (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hConjGen : Γ.Has "ca_conj_ext_gen" caConjExtGenFullSpec)
    (hEvalMp : Γ.Has "ca_eval_mpoly_ca" caEvalMpolyCaFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {fi : Nat} {Nx Dx : FmpzMpoly} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hwfX : CaElemWf cs (.mpolyQ fi Nx Dx))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx (.mpolyQ fi Nx Dx)) = 1 →
          caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ z : CComplex, caDen cs.toRef (.mpolyQ fi Nx Dx) = some z → True →
          caDen cs'.toRef xr = some (CComplex.cConj z)) →
        ((∃ tag, CaElemRef.mpolyQ fi Nx Dx = .special tag) → ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_conj.body (ctx, resPtr, xPtr, ()) m Q X := by
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack hm).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  have hRdX : CaReads st m xPtr (.mpolyQ fi Nx Dx) := by
    obtain ⟨mCtx, mU, hu, hd, hCtx, hU⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full (R := fun _ => True)
      (sep_iff.mpr ⟨mCtx, mU, hu, hd, hCtx, ⟨caUnaryPre_to_readable hU, True.intro⟩⟩)
  dsimp only [Func.wp, ca_conj, ca_conj_body]
  fsteps_straight
  refine wp_join0 (fun _ => False) (fun _ _ h => False.elim h) (fun _ _ => ?_)
  rcases hwfX with ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩
  have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
  have hfiNe0 : BitVec.ofNat 64 fi ≠ 0#64 := fun h => by
    have hfl : cs.fields.length < 2 ^ 64 := by
      rcases hcsWf.1 with ⟨_, _, _, _, _, _, hfc, _⟩; have := hcsWf.2.2.1; omega
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
    subst h1; rw [hcsWf.2.2.2.2.1] at hGetF; cases hGetF
  have hFldEq : cs.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
    Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
  have hFldWf := hcsWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt)
  rw [hFldEq] at hFldWf
  rcases hFldWf.2 with ⟨hesLt, hesLenLt, _, _, _, hesPos⟩
  obtain ⟨_, hUnp⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, hFld0⟩ := caFieldArrayAt_split_elem_sq hfiLt
    (fperm% hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hFldEq] at hFld0
  obtain ⟨mF, mOF, huF, hdF, ⟨extPtr, idealPtr, hScale, idealCap, _, _, hDenSc, hFCells⟩, hOF⟩ :=
    sep_iff.mp hFld0
  have hFFlat := sep_iff.mpr ⟨mF, mOF, huF, hdF, hFCells, hOF⟩
  have hmKeep :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R) m := hm
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (PP : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ PP ⋆ CaUnaryPre L st' cs' resPtr xPtr (.mpolyQ fi Nx Dx) R)
        m' → Q (0#64, ()) m' :=
    fun st' ar' cs' PP m' hSt' hm' => by
      fsep_apply [caUnaryPre_to_caFullSlot] at hm'
      exact hFail st' ar' cs' PP m' hSt' (fperm% hm')
  fsteps_straight; refine wp_ld hRdX.2.1 ?_; fguard
  fsteps_straight; refine wp_ld hRdX.1 ?_; fguard
  fsteps_straight; refine wp_ld (caCtxFullAt_load_fields hmKeep) ?_
  fsteps_straight; refine wp_ld hRdX.1 ?_; fsteps_straight
  rw [show BitVec.ofNat 64 fi * 96 = BitVec.ofNat 64 (96 * fi) from bv64_mul_96_eq fi]
  refine wp_ld (caCtxFullAt_load_poly hmKeep) ?_
  fsteps_straight; refine wp_ld (caCtxFullAt_load_arena hmKeep) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hFFlat)) ?_; fguard
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hFFlat)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hFFlat)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hFFlat)) ?_; fsteps_straight
  have hAllocBytes : BitVec.ofNat 64 es.length * 144#64 = BitVec.ofNat 64 (144 * es.length) :=
    bv64_mul_144_eq es.length
  have hBytesLt : 144 * es.length < 2 ^ 64 := by omega
  refine wp_ca_arena_alloc_opt (al := 144 * es.length) hAlloc har rfl
    (BitVec.ofNat 64 (144 * es.length)) hAllocBytes
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBytesLt]; simp only
      [show 144 * es.length ≠ 0 by omega, ↓reduceIte]; omega) hmKeep
    (fun cgens ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (fperm% hm1) (fun numV ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (fperm% hm2) (fun denV ar3 m3 har3 hExt3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (fperm% hm3) (fun vsc ar4 m4 har4 hExt4 hm4 => ?_)
  have hExt04 := ArenaState.Extends.trans hExt1
    (ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4))
  have hFailA : Q (0#64, ()) m4 :=
    hFailU st ar4 cs _ m4 (CaStep.of_arena hst har4 hExt04) (fperm% hm4)
  fguard_ok hFailA => h1Nz
  fguard_ok hFailA => h2Nz
  fguard_ok hFailA => h3Nz
  fguard_ok hFailA => h4Nz
  simp only [h1Nz, h2Nz, h3Nz, h4Nz, ↓reduceIte] at hm4
  have hm4Sl : (CaCtxFullAt L ctx st ar4 cs ⋆ CaFullSlotsAt cgens es.length ⋆ CaFullSlot numV ⋆
      CaFullSlot denV ⋆ CaFullSlot vsc ⋆
      CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R) m4 := by
    fsep_apply [region_to_caFullSlotsAt (n := es.length) (Nat.le_of_lt hBytesLt),
      region144_to_caFullSlot (p := numV), region144_to_caFullSlot (p := denV),
      region144_to_caFullSlot (p := vsc)] at hm4
    fperm hm4
  fsteps_straight
  refine wp_join0 (fun m' => ∃ ar', ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaFullSlotsAt cgens es.length ⋆ CaFullSlot numV ⋆
       CaFullSlot denV ⋆ CaVscAt isVieta st vsc sc ⋆
       CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R) m') ?_ ?_
  · rintro _ mV ⟨arV, harV, hExtV, hmV⟩; simp only [Blocks.get]; fsteps_straight
    have hnvNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
    let InvK : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
      fun ⟨k, stK, arK, csK, cvals⟩ =>
        k ≤ es.length ∧ cvals.length = k ∧ CaStep st stK ar arK cs csK ∧
        (∀ v ∈ cvals, CaElemWf csK v) ∧ (∀ v ∈ cvals, caFieldScale csK (caElemFieldIdx v) = 1) ∧
        (∀ j, j < k → caDen csK.toRef (cvals.getD j (.rat 0)) = some (CComplex.cConj (env j)))
    let MemK : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
      fun ⟨k, stK, arK, csK, cvals⟩ =>
        CaCtxFullAt L ctx stK arK csK ⋆ CaFullArrayAt stK cgens cvals ⋆
        CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * k)) (es.length - k) ⋆ CaFullSlot numV ⋆
        CaFullSlot denV ⋆ CaVscAt isVieta stK vsc sc ⋆
        CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R
    refine wp_while_record
      (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => es.length - s.1) InvK MemK emp
      (fun Jk hJk => by
        fsteps_straight
        exact hJk (0, st, arV, cs, []) mV
          ⟨Nat.zero_le _, rfl, CaStep.of_arena hst harV hExtV,
           fun _ h => absurd h (by simp), fun _ h => absurd h (by simp), fun _ hj => by omega⟩
          (by dsimp only [MemK]; simp only
            [CaFullArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hmV))
      (fun Jk ⟨k, stK, arK, csK, cvals⟩ mlK ⟨hkLe, hcvLen, hStepK, hwfCv, hscCv, hDenCv⟩
        hmlK ihK => ?_)
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcsKWf : csK.Wf L :=
      (caCtxFullAt_unpack
        (by dsimp only [MemK] at hmlK; fperm hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)).1
    simp only [Blocks.get]; dsimp only [MemK] at hmlK
    fguard => hkLt hkGe
    · have hkLtE : k < es.length := by rw [hkNat, hnvNat] at hkLt; exact hkLt
      have hGetFK : csK.fields[fi]? = some (.mpoly es ideal isVieta sc vp) := by
        rw [hStepK.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
      have hfiLtK : fi < csK.fields.length := (List.getElem?_eq_some_iff.mp hGetFK).1
      have hFldEqK : csK.fields[fi]'hfiLtK = .mpoly es ideal isVieta sc vp :=
        Option.some.inj ((List.getElem?_eq_getElem hfiLtK).symm.trans hGetFK)
      obtain ⟨_, hUK⟩ :=
        caCtxFullAt_unpack (fperm% hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)
      obtain ⟨_, hFK⟩ := caFieldArrayAt_split_elem_sq hfiLtK
        (fperm% hUK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mlK)
      rw [hFldEqK] at hFK
      obtain ⟨mFK, mOFK, huFK, hdFK, ⟨epK, _, _, _, _, _, _, hCK⟩, hOFK⟩ := sep_iff.mp hFK
      have hFlatK := sep_iff.mpr ⟨mFK, mOFK, huFK, hdFK, hCK, hOFK⟩
      have hldEk : loadVal mlK i64 (epK + BitVec.ofNat 64 (8 * k)) =
          some (BitVec.ofNat 64 (es[k]'hkLtE)) := by
        have h := loadVal_array64 (i := k)
          (by simp; exact hkLtE : k < (es.map (BitVec.ofNat 64)).length)
          (fperm% hFlatK : (array64 epK (es.map (BitVec.ofNat 64)) ⋆ _) mlK)
        simpa only [List.getElem_map] using h
      have hekLt : es[k]'hkLtE < cs.exts.length := hesLt _ (List.getElem_mem hkLtE)
      have hekBv : (BitVec.ofNat 64 (es[k]'hkLtE)).toNat = es[k]'hkLtE := by
        rcases hcsWf.1 with ⟨_, _, _, _, _, hec, _, _⟩; have := hcsWf.2.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨e0, eK, hGet0, hGetK, hKindEq, _, _, _⟩ :=
        hStepK.2.2.2.2.1.2.2.2.1 (es[k]'hkLtE) hekLt
      rw [show es.length - k = 1 + (es.length - (k + 1)) by omega, caFullSlotsAt_add_eq (a := 1),
        show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hmlK
      simp only [CaFullSlotsAt] at hmlK
      fsteps_straight
      refine wp_ld (loadVal_cell64 (fperm% hFlatK)) ?_; fsteps_straight
      rw [show BitVec.ofNat 64 k * 8 = BitVec.ofNat 64 (8 * k) from bv64_mul_8_eq k]
      refine wp_ld hldEk ?_; fsteps_straight
      rw [show BitVec.ofNat 64 k * 144 = BitVec.ofNat 64 (144 * k) from bv64_mul_144_eq k]
      refine wp_call_spec hConjGen ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stK, arK, csK, eK, _, hStepK.1, hStepK.2.2.1, by rw [hekBv]; exact hGetK,
        fperm% hmlK, fun rcG stG arG csG cgK mG hrcG hStepG => ?_⟩
      dsimp only; refine ⟨fun h1G hwfK hscK hDenK hmG => ?_, fun h0G hmG => ?_⟩
      · subst h1G; fguard; fsteps_straight
        have hStep0G := CaStep.trans hStepK hStepG
        have hcsGWf : csG.Wf L :=
          (caCtxFullAt_unpack (fperm% hmG : (CaCtxFullAt L ctx stG arG csG ⋆ _) mG)).1
        have hmG1 : (CaCtxFullAt L ctx stG arG csG ⋆ CaFullArrayAt stG cgens cvals ⋆
            CaFullAt stG (cgens + BitVec.ofNat 64 (144 * k)) cgK ⋆
            CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * (k + 1))) (es.length - (k + 1)) ⋆
            CaFullSlot numV ⋆ CaFullSlot denV ⋆ CaVscAt isVieta stG vsc sc ⋆
            CaUnaryPre L stG csG resPtr xPtr (.mpolyQ fi Nx Dx) R) mG := by
          fsep_apply [CaFullArrayAt.mono hStepG.2.1, CaVscAt.mono hStepG.2.1,
            caUnaryPre_mono hStepG.2.1 hStepG.2.2.2.2.1] at hmG
          fperm hmG
        refine wp_join0 (fun m' => ∃ st' ar' cs' cg',
            CaStep st st' ar ar' cs cs' ∧ csK.Extends cs' ∧ CaElemWf cs' cg' ∧
            caFieldScale cs' (caElemFieldIdx cg') = 1 ∧
            caDen cs'.toRef cg' = some (CComplex.cConj (env k)) ∧
            (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullArrayAt st' cgens cvals ⋆
             CaFullAt st' (cgens + BitVec.ofNat 64 (144 * k)) cg' ⋆
             CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * (k + 1))) (es.length - (k + 1)) ⋆
             CaFullSlot numV ⋆ CaFullSlot denV ⋆ CaVscAt isVieta st' vsc sc ⋆
             CaUnaryPre L st' cs' resPtr xPtr (.mpolyQ fi Nx Dx) R) m') ?_ ?_
        · rintro _ m' ⟨st', ar', cs', cg', hStep', hcsK', hwf', hsc', hDen', hm'⟩
          simp only [Blocks.get]; fsteps_straight; rw [bv64_ofNat_add_one (by omega)]
          refine ihK (k + 1, st', ar', cs', cvals ++ [cg']) m' (by omega)
            ⟨by omega, by simp [hcvLen], hStep', ?_, ?_, ?_⟩ ?_
          · intro v hv; rcases List.mem_append.mp hv with hv0 | hv1
            · exact caElemWf_mono_ctx hcsK' (hwfCv v hv0)
            · simp at hv1; subst hv1; exact hwf'
          · intro v hv; rcases List.mem_append.mp hv with hv0 | hv1
            · rw [caFieldScale_elem_mono hcsKWf hcsK' (hwfCv v hv0)]; exact hscCv v hv0
            · simp at hv1; subst hv1; exact hsc'
          · intro j hj; by_cases hjk : j = k
            · subst hjk
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcvLen,
                Nat.sub_self]; exact hDen'
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
              exact caDen_mono_ctx hcsKWf hcsK' (hDenCv j (by omega))
          · dsimp only [MemK]; rw [caFullArrayAt_append_eq, hcvLen]; simp only [CaFullArrayAt]
            fperm hm'
        · intro Jsc hJsc; fguard => hvNz hvZ
          · have hVi : isVieta = true := by
              cases h : isVieta with | true => rfl | false => rw [h] at hvNz; exact absurd rfl hvNz
            fsteps_straight
            rw [show BitVec.ofNat 64 k * 144 = BitVec.ofNat 64 (144 * k) from bv64_mul_144_eq k]
            rw [CaVscAt, hVi] at hmG1; simp only [↓reduceIte] at hmG1
            have hMulPre := caConj_binPre_self (p := cgens + BitVec.ofNat 64 (144 * k)) (q := vsc)
              (m := mG) (F := CaFullArrayAt stG cgens cvals ⋆
                CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * (k + 1))) (es.length - (k + 1)) ⋆
                CaFullSlot numV ⋆ CaFullSlot denV ⋆
                CaUnaryPre L stG csG resPtr xPtr (.mpolyQ fi Nx Dx) R) (fperm% hmG1)
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stG, arG, csG, cgK, .rat (sc : Rat), _, hStep0G.1, hStep0G.2.2.1, hwfK,
              trivial, hMulPre, fun rcM stM arM csM cgM mM hrcM hStepM => ?_⟩
            dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM => ?_, fun h0M hmM => ?_⟩
            · subst h1M; fguard; fsteps_straight
              have hmM1 : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullArrayAt stM cgens cvals ⋆
                  CaFullAt stM (cgens + BitVec.ofNat 64 (144 * k)) cgM ⋆
                  CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * (k + 1))) (es.length - (k + 1)) ⋆
                  CaFullSlot numV ⋆ CaFullSlot denV ⋆ CaVscAt isVieta stM vsc sc ⋆
                  CaUnaryPre L stM csM resPtr xPtr (.mpolyQ fi Nx Dx) R) mM := by
                fsep_apply [CaFullArrayAt.mono hStepM.2.1, CaFullAt.mono hStepM.2.1 (p := vsc),
                  caUnaryPre_mono hStepM.2.1 hStepM.2.2.2.2.1] at hmM
                rw [CaVscAt, hVi]; simp only [↓reduceIte]; fperm hmM
              refine hJsc mM ⟨stM, arM, csM, cgM, CaStep.trans hStep0G hStepM,
                CaCtxState.Extends.trans hStepG.2.2.2.2.1 hStepM.2.2.2.2.1,
                hwfM, hscM hscK (caFieldScale_zero hcsGWf), ?_, hmM1⟩
              rw [hDenM _ _ hDenK rfl, hKindEq]
              have hEnvK : env k = CComplex.cMul (CReal.ofRat (sc : Rat), 0) e0.kind.denote := by
                simp only [env, CaFieldEntry.toRef, CaFieldRef.env, hVi, ↓reduceIte,
                  List.getElem?_map, List.getElem?_eq_getElem hkLtE, Option.map_some, hGet0,
                  CaExtKind.denote]
              rw [hEnvK]; congr 1
              apply CComplex.ext <;> simp only [CComplex.cMul, CComplex.cConj] <;> grind
            · subst h0M; fguard; fsteps_straight
              fsep_apply [caUnaryPre_mono hStepM.2.1 hStepM.2.2.2.2.1] at hmM
              exact hFailU stM arM csM _ mM (CaStep.trans hStep0G hStepM) (fperm% hmM)
          · have hVi : isVieta = false := by
              cases h : isVieta with
              | false => rfl | true => rw [h] at hvZ; exact absurd hvZ (by decide)
            fsteps_straight
            refine hJsc mG ⟨stG, arG, csG, cgK, hStep0G, hStepG.2.2.2.2.1, hwfK, hscK, ?_, hmG1⟩
            have hEnvK : env k = e0.kind.denote := by
              simp only [env, CaFieldEntry.toRef, CaFieldRef.env, hVi, Bool.false_eq_true,
                ↓reduceIte, List.getElem?_map, List.getElem?_eq_getElem hkLtE, Option.map_some,
                hGet0]
            rw [hEnvK, ← hKindEq]; exact hDenK
      · subst h0G; fguard; fsteps_straight
        fsep_apply [caUnaryPre_mono hStepG.2.1 hStepG.2.2.2.2.1] at hmG
        exact hFailU stG arG csG _ mG (CaStep.trans hStepK hStepG) (fperm% hmG)
    · have hkEq : k = es.length := by rw [hkNat, hnvNat] at hkGe; omega
      subst hkEq; fsteps_straight
      have hEvalPreN := caConj_eval_mpoly_pre (m := mlK) (Or.inl ⟨rfl, rfl⟩)
        (F := CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * es.length)) (es.length - es.length) ⋆
          CaFullSlot denV ⋆ CaVscAt isVieta stK vsc sc) (fperm% hmlK)
      refine wp_call_spec hEvalMp ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stK, arK, csK, Nx, cvals, _, hStepK.1, hStepK.2.2.1, by omega, hwfCv, hscCv,
        hEvalPreN, fun rcN stN arN csN numE mN hrcN hStepN => ?_⟩
      dsimp only; refine ⟨fun h1N hwfN hscN hDenN hmN => ?_, fun h0N hmN => ?_⟩
      · subst h1N; fguard; fsteps_straight
        have hStep0N := CaStep.trans hStepK hStepN
        have hcsNWf : csN.Wf L :=
          (caCtxFullAt_unpack (fperm% hmN : (CaCtxFullAt L ctx stN arN csN ⋆ _) mN)).1
        fsep_apply [caUnaryPre_mono hStepN.2.1 hStepN.2.2.2.2.1] at hmN
        have hEvalPreD := caConj_eval_mpoly_pre (m := mN) (Or.inr ⟨rfl, rfl⟩)
          (F := CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * es.length)) (es.length - es.length) ⋆
            CaFullAt stN numV numE ⋆ CaVscAt isVieta stK vsc sc) (fperm% hmN)
        refine wp_call_spec hEvalMp ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stN, arN, csN, Dx, cvals, _, hStep0N.1, hStep0N.2.2.1, by omega,
          fun v hv => caElemWf_mono_ctx hStepN.2.2.2.2.1 (hwfCv v hv),
          fun v hv => by rw [caFieldScale_elem_mono hcsKWf hStepN.2.2.2.2.1 (hwfCv v hv)]
                         exact hscCv v hv,
          hEvalPreD, fun rcD stD arD csD denE mD hrcD hStepD => ?_⟩
        dsimp only; refine ⟨fun h1D hwfD hscD hDenD hmD => ?_, fun h0D hmD => ?_⟩
        · subst h1D; fguard; fsteps_straight
          have hStep0D := CaStep.trans hStep0N hStepD
          have hmD1 : (CaCtxFullAt L ctx stD arD csD ⋆ CaFullAt stD numV numE ⋆
              CaFullAt stD denV denE ⋆ CaFullArrayAt stD cgens cvals ⋆
              CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * es.length)) (es.length - es.length) ⋆
              CaVscAt isVieta stK vsc sc ⋆ CaFullSlot resPtr ⋆ R) mD := by
            fsep_apply [CaFullAt.mono hStepD.2.1 (p := numV), caUnaryPre_to_caFullSlot] at hmD
            fperm hmD
          have hDivPre : (CaCtxFullAt L ctx stD arD csD ⋆
              CaBinPre L stD csD resPtr numV denV numE denE
                (CaFullAt stD numV numE ⋆ CaFullAt stD denV denE ⋆ CaFullArrayAt stD cgens cvals ⋆
                 CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * es.length)) (es.length - es.length) ⋆
                 CaVscAt isVieta stK vsc sc ⋆ R)) mD :=
            caFullSlot_readable_to_binPre_ctx (fperm% hmD1)
              (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stD denV denE ⋆
                CaFullArrayAt stD cgens cvals ⋆
                CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * es.length)) (es.length - es.length) ⋆
                CaVscAt isVieta stK vsc sc ⋆ R) (fperm% hR)))
              (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stD numV numE ⋆
                CaFullArrayAt stD cgens cvals ⋆
                CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * es.length)) (es.length - es.length) ⋆
                CaVscAt isVieta stK vsc sc ⋆ R) (fperm% hR)))
          have hscND : caFieldScale csD (caElemFieldIdx numE) = 1 := by
            rw [caFieldScale_elem_mono hcsNWf hStepD.2.2.2.2.1 hwfN]; exact hscN
          refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stD, arD, csD, numE, denE, _, hStep0D.1, hStep0D.2.2.1,
            caElemWf_mono_ctx hStepD.2.2.2.2.1 hwfN, hwfD, hDivPre,
            fun rcV stV arV csV xrV mV hrcV hStepV => ?_⟩
          dsimp only; refine ⟨fun h1V hwfV hscV _ hDenV _ _ hmV => ?_, fun h0V hmV => ?_⟩
          · subst h1V; fsteps_straight
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mV)
              (P := CaFullAt stD numV numE ⋆ CaFullAt stD denV denE ⋆
                CaFullArrayAt stD cgens cvals ⋆
                CaFullSlotsAt (cgens + BitVec.ofNat 64 (144 * es.length)) (es.length - es.length) ⋆
                CaVscAt isVieta stK vsc sc) hStepV.2.2.1 (fperm% hmV)
            refine (hQ 1#64 stV arF csV xrV mV (Or.inr rfl)
              (CaStep.trans (CaStep.trans hStep0D hStepV) (CaStep.of_arena hStepV.1 harF hExtF))).1
              rfl hwfV (fun _ => hscV hscND hscD) (fun z hz _ => ?_)
              (fun ⟨_, h⟩ => nomatch h) (fperm% hmF)
            have hEnvC : ∀ j, j < cvals.length →
                caDen csK.toRef (cvals.getD j (.rat 0)) = some (CComplex.cConj (env j)) :=
              fun j hj => hDenCv j (by omega)
            have hEnvCN : ∀ j, j < cvals.length →
                caDen csN.toRef (cvals.getD j (.rat 0)) = some (CComplex.cConj (env j)) :=
              fun j hj => caDen_mono_ctx hcsKWf hStepN.2.2.2.2.1 (hEnvC j hj)
            have hzDen : evalMpolyC Dx env ≠ (0, 0) ∧
                z = caComplexDiv (evalMpolyC Nx env) (evalMpolyC Dx env) := by
              simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some] at hz
              split at hz
              · cases hz
              · exact ⟨‹_›, (Option.some.inj hz).symm⟩
            have hDConjNe : evalMpolyC Dx (fun j => CComplex.cConj (env j)) ≠ (0, 0) := by
              rw [← cConj_evalMpolyC]; intro h0; apply hzDen.1
              have hf := congrArg Prod.fst h0; have hs := congrArg Prod.snd h0
              simp only [CComplex.cConj] at hf hs; apply CComplex.ext <;> grind
            rw [hDenV _ _ (caDen_mono_ctx hcsNWf hStepD.2.2.2.2.1 (hDenN _ hEnvC))
              (hDenD _ hEnvCN) hDConjNe, ← cConj_evalMpolyC, ← cConj_evalMpolyC,
              ← cConj_caComplexDiv, ← hzDen.2]
          · subst h0V; fsteps_straight
            exact hFail stV arV csV _ mV (CaStep.trans hStep0D hStepV) (fperm% hmV)
        · subst h0D; fguard; fsteps_straight
          fsep_apply [caUnaryPre_mono hStepD.2.1 hStepD.2.2.2.2.1] at hmD
          exact hFailU stD arD csD _ mD (CaStep.trans hStep0N hStepD) (fperm% hmD)
      · subst h0N; fguard; fsteps_straight
        fsep_apply [caUnaryPre_mono hStepN.2.1 hStepN.2.2.2.2.1] at hmN
        exact hFailU stN arN csN _ mN (CaStep.trans hStepK hStepN) (fperm% hmN)
  · intro Jv hJv; fguard => hvNz hvZ
    · have hVi : isVieta = true := by
        cases h : isVieta with | true => rfl | false => rw [h] at hvNz; exact absurd rfl hvNz
      fsteps_straight
      refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar4, cs, sc, _, hst, har4, hDenSc, fperm% hm4Sl,
        fun ar5 m5 har5 hExt5 hm5 => ?_⟩
      dsimp only; fsteps_straight
      refine hJv m5 ⟨ar5, har5, ArenaState.Extends.trans hExt04 hExt5, ?_⟩
      rw [CaVscAt, hVi]; simp only [↓reduceIte]; fperm hm5
    · have hVi : isVieta = false := by
        cases h : isVieta with | false => rfl | true => rw [h] at hvZ; exact absurd hvZ (by decide)
      fsteps_straight
      refine hJv m4 ⟨ar4, har4, hExt04, ?_⟩
      rw [CaVscAt, hVi]; simp only [Bool.false_eq_true, ↓reduceIte]
      fperm hm4Sl

theorem ca_conj_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hConjGen : Γ.Has "ca_conj_ext_gen" caConjExtGenFullSpec)
    (hEvalMp : Γ.Has "ca_eval_mpoly_ca" caEvalMpolyCaFullSpec) :
    ∀ xs m Q X, caConjFullSpec xs m Q X → Func.wp Γ ca_conj.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hm, hQ⟩
  cases x with
  | nf fi poly =>
    exact ca_conj_wp_nf Γ hAlloc hZero hSetZ hAdd hMul hDiv hConjGen hst har hwfX hm hQ
  | mpolyQ fi Nx Dx =>
    exact ca_conj_wp_mpolyQ Γ hAlloc hSetZ hMul hDiv hConjGen hEvalMp hst har hwfX hm hQ
  | special tag =>
    have hRdX : CaReads st m xPtr (.special tag) := by
      obtain ⟨mCtx, mU, hu, hd, hCtx, hU⟩ := sep_iff.mp hm
      exact caReadable_to_caReads_full (R := fun _ => True)
        (sep_iff.mpr ⟨mCtx, mU, hu, hd, hCtx, ⟨caUnaryPre_to_readable hU, True.intro⟩⟩)
    dsimp only [Func.wp, ca_conj, ca_conj_body]
    fsteps_straight
    refine wp_join0 (fun m' => m' = m) (fun _ m' hm' => by
      subst m'; simp only [Blocks.get]; fsteps_straight
      refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨L, st, ar, cs, .special tag, R, hst, har, hwfX, hm,
        fun rcC arC mC hrcC harC hExtC => ?_⟩
      dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
      · subst h1C; fsteps_straight
        exact (hQ 1#64 st arC cs (.special tag) mC (Or.inr rfl)
          (CaStep.of_arena hst harC hExtC)).1 rfl hwfX id (fun _ hz _ => by simp [caDen] at hz) id
          hmC
      · subst h0C; fsteps_straight
        exact (hQ 0#64 st arC cs (.rat 0) mC (Or.inl rfl)
          (CaStep.of_arena hst harC hExtC)).2 rfl hmC) (fun Jcp hJcp => ?_)
    fsteps_straight; refine wp_ld hRdX.2.1 ?_
    fguard => _hne h0
    · fsteps_straight; exact hJcp m rfl
    · exfalso; have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfX.2, show (0#64 : BitVec 64).toNat = 0 from rfl]
        at this
      have := hwfX.1; omega
  | rat q =>
    have hRdX : CaReads st m xPtr (.rat q) := by
      obtain ⟨mCtx, mU, hu, hd, hCtx, hU⟩ := sep_iff.mp hm
      exact caReadable_to_caReads_full (R := fun _ => True)
        (sep_iff.mpr ⟨mCtx, mU, hu, hd, hCtx, ⟨caUnaryPre_to_readable hU, True.intro⟩⟩)
    dsimp only [Func.wp, ca_conj, ca_conj_body]
    fsteps_straight
    refine wp_join0 (fun m' => m' = m) (fun _ m' hm' => by
      subst m'; simp only [Blocks.get]; fsteps_straight
      refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨L, st, ar, cs, .rat q, R, hst, har, hwfX, hm,
        fun rcC arC mC hrcC harC hExtC => ?_⟩
      dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
      · subst h1C; fsteps_straight
        refine (hQ 1#64 st arC cs (.rat q) mC (Or.inr rfl)
          (CaStep.of_arena hst harC hExtC)).1 rfl hwfX id (fun z hz _ => ?_) id hmC
        simp only [caDen] at hz ⊢; have := Option.some.inj hz; subst this
        congr 1; apply CComplex.ext <;> dsimp only [CComplex.cConj] <;> grind
      · subst h0C; fsteps_straight
        exact (hQ 0#64 st arC cs (.rat 0) mC (Or.inl rfl)
          (CaStep.of_arena hst harC hExtC)).2 rfl hmC) (fun Jcp hJcp => ?_)
    fsteps_straight; refine wp_ld hRdX.2.1 ?_; fguard
    fsteps_straight; refine wp_ld hRdX.1 ?_; fguard; fsteps_straight
    exact hJcp m rfl
/-! ## 5. `ca_re_wp`, `ca_im_wp`, `ca_abs2_wp` (Fns 32–34) -/

theorem ca_re_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hConj : Γ.Has "ca_conj" caConjFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec) :
    ∀ xs m Q X, caReFullSpec xs m Q X → Func.wp Γ ca_re.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack hm).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
        Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      fsep_apply [caUnaryPre_to_caFullSlot] at hm'
      exact hFail st' ar' cs' P m' hSt' (fperm% hm')
  dsimp only [Func.wp, ca_re, ca_re_body]
  fsteps_straight; refine wp_ld (caCtxFullAt_load_poly hm) ?_
  fsteps_straight; refine wp_ld (caCtxFullAt_load_arena hm) ?_; fsteps_straight
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hm
    (fun cx ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (fperm% hm1) (fun sum ar2 m2 har2 hExt2 hm2 => ?_)
  have hExt02 := ArenaState.Extends.trans hExt1 hExt2
  have hFailA : Q (0#64, ()) m2 :=
    hFailU st ar2 cs _ m2 (CaStep.of_arena hst har2 hExt02) (fperm% hm2)
  fguard_ok hFailA => h1Nz
  fguard_ok hFailA => h2Nz
  simp only [h1Nz, h2Nz, ↓reduceIte] at hm2
  have hm2Sl :
    (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullSlot cx ⋆ CaFullSlot sum ⋆
      CaUnaryPre L st cs resPtr xPtr x R) m2 := by
    fsep_apply! [region144_to_caFullSlot] at hm2; fperm hm2
  have hConjPre : (CaCtxFullAt L ctx st ar2 cs ⋆ CaUnaryPre L st cs cx xPtr x
      (CaFullSlot sum ⋆ CaUnaryPre L st cs resPtr xPtr x R)) m2 :=
    caFullSlot_readable_to_unaryPre_ctx (fperm% hm2Sl)
      (fun mR hR => by
        obtain ⟨_, _, rfl, _, _, hU⟩ := sep_iff.mp hR
        exact CaReadable.mono_mem memSub_union_right (caUnaryPre_to_readable hU))
  fsteps_straight
  refine wp_call_spec hConj ?_; dsimp only [vals, Arg.val]
  refine
    ⟨L, st, ar2, cs, x, _, hst, har2, hwfX, hConjPre, fun rc1 st1 ar1 cs1 cxE m1 hrc1 hStep1 => ?_⟩
  dsimp only; refine ⟨fun h11 hwfCx hscCx hDenCx hSpCx hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fguard; fsteps_straight
    have hStep01 := CaStep.trans (CaStep.of_arena hst har2 hExt02) hStep1
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (fperm% hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)).1
    fsep_apply [caUnaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1] at hm1
    have hAddPre : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaBinPre L st1 cs1 sum xPtr cx x cxE
        (CaFullAt st1 cx cxE ⋆ CaUnaryPre L st1 cs1 resPtr xPtr x R)) m1 :=
      caFullSlot_readable_to_binPre_ctx (fperm% hm1)
        (fun mR hR => by
          obtain ⟨_, _, rfl, _, _, hU⟩ := sep_iff.mp hR
          exact CaReadable.mono_mem memSub_union_right (caUnaryPre_to_readable hU))
        (fun mR hR =>
          Or.inl
            (caFullAt_to_caReads (R := CaUnaryPre L st1 cs1 resPtr xPtr x R) (fperm% hR)))
    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar1, cs1, x, cxE, _, hStep01.1, hStep01.2.2.1,
      caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX, hwfCx, hAddPre,
        fun rc2 st2 ar2 cs2 sumE m2 hrc2 hStep2 => ?_⟩
    dsimp only; refine ⟨fun h12 hwfS hscS hDenS hSpS hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fguard; fsteps_straight
      have hStep02 := CaStep.trans hStep01 hStep2
      have hm2F : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullAt st2 sum sumE ⋆ CaFullAt st2 cx cxE ⋆
          CaFullSlot resPtr ⋆ R) m2 := by
        fsep_apply [CaFullAt.mono hStep2.2.1 (p := cx), caUnaryPre_to_caFullSlot] at hm2
        fperm hm2
      have hDivPre : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaUnaryPre L st2 cs2 resPtr sum sumE
          (CaFullAt st2 sum sumE ⋆ CaFullAt st2 cx cxE ⋆ R)) m2 := by
        obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
          (fperm% hm2F : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ (CaFullSlot resPtr ⋆ _)) m2)
        exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
          caFullSlot_caReads_to_unaryPre (L := L) (st := st2) (cs := cs2) (fperm% hB)
            (fun mR hR => caFullAt_to_caReads (R := CaFullAt st2 cx cxE ⋆ R) (fperm% hR))⟩
      refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar2, cs2, sumE, _, hStep02.1, hStep02.2.2.1, hwfS, by decide, hDivPre,
        fun rc3 st3 ar3 cs3 xr m3 hrc3 hStep3 => ?_⟩
      dsimp only; refine ⟨fun h13 hwfR hscR hDenR hSpR hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fsteps_straight
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m3)
          (P := CaFullAt st2 sum sumE ⋆ CaFullAt st2 cx cxE) hStep3.2.2.1 (fperm% hm3)
        have hScSum : caFieldScale cs (caElemFieldIdx x) = 1 →
          caFieldScale cs2 (caElemFieldIdx sumE) = 1 := fun h1 =>
          hscS (by rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact h1) (hscCx h1)
        refine (hQ 1#64 st3 arF cs3 xr m3 (Or.inr rfl)
          (CaStep.trans (CaStep.trans hStep02 hStep3) (CaStep.of_arena hStep3.1 harF hExtF))).1 rfl
          hwfR (fun h1 => hscR (hScSum h1)) (fun z hz _ => ?_)
          (fun hSp => hSpR (hSpS (Or.inl hSp))) (fperm% hmF)
        have hSS := hDenS z (CComplex.cConj z) (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
          (hDenCx z hz trivial) trivial
        rw [hDenR _ hSS (fun h => by exfalso; revert h; decide)]
        congr 1; exact cComplex_re_eq_half_add_conj z
      · subst h03; fsteps_straight
        exact hFail st3 ar3 cs3 _ m3 (CaStep.trans hStep02 hStep3) (fperm% hm3)
    · subst h02; fguard; fsteps_straight
      fsep_apply [caUnaryPre_mono hStep2.2.1 hStep2.2.2.2.2.1] at hm2
      exact hFailU st2 ar2 cs2 _ m2 (CaStep.trans hStep01 hStep2) (fperm% hm2)
  · subst h01; fguard; fsteps_straight
    fsep_apply [caUnaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1] at hm1
    exact hFailU st1 ar1 cs1 _ m1 (CaStep.trans (CaStep.of_arena hst har2 hExt02) hStep1)
      (fperm% hm1)

theorem ca_im_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hConj : Γ.Has "ca_conj" caConjFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec) :
    ∀ xs m Q X, caImFullSpec xs m Q X → Func.wp Γ ca_im.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack hm).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
        Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      fsep_apply [caUnaryPre_to_caFullSlot] at hm'
      exact hFail st' ar' cs' P m' hSt' (fperm% hm')
  dsimp only [Func.wp, ca_im, ca_im_body]
  fsteps_straight; refine wp_ld (caCtxFullAt_load_poly hm) ?_
  fsteps_straight; refine wp_ld (caCtxFullAt_load_arena hm) ?_; fsteps_straight
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hm
    (fun cx ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (fperm% hm1) (fun diff ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (fperm% hm2) (fun twoi ar3 m3 har3 hExt3 hm3 => ?_)
  have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
  have hFailA : Q (0#64, ()) m3 :=
    hFailU st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (fperm% hm3)
  fguard_ok hFailA => h1Nz
  fguard_ok hFailA => h2Nz
  fguard_ok hFailA => h3Nz
  simp only [h1Nz, h2Nz, h3Nz, ↓reduceIte] at hm3
  have hm3Sl : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot cx ⋆ CaFullSlot diff ⋆ CaFullSlot twoi ⋆
      CaUnaryPre L st cs resPtr xPtr x R) m3 := by
    fsep_apply! [region144_to_caFullSlot] at hm3; fperm hm3
  have hConjPre : (CaCtxFullAt L ctx st ar3 cs ⋆ CaUnaryPre L st cs cx xPtr x
      (CaFullSlot diff ⋆ CaFullSlot twoi ⋆ CaUnaryPre L st cs resPtr xPtr x R)) m3 :=
    caFullSlot_readable_to_unaryPre_ctx (fperm% hm3Sl)
      (fun mR hR => by
        obtain ⟨_, _, rfl, _, _, hU⟩ := sep_iff.mp hR
        exact CaReadable.mono_mem memSub_union_right (caUnaryPre_to_readable hU))
  fsteps_straight
  refine wp_call_spec hConj ?_; dsimp only [vals, Arg.val]
  refine
    ⟨L, st, ar3, cs, x, _, hst, har3, hwfX, hConjPre, fun rc1 st1 ar1 cs1 cxE m1 hrc1 hStep1 => ?_⟩
  dsimp only; refine ⟨fun h11 hwfCx hscCx hDenCx hSpCx hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fguard; fsteps_straight
    have hStep01 := CaStep.trans (CaStep.of_arena hst har3 hExt03) hStep1
    fsep_apply [caUnaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1] at hm1
    have hSubPre : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaBinPre L st1 cs1 diff xPtr cx x cxE
        (CaFullAt st1 cx cxE ⋆ CaFullSlot twoi ⋆ CaUnaryPre L st1 cs1 resPtr xPtr x R)) m1 :=
      caFullSlot_readable_to_binPre_ctx (fperm% hm1)
        (fun mR hR => by
          obtain ⟨_, _, rfl, _, _, hU⟩ := sep_iff.mp hR
          exact CaReadable.mono_mem memSub_union_right (caUnaryPre_to_readable hU))
        (fun mR hR =>
          Or.inl
            (caFullAt_to_caReads (R := CaFullSlot twoi ⋆ CaUnaryPre L st1 cs1 resPtr xPtr x R)
              (fperm% hR)))
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar1, cs1, x, cxE, _, hStep01.1, hStep01.2.2.1,
      caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX, hwfCx, hSubPre,
        fun rc2 st2 ar2 cs2 diffE m2 hrc2 hStep2 => ?_⟩
    dsimp only; refine ⟨fun h12 hwfD hscD hDenD hSpD hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fguard; fsteps_straight
      have hStep02 := CaStep.trans hStep01 hStep2
      have hcs2Wf : cs2.Wf L :=
        (caCtxFullAt_unpack (fperm% hm2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ _) m2)).1
      fsep_apply [caUnaryPre_to_caFullSlot] at hm2
      refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar2, cs2, _, hStep02.1, hStep02.2.2.1, fperm% hm2,
        fun rc3 st3 ar3 cs3 iE m3 hrc3 hStep3 => ?_⟩
      dsimp only; refine ⟨fun h13 hwfI hscI hDenI hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fguard; fsteps_straight
        have hStep03 := CaStep.trans hStep02 hStep3
        have hcs3Wf : cs3.Wf L :=
          (caCtxFullAt_unpack (fperm% hm3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ _) m3)).1
        have hMulPre : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaUnaryPre L st3 cs3 twoi twoi iE
            (CaFullAt st2 diff diffE ⋆ CaFullAt st1 cx cxE ⋆ CaFullSlot resPtr ⋆ R)) m3 := by
          obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
            (fperm% hm3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ (CaFullAt st3 twoi iE ⋆ _)) m3)
          obtain ⟨mA, mR, hu2, hd2, hA, hR⟩ := sep_iff.mp hB
          exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
            unfold CaUnaryPre; simp only [↓reduceIte]
            exact sep_iff.mpr ⟨mA, mR, hu2, hd2, hA, fun h => absurd rfl h, fperm% hR⟩⟩
        refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar3, cs3, iE, _, hStep03.1, hStep03.2.2.1, hwfI, trivial, hMulPre,
          fun rc4 st4 ar4 cs4 twoiE m4 hrc4 hStep4 => ?_⟩
        dsimp only; refine ⟨fun h14 hwfT hscT hDenT _ hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fguard; fsteps_straight
          have hStep04 := CaStep.trans hStep03 hStep4
          have hcs24 := CaCtxState.Extends.trans hStep3.2.2.2.2.1 hStep4.2.2.2.2.1
          have hst24 := PoolState.Extends.trans hStep3.2.1 hStep4.2.1
          have hm4F :
            (CaCtxFullAt L ctx st4 ar4 cs4 ⋆ CaFullAt st4 diff diffE ⋆ CaFullAt st4 twoi twoiE ⋆
              CaFullAt st1 cx cxE ⋆ CaFullSlot resPtr ⋆ R) m4 := by
            fsep_apply [CaFullAt.mono hst24 (p := diff)] at hm4; fperm hm4
          have hDivPre :
            (CaCtxFullAt L ctx st4 ar4 cs4 ⋆ CaBinPre L st4 cs4 resPtr diff twoi diffE twoiE
              (CaFullAt st4 diff diffE ⋆ CaFullAt st4 twoi twoiE ⋆ CaFullAt st1 cx cxE ⋆ R)) m4 :=
            caFullSlot_readable_to_binPre_ctx (fperm% hm4F)
              (fun mR hR =>
                Or.inl
                  (caFullAt_to_caReads (R := CaFullAt st4 twoi twoiE ⋆ CaFullAt st1 cx cxE ⋆ R)
                    (fperm% hR)))
              (fun mR hR =>
                Or.inl
                  (caFullAt_to_caReads (R := CaFullAt st4 diff diffE ⋆ CaFullAt st1 cx cxE ⋆ R)
                    (fperm% hR)))
          have hScDiff : caFieldScale cs (caElemFieldIdx x) = 1 →
            caFieldScale cs4 (caElemFieldIdx diffE) = 1 := fun h1 => by
            rw [caFieldScale_elem_mono hcs2Wf hcs24 hwfD]
            exact hscD (by rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact h1)
              (hscCx h1)
          refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar4, cs4, diffE, twoiE, _, hStep04.1, hStep04.2.2.1,
            caElemWf_mono_ctx hcs24 hwfD, hwfT, hDivPre, fun rc5 st5 ar5 cs5 xr m5 hrc5 hStep5 =>
              ?_⟩
          dsimp only; refine ⟨fun h15 hwfR hscR _ hDenR _ hSpR hm5 => ?_, fun h05 hm5 => ?_⟩
          · subst h15; fsteps_straight
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m5)
              (P := CaFullAt st4 diff diffE ⋆ CaFullAt st4 twoi twoiE ⋆ CaFullAt st1 cx cxE)
              hStep5.2.2.1 (fperm% hm5)
            refine (hQ 1#64 st5 arF cs5 xr m5 (Or.inr rfl)
              (CaStep.trans (CaStep.trans hStep04 hStep5) (CaStep.of_arena hStep5.1 harF hExtF))).1
                rfl
              hwfR (fun h1 => hscR (hScDiff h1) (hscT hscI)) (fun z hz _ => ?_)
              (fun hSp => hSpR (Or.inl (hSpD (Or.inl hSp)))) (fperm% hmF)
            have hTwoI : caDen cs4.toRef twoiE = some (0, CReal.ofRat 2) := by
              rw [hDenT (0, 1) hDenI (fun h => by exfalso; revert h; decide)]; congr 1
              apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
            have hTwoINe : ((0 : CReal), CReal.ofRat 2) ≠ (0, 0) := fun h0 => by
              have := congrArg Prod.snd h0
              have :=
                (CReal.ofRat_inj (p := 2) (q := 0)).mp (by simpa only [CReal.ofRat_zero] using this)
              grind
            have hDS := hDenD z (CComplex.cConj z) (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
              (hDenCx z hz trivial) trivial
            rw [hDenR _ _ (caDen_mono_ctx hcs2Wf hcs24 hDS) hTwoI hTwoINe]
            congr 1; exact cComplex_im_eq_div_two_i z
          · subst h05; fsteps_straight
            exact hFail st5 ar5 cs5 _ m5 (CaStep.trans hStep04 hStep5) (fperm% hm5)
        · subst h04; fguard; fsteps_straight
          exact hFail st4 ar4 cs4 _ m4 (CaStep.trans hStep03 hStep4) (fperm% hm4)
      · subst h03; fguard; fsteps_straight
        exact hFail st3 ar3 cs3 _ m3 (CaStep.trans hStep02 hStep3) (fperm% hm3)
    · subst h02; fguard; fsteps_straight
      fsep_apply [caUnaryPre_mono hStep2.2.1 hStep2.2.2.2.2.1] at hm2
      exact hFailU st2 ar2 cs2 _ m2 (CaStep.trans hStep01 hStep2) (fperm% hm2)
  · subst h01; fguard; fsteps_straight
    fsep_apply [caUnaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1] at hm1
    exact hFailU st1 ar1 cs1 _ m1 (CaStep.trans (CaStep.of_arena hst har3 hExt03) hStep1)
      (fperm% hm1)

theorem ca_abs2_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hConj : Γ.Has "ca_conj" caConjFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec) :
    ∀ xs m Q X, caAbs2FullSpec xs m Q X → Func.wp Γ ca_abs2.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack hm).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (fperm% hmF)
  have hFailU : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
        Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      fsep_apply [caUnaryPre_to_caFullSlot] at hm'
      exact hFail st' ar' cs' P m' hSt' (fperm% hm')
  dsimp only [Func.wp, ca_abs2, ca_abs2_body]
  fsteps_straight; refine wp_ld (caCtxFullAt_load_poly hm) ?_
  fsteps_straight; refine wp_ld (caCtxFullAt_load_arena hm) ?_; fsteps_straight
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hm
    (fun cx ar1 m1 har1 hExt1 hm1 => ?_)
  fguard_ok (hFailU st ar1 cs _ m1 (CaStep.of_arena hst har1 hExt1) (fperm% hm1)) => h1Nz
  simp only [h1Nz, ↓reduceIte] at hm1
  fsep_apply [region144_to_caFullSlot] at hm1
  have hConjPre : (CaCtxFullAt L ctx st ar1 cs ⋆ CaUnaryPre L st cs cx xPtr x
      (CaUnaryPre L st cs resPtr xPtr x R)) m1 :=
    caFullSlot_readable_to_unaryPre_ctx (fperm% hm1) (fun _ hR => caUnaryPre_to_readable hR)
  fsteps_straight
  refine wp_call_spec hConj ?_; dsimp only [vals, Arg.val]
  refine
    ⟨L, st, ar1, cs, x, _, hst, har1, hwfX, hConjPre, fun rc1 st1 ar2 cs1 cxE m2 hrc1 hStep1 => ?_⟩
  dsimp only; refine ⟨fun h11 hwfCx hscCx hDenCx hSpCx hm2 => ?_, fun h01 hm2 => ?_⟩
  · subst h11; fguard; fsteps_straight
    have hStep01 := CaStep.trans (CaStep.of_arena hst har1 hExt1) hStep1
    fsep_apply [caUnaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1] at hm2
    have hMulPre : (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ CaBinPre L st1 cs1 resPtr xPtr cx x cxE
        (CaFullAt st1 cx cxE ⋆ R)) m2 :=
      caUnaryPre_to_binPre_ctx (fperm% hm2)
        (fun mF hF => caFullAt_to_caReads (R := emp) (fperm% hF))
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar2, cs1, x, cxE, _, hStep01.1, hStep01.2.2.1,
      caElemWf_mono_ctx hStep1.2.2.2.2.1 hwfX, hwfCx, hMulPre,
        fun rc2 st2 ar3 cs2 xr m3 hrc2 hStep2 => ?_⟩
    dsimp only; refine ⟨fun h12 hwfR hscR hDenR _ hSpR hm3 => ?_, fun h02 hm3 => ?_⟩
    · subst h12; fsteps_straight
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m3)
        (P := CaFullAt st1 cx cxE) hStep2.2.2.1 (fperm% hm3)
      refine (hQ 1#64 st2 arF cs2 xr m3 (Or.inr rfl)
        (CaStep.trans (CaStep.trans hStep01 hStep2) (CaStep.of_arena hStep2.1 harF hExtF))).1 rfl
        hwfR
          (fun h1 =>
            hscR (by rw [caFieldScale_elem_mono hcsWf hStep1.2.2.2.2.1 hwfX]; exact h1) (hscCx h1))
        (fun z hz _ => ?_) (fun hSp => hSpR (Or.inl hSp)) (fperm% hmF)
      rw [hDenR z (CComplex.cConj z) (caDen_mono_ctx hcsWf hStep1.2.2.2.2.1 hz)
        (hDenCx z hz trivial)]
      congr 1; exact cComplex_abs2_eq_mul_conj z
    · subst h02; fsteps_straight
      exact hFail st2 ar3 cs2 _ m3 (CaStep.trans hStep01 hStep2) (fperm% hm3)
  · subst h01; fguard; fsteps_straight
    fsep_apply [caUnaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1] at hm2
    exact hFailU st1 ar2 cs1 _ m2 (CaStep.trans (CaStep.of_arena hst har1 hExt1) hStep1)
      (fperm% hm2)

#assert_std3 ca_conj_ext_gen_wp
#assert_std3 ca_eval_mpoly_ca_wp
#assert_std3 ca_conj_wp
#assert_std3 ca_re_wp
#assert_std3 ca_im_wp
#assert_std3 ca_abs2_wp

end

end LeanQbe.T.Examples.Flint.Proofs
