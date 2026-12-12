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
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtReuse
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
# FrameCalc WP Soundness Proofs for `ca_sqrt` & `ca_abs` (`Flint/Proofs/CaSqrtMain.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fns 42–43 of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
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

public section



private def CaReadsKeep (st : PoolState) (xPtr : BitVec 64) (x : CaElemRef)
    (R : Mem 64 → Prop) (mR : Mem 64) : Prop :=
  CaReads st mR xPtr x ∧ R mR

private theorem caSqrt_ld_special {st : PoolState} {cs : CaCtxState} {xPtr : BitVec 64}
    {x : CaElemRef} {m : Mem 64} (hwfX : CaElemWf cs x) (hRd : CaReads st m xPtr x) :
    ∃ sp : BitVec 64, loadVal m i64 (xPtr + 8#64) = some sp ∧
      (sp = 0#64 ↔ ∀ tag, x ≠ .special tag) := by
  cases x with
  | rat _ => exact ⟨0#64, hRd.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
  | nf _ _ => exact ⟨0#64, hRd.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
  | mpolyQ _ _ _ => exact ⟨0#64, hRd.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
  | special tag =>
    have hNz : BitVec.ofNat 64 tag ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      have hPos : 0 < tag := hwfX.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfX.2, show (0#64 : BitVec 64).toNat = 0 from rfl]
        at h1
      omega
    exact ⟨BitVec.ofNat 64 tag, hRd.2.1, ⟨fun h => absurd h hNz, fun h => absurd rfl (h tag)⟩⟩

private theorem caSqrt_ld_fieldIdx {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {xPtr : BitVec 64} {x : CaElemRef} {m : Mem 64}
    (hcsWf : cs.Wf L) (hwfX : CaElemWf cs x) (hNotSp : ∀ tag, x ≠ .special tag)
    (hRd : CaReads st m xPtr x) :
    ∃ fiW : BitVec 64, loadVal m i64 xPtr = some fiW ∧
      (fiW = 0#64 → ∃ q : Rat, x = .rat q) ∧ (fiW ≠ 0#64 → ∀ q : Rat, x ≠ .rat q) := by
  cases x with
  | rat q => exact ⟨0#64, hRd.1, fun _ => ⟨q, rfl⟩, fun h => absurd rfl h⟩
  | nf fi _ =>
    have hNz : BitVec.ofNat 64 fi ≠ 0#64 := fun h0 => by
      have hfiLt : fi < L.fieldCap := Nat.lt_of_lt_of_le hwfX.1 hcsWf.2.2.1
      have : L.fieldCap < 2 ^ 24 := hcsWf.1.2.2.2.2.2.2.1
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
      subst h1; obtain ⟨_, _, hG⟩ := hwfX.2.1; rw [hcsWf.2.2.2.2.1] at hG; cases hG
    exact ⟨BitVec.ofNat 64 fi, hRd.1, fun h => absurd h hNz, fun _ _ h => by cases h⟩
  | mpolyQ fi _ _ =>
    have hNz : BitVec.ofNat 64 fi ≠ 0#64 := fun h0 => by
      obtain ⟨_, _, _, _, _, hG, _⟩ := hwfX
      have hfiLt : fi < L.fieldCap :=
        Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hG).1 hcsWf.2.2.1
      have : L.fieldCap < 2 ^ 24 := hcsWf.1.2.2.2.2.2.2.1
      have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
      subst h1; rw [hcsWf.2.2.2.2.1] at hG; cases hG
    exact ⟨BitVec.ofNat 64 fi, hRd.1, fun h => absurd h hNz, fun _ _ h => by cases h⟩
  | special tag => exact absurd rfl (hNotSp tag)

private theorem caSqrt_alloc5_slots {p1 p2 p3 p4 p5 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p1 144 ⋆ region p2 144 ⋆ region p3 144 ⋆ region p4 144 ⋆ region p5 144 ⋆ F) m) :
    (CaFullSlot p1 ⋆ CaFullSlot p2 ⋆ CaFullSlot p3 ⋆ CaFullSlot p4 ⋆ CaFullSlot p5 ⋆ F) m := by
  have s1 := sep_mono (P' := CaFullSlot p1) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm : (region p1 144 ⋆ _) m)
  have s2 := sep_mono (P' := CaFullSlot p2) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s1 : (region p2 144 ⋆ _) m)
  have s3 := sep_mono (P' := CaFullSlot p3) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s2 : (region p3 144 ⋆ _) m)
  have s4 := sep_mono (P' := CaFullSlot p4) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s3 : (region p4 144 ⋆ _) m)
  have s5 := sep_mono (P' := CaFullSlot p5) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s4 : (region p5 144 ⋆ _) m)
  framecalc using s5

private theorem caSqrt_alloc3_slots {radPtr scalePtr eslot : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region radPtr 144 ⋆ region scalePtr 144 ⋆ region eslot 8 ⋆ F) m) :
    ∃ wEs : BitVec 64, (cell64 eslot wEs ⋆ CaFullSlot radPtr ⋆ CaFullSlot scalePtr ⋆ F) m := by
  obtain ⟨mEs, mOEs, huEs, hdEs, hEs, hOEs⟩ :=
    sep_iff.mp (by framecalc using hm : (region eslot 8 ⋆ _) m)
  obtain ⟨wEs, hwEs⟩ := region8_to_cell64 hEs
  have hT1 := sep_iff.mpr ⟨mEs, mOEs, huEs, hdEs, hwEs, hOEs⟩
  have s1 := sep_mono (P' := CaFullSlot radPtr) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hT1 : (region radPtr 144 ⋆ _) m)
  have s2 := sep_mono (P' := CaFullSlot scalePtr) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s1 : (region scalePtr 144 ⋆ _) m)
  exact ⟨wEs, by framecalc using s2⟩

private theorem caSqrt_mpoly_isOne_pre {L : CaCtxLayout} {ctx xPtr : BitVec 64}
    {st stK : PoolState} {ar4 : ArenaState} {csK : CaCtxState} {fi : Nat}
    {Nx Dx : FmpzMpoly} {R F : Mem 64 → Prop} {m4 : Mem 64} (hStExt : st.Extends stK)
    (hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆
      CaReadPre L stK csK xPtr (.mpolyQ fi Nx Dx) (CaReadsKeep st xPtr (.mpolyQ fi Nx Dx) R) ⋆ F)
      m4) :
    ∃ Fp : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr stK ⋆ (fun mR => FmpzMpolyReads stK mR (xPtr + 104#64) Dx ∧
        (Fp stK ⋆
          CaReadPre L stK csK xPtr (.mpolyQ fi Nx Dx) (CaReadsKeep st xPtr (.mpolyQ fi Nx Dx) R) ⋆
          F) mR)) m4 := by
  obtain ⟨Fp, hSpP, _, _⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆ _) m4)
  obtain ⟨mBi, mO, huBi, hdBi, hBi, hO⟩ := sep_iff.mp (by framecalc using hSpP :
    (BiPool.At L.poolPtr stK ⋆ (Fp stK ⋆
      CaReadPre L stK csK xPtr (.mpolyQ fi Nx Dx) (CaReadsKeep st xPtr (.mpolyQ fi Nx Dx) R) ⋆ F))
      m4)
  have hDxInO : FmpzMpolyReads stK mO (xPtr + 104#64) Dx := by
    obtain ⟨_, _, huX, hdX, ⟨_, hRdXInit, _⟩, _⟩ := sep_iff.mp (by framecalc using hO :
      (CaReadPre L stK csK xPtr (.mpolyQ fi Nx Dx) (CaReadsKeep st xPtr (.mpolyQ fi Nx Dx) R) ⋆ _)
        mO)
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using
      (CaReads.mono_mem (by rw [← huX]; exact memSub_union_left hdX)
        (CaReads.mono hStExt hRdXInit)).2.2.2.2.2
  exact ⟨Fp, sep_iff.mpr ⟨mBi, mO, huBi, hdBi, hBi, ⟨hDxInO, hO⟩⟩⟩

private theorem caSqrt_do_copy_wp (Γ : Env) (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candPtr eslot wEs radPtr scalePtr : BitVec 64}
    {st stK : PoolState} {ar ar4 : ArenaState} {cs csK : CaCtxState}
    {x : CaElemRef} {zx : CComplex} {R PDrop : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {J : Cont []} {m4 : Mem 64}
    (hcsWf : cs.Wf L) (hcsKWf : csK.Wf L) (hStep04 : CaStep st stK ar ar4 cs csK)
    (hwfX : CaElemWf cs x) (hscX : caFieldScale cs (caElemFieldIdx x) = 1)
    (hDenX : caDen cs.toRef x = some zx)
    (hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
      cell64 eslot wEs ⋆ CaFullSlot radPtr ⋆ CaFullAt stK scalePtr (.rat 1) ⋆
      CaReadPre L stK csK xPtr x (CaReadsKeep st xPtr x R) ⋆ PDrop) m4)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st' cs' xPtr x (CaReadsKeep st xPtr x R)) m' → Q (0#64, ()) m')
    (hJ : ∀ mB, (∃ stJ arJ csJ radE scaleE dVal P',
      CaStep st stJ ar arJ cs csJ ∧ CaElemWf csJ radE ∧ CaElemWf csJ scaleE ∧
      caFieldScale csJ (caElemFieldIdx radE) = 1 ∧ caFieldScale csJ (caElemFieldIdx scaleE) = 1 ∧
      dVal ≠ (0, 0) ∧ caDen csJ.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) ∧
      caDen csJ.toRef scaleE = some dVal ∧ (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) ∧
      (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
       cell64 eslot wEs ⋆ CaFullAt stJ radPtr radE ⋆
       CaReadPre L stJ csJ scalePtr scaleE
         (CaReadPre L stJ csJ xPtr x (CaReadsKeep st xPtr x R) ⋆ P')) mB) → J () mB) :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
         (Arg.var ctx, Arg.var radPtr, Arg.var xPtr, ()) fun pCp =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pCp.1, Arg.imm 0, ()) } fun bCp =>
       .jnz (Arg.var bCp.1) (.ret (Arg.imm 0, ())) (.jump J ())) m4 := by
  let R' := CaReadsKeep st xPtr x R
  have hCpPre : (CaCtxFullAt L ctx stK ar4 csK ⋆ CaUnaryPre L stK csK radPtr xPtr x
      (CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆
       CaFullAt stK scalePtr (.rat 1) ⋆ CaReadPre L stK csK xPtr x R' ⋆ PDrop)) m4 :=
    caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm4)
      (fun mR hR => by
        obtain ⟨_, _, rfl, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp
          (by framecalc using hR : (CaReadPre L stK csK xPtr x R' ⋆ _) mR)
        exact CaReadable.mono_mem (memSub_union_left hdX) hRdX)
  refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
  refine Or.inl ⟨L, stK, ar4, csK, x, _, hStep04.1, hStep04.2.2.1,
    caElemWf_mono_ctx hStep04.2.2.2.2.1 hwfX, hCpPre, fun rcCp arCp mCp hrcCp harCp hExtCp => ?_⟩
  have hStepCp := CaStep.trans hStep04 (CaStep.of_arena hStep04.1 harCp hExtCp)
  dsimp only; refine ⟨fun h1Cp hmCp => ?_, fun h0Cp hmCp => ?_⟩
  · subst h1Cp; fbranch hbad _hok; · exact absurd hbad (by decide)
    wp_unfold
    have h1Ne0 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := fun h => by
      have hlt := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
      rw [CReal.ofRat_zero, CReal.ofRat_one] at hlt
      exact hlt.2 (congrArg Prod.fst h).symm
    have hmCpSc : (CaCtxFullAt L ctx stK arCp csK ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
        cell64 eslot wEs ⋆ CaFullAt stK radPtr x ⋆
        CaReadPre L stK csK scalePtr (.rat 1) (CaReadPre L stK csK xPtr x R' ⋆
          (CaFullAt stK scalePtr (.rat 1) ⋆ PDrop))) mCp := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hmCp :
        ((CaCtxFullAt L ctx stK arCp csK ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
          cell64 eslot wEs ⋆ CaFullAt stK radPtr x) ⋆
         (CaReadPre L stK csK xPtr x R' ⋆ (CaFullAt stK scalePtr (.rat 1) ⋆ PDrop))) mCp)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
        ⟨Or.inl (caFullAt_to_caReads (R := CaReadPre L stK csK xPtr x R' ⋆ PDrop)
          (by framecalc using hO)), hO⟩⟩
    refine hJ mCp ⟨stK, arCp, csK, x, .rat 1, (1, 0), _, hStepCp,
      caElemWf_mono_ctx hStep04.2.2.2.2.1 hwfX, trivial,
      by rw [caFieldScale_elem_mono hcsWf hStep04.2.2.2.2.1 hwfX]; exact hscX,
      caFieldScale_zero hcsKWf, h1Ne0, ?_, by simp [caDen, CReal.ofRat_one],
      fun _ _ _ => rfl, by framecalc using hmCpSc⟩
    rw [caDen_mono_ctx hcsWf hStep04.2.2.2.2.1 hDenX]
    congr 1; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  · subst h0Cp; fbranch _hok hbad
    · wp_unfold; exact hFail stK arCp csK _ mCp hStepCp (by framecalc using hmCp)
    · exact absurd rfl hbad

private theorem caSqrt_scale_nf_wp (Γ : Env)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candPtr eslot wEs radPtr scalePtr xdenH : BitVec 64}
    {st stK : PoolState} {ar ar4 : ArenaState} {cs csK : CaCtxState}
    {fi xden : Nat} {poly : FmpqPoly} {zx : CComplex} {R PDrop : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {Jrad : Cont []} {m4 : Mem 64}
    (hcsWf : cs.Wf L) (hcsKWf : csK.Wf L) (hStep04 : CaStep st stK ar ar4 cs csK)
    (hwfX : CaElemWf cs (.nf fi poly)) (hscX : caFieldScale cs (caElemFieldIdx (.nf fi poly)) = 1)
    (hDenX : caDen cs.toRef (.nf fi poly) = some zx) (hxDenPos : 0 < xden)
    (hxDenD : BigInt.Denotes stK xdenH (xden : Int))
    (hldXDen : loadVal m4 i64 (xPtr + 40#64) = some xdenH)
    (hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
      cell64 eslot wEs ⋆ CaFullSlot radPtr ⋆ CaFullAt stK scalePtr (.rat 1) ⋆
      CaReadPre L stK csK xPtr (.nf fi poly) (CaReadsKeep st xPtr (.nf fi poly) R) ⋆ PDrop) m4)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st' cs' xPtr (.nf fi poly) (CaReadsKeep st xPtr (.nf fi poly) R)) m' →
      Q (0#64, ()) m')
    (hJrad : ∀ mB, (∃ stJ arJ csJ radE scaleE dVal P',
      CaStep st stJ ar arJ cs csJ ∧ CaElemWf csJ radE ∧ CaElemWf csJ scaleE ∧
      caFieldScale csJ (caElemFieldIdx radE) = 1 ∧ caFieldScale csJ (caElemFieldIdx scaleE) = 1 ∧
      dVal ≠ (0, 0) ∧ caDen csJ.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) ∧
      caDen csJ.toRef scaleE = some dVal ∧ (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) ∧
      (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
       cell64 eslot wEs ⋆ CaFullAt stJ radPtr radE ⋆
       CaReadPre L stJ csJ scalePtr scaleE
         (CaReadPre L stJ csJ xPtr (.nf fi poly) (CaReadsKeep st xPtr (.nf fi poly) R) ⋆ P')) mB) →
      Jrad () mB) :
    wp Γ Q X
      (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 40, ()) } fun pDen =>
       .load i64 (Arg.var pDen.1) fun ldDen =>
       .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_fmpz"
         (Arg.var ctx, Arg.var scalePtr, Arg.var ldDen, ()) fun _ =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
         (Arg.var ctx, Arg.var radPtr, Arg.var xPtr, Arg.var scalePtr, ()) fun pM1 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pM1.1, Arg.imm 0, ()) } fun bM1 =>
       .jnz (Arg.var bM1.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
            (Arg.var ctx, Arg.var radPtr, Arg.var radPtr, Arg.var scalePtr, ()) fun pM2 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pM2.1, Arg.imm 0, ()) }
            fun bM2 =>
          .jnz (Arg.var bM2.1) (.ret (Arg.imm 0, ())) (.jump Jrad ()))) m4 := by
  let R' := CaReadsKeep st xPtr (.nf fi poly) R
  wp_unfold; refine ⟨xdenH, hldXDen, ?_⟩
  have hm4ScSl := sep_mono (P' := CaFullSlot scalePtr) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm4 : (CaFullAt stK scalePtr (.rat 1) ⋆ _) m4)
  refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stK, ar4, csK, (xden : Int), _, hStep04.1, hStep04.2.2.1, hxDenD,
    by framecalc using hm4ScSl, fun ar5 m5 har5 hE5 hm5 => ?_⟩
  dsimp only
  have hStep05' := CaStep.trans hStep04 (CaStep.of_arena hStep04.1 har5 hE5)
  have hMul1Pre : (CaCtxFullAt L ctx stK ar5 csK ⋆
      CaBinPre L stK csK radPtr xPtr scalePtr (.nf fi poly) (.rat ((xden : Int) : Rat))
        (CaFullAt stK scalePtr (.rat ((xden : Int) : Rat)) ⋆ CaFullSlot resPtr ⋆
         CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆ CaReadPre L stK csK xPtr (.nf fi poly) R' ⋆
         PDrop)) m5 :=
    caFullSlot_readable_to_binPre_ctx (by framecalc using hm5)
      (fun mR hR => by
        obtain ⟨_, _, rfl, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp
          (by framecalc using hR : (CaReadPre L stK csK xPtr (.nf fi poly) R' ⋆ _) mR)
        exact CaReadable.mono_mem (memSub_union_left hdX) hRdX)
      (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
        cell64 eslot wEs ⋆ CaReadPre L stK csK xPtr (.nf fi poly) R' ⋆ PDrop)
        (by framecalc using hR)))
  have hscXK : caFieldScale csK (caElemFieldIdx (.nf fi poly)) = 1 := by
    rw [caFieldScale_elem_mono hcsWf hStep04.2.2.2.2.1 hwfX]; exact hscX
  refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stK, ar5, csK, .nf fi poly, .rat ((xden : Int) : Rat), _, hStep05'.1, har5,
    caElemWf_mono_ctx hStep04.2.2.2.2.1 hwfX, trivial, hMul1Pre,
    fun rcM1 stM1 arM1 csM1 rad1 mM1 hrcM1 hStepM1 => ?_⟩
  have hStep0M1 := CaStep.trans hStep05' hStepM1
  dsimp only; refine ⟨fun h1M1 hwfR1 hscR1 hDenR1 _ hmM1 => ?_, fun h0M1 hmM1 => ?_⟩
  · subst h1M1; fbranch hbadM1 _hokM1; · exact absurd hbadM1 (by decide)
    have hcsM1Wf : csM1.Wf L := (caCtxFullAt_unpack
      (by framecalc using hmM1 : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ _) mM1)).1
    have hmM1L : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ CaFullAt stM1 radPtr rad1 ⋆
        CaFullAt stM1 scalePtr (.rat ((xden : Int) : Rat)) ⋆ CaFullSlot resPtr ⋆
        CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆ CaReadPre L stM1 csM1 xPtr (.nf fi poly) R' ⋆
        PDrop) mM1 := by
      have s1 := sep_mono (P' := CaFullAt stM1 scalePtr (.rat ((xden : Int) : Rat)))
        (fun _ h => CaFullAt.mono hStepM1.2.1 h)
        (by framecalc using hmM1 : (CaFullAt stK scalePtr _ ⋆ _) mM1)
      have s2 := sep_mono (P := CaReadPre L stK csK xPtr (.nf fi poly) R')
        (P' := CaReadPre L stM1 csM1 xPtr (.nf fi poly) R')
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepM1.2.1 hStepM1.2.2.2.2.1 hr, hR⟩)
        (by framecalc using s1 : (CaReadPre L stK csK xPtr (.nf fi poly) R' ⋆ _) mM1)
      framecalc using s2
    have hMul2Pre : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆
        CaBinPre L stM1 csM1 radPtr radPtr scalePtr rad1 (.rat ((xden : Int) : Rat))
          (CaFullAt stM1 scalePtr (.rat ((xden : Int) : Rat)) ⋆ CaFullSlot resPtr ⋆
           CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆
           CaReadPre L stM1 csM1 xPtr (.nf fi poly) R' ⋆ PDrop)) mM1 := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (by framecalc using hmM1L :
        (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ (CaFullAt stM1 radPtr rad1 ⋆ _)) mM1)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        caFullAt_caReads_to_binPre_self (L := L) (st := stM1) (cs := csM1) (by framecalc using hO)
          (fun _ hR => caFullAt_to_caReads (R := CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
            cell64 eslot wEs ⋆ CaReadPre L stM1 csM1 xPtr (.nf fi poly) R' ⋆ PDrop)
            (by framecalc using hR))⟩
    refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM1, arM1, csM1, rad1, .rat ((xden : Int) : Rat), _, hStep0M1.1, hStep0M1.2.2.1,
      hwfR1, trivial, hMul2Pre, fun rcM2 stM2 arM2 csM2 rad2 mM2 hrcM2 hStepM2 => ?_⟩
    have hStep0M2 := CaStep.trans hStep0M1 hStepM2
    dsimp only; refine ⟨fun h1M2 hwfR2 hscR2 hDenR2 _ hmM2 => ?_, fun h0M2 hmM2 => ?_⟩
    · subst h1M2; fbranch hbadM2 _hokM2; · exact absurd hbadM2 (by decide)
      wp_unfold
      have hcsM2Wf : csM2.Wf L := (caCtxFullAt_unpack
        (by framecalc using hmM2 : (CaCtxFullAt L ctx stM2 arM2 csM2 ⋆ _) mM2)).1
      have hmM2Sc : (CaCtxFullAt L ctx stM2 arM2 csM2 ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
          cell64 eslot wEs ⋆ CaFullAt stM2 radPtr rad2 ⋆
          CaReadPre L stM2 csM2 scalePtr (.rat ((xden : Int) : Rat))
            (CaReadPre L stM2 csM2 xPtr (.nf fi poly) R' ⋆
              (CaFullAt stM2 scalePtr (.rat ((xden : Int) : Rat)) ⋆ PDrop))) mM2 := by
        have s1 := sep_mono (P' := CaFullAt stM2 scalePtr (.rat ((xden : Int) : Rat)))
          (fun _ h => CaFullAt.mono hStepM2.2.1 h)
          (by framecalc using hmM2 : (CaFullAt stM1 scalePtr _ ⋆ _) mM2)
        have s2 := sep_mono (P := CaReadPre L stM1 csM1 xPtr (.nf fi poly) R')
          (P' := CaReadPre L stM2 csM2 xPtr (.nf fi poly) R')
          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepM2.2.1 hStepM2.2.2.2.2.1 hr, hR⟩)
          (by framecalc using s1 : (CaReadPre L stM1 csM1 xPtr (.nf fi poly) R' ⋆ _) mM2)
        obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using s2 :
          ((CaCtxFullAt L ctx stM2 arM2 csM2 ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
            cell64 eslot wEs ⋆ CaFullAt stM2 radPtr rad2) ⋆
           (CaReadPre L stM2 csM2 xPtr (.nf fi poly) R' ⋆
            (CaFullAt stM2 scalePtr (.rat ((xden : Int) : Rat)) ⋆ PDrop))) mM2)
        exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
          ⟨Or.inl (caFullAt_to_caReads (R := CaReadPre L stM2 csM2 xPtr (.nf fi poly) R' ⋆ PDrop)
            (by framecalc using hO)), hO⟩⟩
      have hdNe0 : (CReal.ofRat ((xden : Int) : Rat), (0 : CReal)) ≠ (0, 0) := fun h0 => by
        have := (CReal.ofRat_inj (p := ((xden : Int) : Rat)) (q := 0)).mp (congrArg Prod.fst h0)
        have hpos := Rat.natCast_pos.mpr hxDenPos; rw [Rat.intCast_natCast] at this; grind
      have hDenR1' : caDen csM1.toRef rad1 =
          some (CComplex.cMul zx (CReal.ofRat ((xden : Int) : Rat), 0)) :=
        (hDenR1 (caFieldCompatible_of_scale_one hscXK (caFieldScale_zero hcsKWf))).1 _ _
          (caDen_mono_ctx hcsWf hStep04.2.2.2.2.1 hDenX) rfl
      have hDenR2' : caDen csM2.toRef rad2 =
          some (CComplex.cMul (CComplex.cMul zx (CReal.ofRat ((xden : Int) : Rat), 0))
            (CReal.ofRat ((xden : Int) : Rat), 0)) :=
        (hDenR2 (caFieldCompatible_of_scale_one (hscR1 hscXK (caFieldScale_zero hcsKWf))
          (caFieldScale_zero hcsM1Wf))).1 _ _ hDenR1' rfl
      refine hJrad mM2 ⟨stM2, arM2, csM2, rad2, .rat ((xden : Int) : Rat),
        (CReal.ofRat ((xden : Int) : Rat), 0), _, hStep0M2, hwfR2, trivial,
        hscR2 (hscR1 hscXK (caFieldScale_zero hcsKWf)) (caFieldScale_zero hcsM1Wf),
        caFieldScale_zero hcsM2Wf, hdNe0, hDenR2', rfl,
        fun q hq hq1 => by cases hq; rw [hq1, CReal.ofRat_one], by framecalc using hmM2Sc⟩
    · subst h0M2; fbranch _hokM2 hbadM2
      · wp_unfold
        have s1 := sep_mono (P := CaReadPre L stM1 csM1 xPtr (.nf fi poly) R')
          (P' := CaReadPre L stM2 csM2 xPtr (.nf fi poly) R')
          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepM2.2.1 hStepM2.2.2.2.2.1 hr, hR⟩)
          (by framecalc using hmM2 : (CaReadPre L stM1 csM1 xPtr (.nf fi poly) R' ⋆ _) mM2)
        exact hFail stM2 arM2 csM2 _ mM2 hStep0M2 (by framecalc using s1)
      · exact absurd rfl hbadM2
  · subst h0M1; fbranch _hokM1 hbadM1
    · wp_unfold
      have s1 := sep_mono (P := CaReadPre L stK csK xPtr (.nf fi poly) R')
        (P' := CaReadPre L stM1 csM1 xPtr (.nf fi poly) R')
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepM1.2.1 hStepM1.2.2.2.2.1 hr, hR⟩)
        (by framecalc using hmM1 : (CaReadPre L stK csK xPtr (.nf fi poly) R' ⋆ _) mM1)
      exact hFail stM1 arM1 csM1 _ mM1 hStep0M1 (by framecalc using s1)
    · exact absurd rfl hbadM1

private theorem caSqrt_pack_special {st : PoolState} {resPtr : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 resPtr 0#64 ⋆ cell64 (resPtr + 8#64) 1#64 ⋆
      BigRat.AtRat st (resPtr + 16#64) 0 ⋆ region (resPtr + 32#64) 112 ⋆ F) m) :
    (CaFullAt st resPtr (.special 1) ⋆ F) m := by
  have hm2r := sep_mono (P' := region (resPtr + 16#64) 16)
    (fun _ h => bigRatSlot_to_region16 (bigRatAtRat_to_slot h))
    (by framecalc using hm : (BigRat.AtRat st (resPtr + 16#64) 0 ⋆ _) m)
  have hm2m := region_merge_step (p := resPtr + 16#64) (a := 16) (b := 112) (by decide)
    (by framecalc using hm2r :
      (region (resPtr + 16#64) 16 ⋆ region (resPtr + 16#64 + 16#64) 112 ⋆ _) m)
  obtain ⟨mR, mOR, huR, hdR, hR, hOR⟩ := sep_iff.mp (by framecalc using hm2m :
    ((cell64 resPtr 0#64 ⋆ cell64 (resPtr + 8#64) 1#64 ⋆ region (resPtr + 16#64) 128) ⋆ F) m)
  exact sep_iff.mpr ⟨mR, mOR, huR, hdR, ⟨0#64, hR⟩, hOR⟩

private theorem ca_sqrt_wp_special (Γ : Env) (hInit : Γ.Has "ca_init" caInitFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {tag : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hcsWf : cs.Wf L) (hwfX : CaElemWf cs (.special tag))
    (hmRaw : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆
      (fun mR => CaReads st mR xPtr (.special tag) ∧ R mR)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx (.special tag)) = 1 →
          caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ q : Rat, CaElemRef.special tag = .rat q →
          caDen cs'.toRef xr = some (caComplexSqrt (CReal.ofRat q, 0))) →
        (∀ z : CComplex, caDen cs.toRef (.special tag) = some z → cs.CanonQuad →
          caFieldScale cs (caElemFieldIdx (.special tag)) = 1 →
          (∃ w : CComplex, caDen cs'.toRef xr = some w ∧ CComplex.cMul w w = z) ∨
          ∃ t, xr = .special t) →
        ((∃ t, CaElemRef.special tag = .special t) → ∃ t, xr = .special t) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_sqrt.body (ctx, resPtr, xPtr, ()) m Q X := by
  have hRdX0 : CaReads st m xPtr (.special tag) := by
    obtain ⟨_, _, rfl, _, _, ⟨hRd, _⟩⟩ := sep_iff.mp hmRaw
    exact CaReads.mono_mem memSub_union_right hRd
  dsimp only [Func.wp, ca_sqrt, ca_sqrt_body]; wp_unfold
  have hNz : BitVec.ofNat 64 tag ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h; have hPos : 0 < tag := hwfX.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfX.2, show (0#64 : BitVec 64).toNat = 0 from rfl]
      at h1
    omega
  refine ⟨BitVec.ofNat 64 tag, hRdX0.2.1, ?_⟩
  fbranch _hSpNz hSp0; rotate_left; · exact absurd hSp0 hNz
  obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DR0, hS0⟩, hOS0⟩ := sep_iff.mp
    (by framecalc using hmRaw : (CaFullSlot resPtr ⋆ _) m)
  have hmHdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hst, by framecalc using hmHdr, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  have hm1Rat := sep_mono (P' := CaFullAt st resPtr (.rat 0)) (fun _ h => caInitAt_to_rat0 h)
    (by framecalc using hm1 : (CaInitAt st resPtr ⋆ _) m1)
  dsimp only [CaFullAt] at hm1Rat
  obtain ⟨hst1, hm2⟩ :=
    store_cell64 (m := m1) 1#64 (by framecalc using hm1Rat : (cell64 (resPtr + 8#64) 0#64 ⋆ _) m1)
  refine ⟨hst1, ?_⟩
  generalize storeMem m1 i64 (resPtr + 8#64) 1#64 = ms1 at hm2 ⊢
  have hAtSp := caSqrt_pack_special (m := ms1) (by framecalc using hm2)
  obtain ⟨arF, harF, hExtF, hmF⟩ :=
    caCtxFullAt_retire_any (m := ms1) (P := MemDom DR0) har (by framecalc using hAtSp)
  obtain ⟨mL, mR0, hu, hd, hL, ⟨_, hR0⟩⟩ := sep_iff.mp (by framecalc using hmF :
    ((CaCtxFullAt L ctx st arF cs ⋆ CaFullAt st resPtr (.special 1)) ⋆
      (fun mR => CaReads st mR xPtr (.special tag) ∧ R mR)) ms1)
  exact (hQ 1#64 st arF cs (.special 1) ms1 (Or.inr rfl) (CaStep.of_arena hst harF hExtF)).1 rfl
    ⟨by decide, by decide⟩ (fun _ => caFieldScale_zero hcsWf) (fun _ h => by cases h)
    (fun _ _ _ _ => Or.inr ⟨1, rfl⟩) (fun _ => ⟨1, rfl⟩)
    (by have ht := sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)

private theorem ca_sqrt_wp_rat (Γ : Env) (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf)
    (hmRaw : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆
      (fun mR => CaReads st mR xPtr (.rat q) ∧ R mR)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx (.rat q)) = 1 →
          caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ q' : Rat, CaElemRef.rat q = .rat q' →
          caDen cs'.toRef xr = some (caComplexSqrt (CReal.ofRat q', 0))) →
        (∀ z : CComplex, caDen cs.toRef (.rat q) = some z → cs.CanonQuad →
          caFieldScale cs (caElemFieldIdx (.rat q)) = 1 →
          (∃ w : CComplex, caDen cs'.toRef xr = some w ∧ CComplex.cMul w w = z) ∨
          ∃ t, xr = .special t) →
        ((∃ t, CaElemRef.rat q = .special t) → ∃ t, xr = .special t) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_sqrt.body (ctx, resPtr, xPtr, ()) m Q X := by
  have hRdX0 : CaReads st m xPtr (.rat q) := by
    obtain ⟨_, _, rfl, _, _, ⟨hRd, _⟩⟩ := sep_iff.mp hmRaw
    exact CaReads.mono_mem memSub_union_right hRd
  dsimp only [Func.wp, ca_sqrt, ca_sqrt_body]; wp_unfold
  refine ⟨0#64, hRdX0.2.1, ?_⟩; fbranch hbad _h0; · exact absurd rfl hbad
  refine ⟨0#64, hRdX0.1, ?_⟩; fbranch _h0 hbad2; rotate_left; · exact absurd rfl hbad2
  have hRatPre : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆
      (fun mR => BigRatReads st mR (xPtr + 16#64) q ∧ R mR)) m := by
    obtain ⟨mL, mO, hu, hd, hL, ⟨hRdQ, hR⟩⟩ := sep_iff.mp hmRaw
    exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨hRdQ.2.2, hR⟩⟩
  refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, q, _, hst, har, hRatPre, fun rc1 st1 ar1 cs1 xr m1 hrc1 hStep1 => ?_⟩
  dsimp only; refine ⟨fun h11 hwfR hscR hDenR hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; wp_unfold
    refine (hQ 1#64 st1 ar1 cs1 xr m1 (Or.inr rfl) hStep1).1 rfl hwfR (fun _ => hscR)
      (fun q' hq => by cases hq; exact hDenR)
      (fun z hz _ _ => by
        simp only [caDen] at hz; have := Option.some.inj hz; subst this
        exact Or.inl
          ⟨caComplexSqrt (CReal.ofRat q, 0), hDenR, sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)⟩)
      (fun ⟨_, h⟩ => by cases h) hm1
  · subst h01; wp_unfold
    exact (hQ 0#64 st1 ar1 cs1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl hm1

set_option maxHeartbeats 600000 in
theorem ca_sqrt_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    (hDenest : Γ.Has "ca_sqrt_denest_nf" caSqrtDenestNfFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCaDiv : Γ.Has "ca_div" caDivFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hFindUnary : Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec) :
    ∀ xs m Q X, caSqrtFullSpec xs m Q X → Func.wp Γ ca_sqrt.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hscX, hNeResX, hDefOrSp, hmRaw, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hmRaw : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  by_cases hSp : ∃ tag, x = .special tag
  · obtain ⟨tag, rfl⟩ := hSp
    exact ca_sqrt_wp_special Γ hInit hst har hcsWf hwfX hmRaw hQ
  by_cases hRt : ∃ q, x = .rat q
  · obtain ⟨q, rfl⟩ := hRt
    exact ca_sqrt_wp_rat Γ hSqrtRat hst har hmRaw hQ
  have hNotSp : ∀ tag, x ≠ .special tag := fun tag h => hSp ⟨tag, h⟩
  have hNotRat : ∀ q, x ≠ .rat q := fun q h => hRt ⟨q, h⟩
  have hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆
      CaReadPre L st cs xPtr x (CaReadsKeep st xPtr x R)) m := by
    obtain ⟨mL, mO, hu, hd, hL, ⟨hRd, hR⟩⟩ := sep_iff.mp hmRaw
    exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨Or.inl hRd, ⟨hRd, hR⟩⟩⟩
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st' cs' xPtr x (CaReadsKeep st xPtr x R)) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
    obtain ⟨mL, mR0, hu, hd, hL, ⟨_, _, hR0⟩⟩ := sep_iff.mp (by framecalc using hmF :
      ((CaCtxFullAt L ctx st' arF cs' ⋆ CaFullSlot resPtr) ⋆
        CaReadPre L st' cs' xPtr x (CaReadsKeep st xPtr x R)) m')
    exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl
      (by have ht := sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)
  dsimp only [Func.wp, ca_sqrt, ca_sqrt_body]; wp_unfold
  have hRdX0 : CaReads st m xPtr x := by
    obtain ⟨_, _, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm :
      ((CaCtxFullAt L ctx st ar cs ⋆ CaReadPre L st cs xPtr x (CaReadsKeep st xPtr x R)) ⋆ _) m)
    exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
  obtain ⟨spX, hldSp, hSpIff⟩ := caSqrt_ld_special hwfX hRdX0
  refine ⟨spX, hldSp, ?_⟩
  fbranch hSpNz hSp0; · exact absurd (hSpIff.mpr hNotSp) hSpNz
  obtain ⟨zx, hDenX⟩ : ∃ zx, caDen cs.toRef x = some zx :=
    hDefOrSp.elim id (fun ⟨tag, hEq⟩ => absurd hEq (hNotSp tag))
  obtain ⟨fiW, hldFi, hFi0Rat, _⟩ := caSqrt_ld_fieldIdx hcsWf hwfX hNotSp hRdX0
  refine ⟨fiW, hldFi, ?_⟩
  fbranch hFi0 hFiNz; · obtain ⟨q, hq⟩ := hFi0Rat hFi0; exact absurd hq (hNotRat q)
  -- Branch 3: `if (ca_sqrt_denest_nf(ctx, res, x) != 0ULL) return 1ULL;`
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      ((∃ w : CComplex, caDen cs'.toRef xr = some w ∧ CComplex.cMul w w = zx) ∨
        ∃ tag, xr = .special tag) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
        CaReadPre L st' cs' xPtr x (CaReadsKeep st xPtr x R)) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwfR hscR hSqR hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      obtain ⟨mL, mR0, hu, hd, hL, ⟨_, _, hR0⟩⟩ := sep_iff.mp (by framecalc using hmF :
        ((CaCtxFullAt L ctx st' arF cs' ⋆ CaFullAt st' resPtr xr) ⋆
          CaReadPre L st' cs' xPtr x (CaReadsKeep st xPtr x R)) m')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfR (fun _ => hscR)
        (fun q hx => absurd hx (hNotRat q))
        (fun z hz _ _ => by rw [Option.some.inj (hz.symm.trans hDenX)]; exact hSqR)
        (fun ⟨tag, hx⟩ => absurd hx (hNotSp tag))
        (by have ht := sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)
  let R' := CaReadsKeep st xPtr x R
  have hm' : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ CaReadPre L st cs xPtr x R') m := hm
  have hDenPre : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆
      CaReadPre L st cs xPtr x (CaReadPre L st cs xPtr x R')) m := by
    obtain ⟨mL, mO, hu, hd, hL, ⟨hRd, hR⟩⟩ := sep_iff.mp (by framecalc using hm' :
      ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr) ⋆ CaReadPre L st cs xPtr x R') m)
    exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨hRd, ⟨hRd, hR⟩⟩⟩
  refine wp_call_spec hDenest ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, x, _, hst, har, hwfX, hscX, hNeResX, hNotSp, hDenPre,
    fun rcD stD arD csD xrD mD hrcD hStepD => ?_⟩
  dsimp only; refine ⟨fun h1D hwfD hscD hDenD hmD => ?_, fun h0D hmD => ?_⟩
  · subst h1D; fbranch _hokD hbadD; rotate_left; · exact absurd hbadD (by decide)
    wp_unfold
    obtain ⟨mL, mR0, hu, hd, hL, ⟨_, _, hR0⟩⟩ := sep_iff.mp (by framecalc using hmD :
      ((CaCtxFullAt L ctx stD arD csD ⋆ CaFullAt stD resPtr xrD) ⋆ CaReadPre L st cs xPtr x R') mD)
    refine (hQ 1#64 stD arD csD xrD mD (Or.inr rfl) hStepD).1 rfl hwfD (fun _ => hscD)
      (fun q hx => absurd hx (hNotRat q))
      (fun z hz hcq _ =>
        Or.inl ⟨caComplexSqrt z, hDenD z hz hcq, sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)⟩)
      (fun ⟨tag, hx⟩ => absurd hx (hNotSp tag))
      (by have ht := sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)
  · subst h0D; fbranch hbadD _hokD; · exact absurd rfl hbadD
    wp_unfold
    have hmDL := sep_mono (P' := CaReadPre L stD csD xPtr x R')
      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepD.2.1 hStepD.2.2.2.2.1 hr, hR⟩)
      (by framecalc using hmD : (CaReadPre L st cs xPtr x R' ⋆ _) mD)
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmDL),
      L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hmDL),
      L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmDL),
      L.poolPtr, caCtxFullAt_load_pool (by framecalc using hmDL), ?_⟩
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepD.2.2.1 rfl 144#64 rfl (by decide)
      (by framecalc using hmDL) (fun prodPtr ar1 m1 har1 hE1 hm1 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
      (by framecalc using hm1) (fun ratPtr ar2 m2 har2 hE2 hm2 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
      (by framecalc using hm2) (fun wPtr ar3 m3 har3 hE3 hm3 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
      (by framecalc using hm3) (fun gPtr ar4 m4 har4 hE4 hm4 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
      (by framecalc using hm4) (fun candPtr ar5 m5 har5 hE5 hm5 => ?_)
    have hE05 :=
      ArenaState.Extends.trans hE1
        (ArenaState.Extends.trans hE2
          (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4 hE5)))
    have hStep05 := CaStep.trans hStepD (CaStep.of_arena hStepD.1 har5 hE05)
    have hFailA : Q (0#64, ()) m5 := hFail stD ar5 csD _ m5 hStep05 (by framecalc using hm5)
    fbranch hp0 hpNz; · exact hFailA
    fbranch hr0 hrNz; · exact hFailA
    fbranch hw0 hwNz; · exact hFailA
    fbranch hg0 hgNz; · exact hFailA
    fbranch hc0 hcNz; · exact hFailA
    simp only [show prodPtr ≠ 0#64 from hpNz, show ratPtr ≠ 0#64 from hrNz,
      show wPtr ≠ 0#64 from hwNz, show gPtr ≠ 0#64 from hgNz, show candPtr ≠ 0#64 from hcNz,
        ↓reduceIte] at hm5
    have hm5Sl := caSqrt_alloc5_slots (m := m5) (by framecalc using hm5)
    -- Reuse loop `while (k < ctx->ext_len)` with termination measure `L.extCap - k`!
    let InvK : Nat × PoolState × ArenaState × CaCtxState → Prop := fun ⟨k, stK, arK, csK⟩ =>
      k ≤ L.extCap ∧ CaStep st stK ar arK cs csK
    let MemK : Nat × PoolState × ArenaState × CaCtxState → Mem 64 → Prop :=
      fun ⟨_, stK, arK, csK⟩ =>
      CaCtxFullAt L ctx stK arK csK ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
      CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
      CaReadPre L stK csK xPtr x R'
    refine wp_while_record (α := Nat × PoolState × ArenaState × CaCtxState)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => L.extCap - s.1) InvK MemK emp
      (fun Jk hJk => by
        wp_unfold
        exact hJk (0, stD, ar5, csD) m5 ⟨Nat.zero_le _, hStep05⟩
          (by dsimp only [MemK]; framecalc using hm5Sl))
      (fun Jk ⟨k, stK, arK, csK⟩ mlK ⟨hkLeCap, hStepK⟩ hmlK ihK => ?_)
    simp only [Blocks.get]; wp_unfold; dsimp only [MemK] at hmlK
    have hcsKWf : csK.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)).1
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by
      have : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlenNat : (BitVec.ofNat 64 csK.exts.length).toNat = csK.exts.length := by
      have : csK.exts.length ≤ L.extCap := hcsKWf.2.1
      have : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨BitVec.ofNat 64 csK.exts.length, caCtxFullAt_load_extLen (by framecalc using hmlK), ?_⟩
    fbranch hkLt hkGe
    · -- Inside loop (`k < csK.exts.length`)
      have hkLtLen : k < csK.exts.length := by rw [hkNat, hlenNat] at hkLt; exact hkLt
      have hk1LeCap : k + 1 ≤ L.extCap := by have := hcsKWf.2.1; omega
      obtain ⟨_, hUnpK⟩ :=
        caCtxFullAt_unpack (by framecalc using hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)
      obtain ⟨_, hEK⟩ := caExtArrayAt_split_sm hkLtLen
        (by framecalc using hUnpK : (CaExtArrayAt stK L.extsPtr csK.exts ⋆ _) mlK)
      let ek := csK.exts[k]'hkLtLen
      have hGetEK : csK.exts[k]? = some ek := List.getElem?_eq_getElem hkLtLen
      refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hmlK), ?_⟩
      rw [bv64_mul_224_sm]
      -- Join `Jnext` (`k = k + 1; continue`)
      refine wp_join0 (fun mN => ∃ stN arN csN, CaStep st stN ar arN cs csN ∧
          (CaCtxFullAt L ctx stN arN csN ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
           CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
           CaReadPre L stN csN xPtr x R') mN)
        (fun _ mN ⟨stN, arN, csN, hStN, hmN⟩ => by
          simp only [Blocks.get]; wp_unfold
          rw [bv64_ofNat_add_one (by have := hcsKWf.1.2.2.2.2.1; omega)]
          exact ihK (k + 1, stN, arN, csN) mN (by dsimp only; omega) ⟨hk1LeCap, hStN⟩
            (by dsimp only [MemK]; framecalc using hmN))
        (fun Jnext hJnext => ?_)
      wp_unfold
      unfold CaExtFullAt at hEK
      obtain ⟨mE, mOE, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hEK
      have hSubE : memSub mE mlK := by rw [← huE]; exact memSub_union_left hdE
      refine
        ⟨caExtTag ek.kind, loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells)),
          ?_⟩
      fbranch hKind5 hKindNe5
      rotate_left; · exact hJnext mlK ⟨stK, arK, csK, hStepK, by framecalc using hmlK⟩
      have hKindSq : ∃ arg, ek.kind = .sqrtOf arg := by
        cases hK : ek.kind <;> simp [caExtTag, hK] at hKind5
        exact ⟨_, rfl⟩
      obtain ⟨arg, hKindEq⟩ := hKindSq
      have heWf := hcsKWf.2.2.2.2.2.1 k hkLtLen
      have heWfSq := heWf.2.2; rw [hKindEq] at heWfSq
      obtain ⟨aidx, rkE, hAI, hGetArg, hwfRk, hscRk, hDenRk, _⟩ := heWfSq
      have haidxLt : aidx < csK.args.length := (List.getElem?_eq_some_iff.mp hGetArg).1
      rw [hAI] at hECells; dsimp only at hECells
      have hldAI : loadVal mlK i64 (L.extsPtr + BitVec.ofNat 64 (224 * k) + 16#64) =
          some (BitVec.ofNat 64 aidx) :=
            loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
      refine ⟨BitVec.ofNat 64 aidx, hldAI, ?_⟩
      fbranch hHasArg hNoArg
      rotate_left; · exact hJnext mlK ⟨stK, arK, csK, hStepK, by framecalc using hmlK⟩
      refine ⟨L.argsPtr, caCtxFullAt_load_args (by framecalc using hmlK),
        BitVec.ofNat 64 aidx, hldAI, ?_⟩
      rw [show BitVec.ofNat 64 aidx * 144 = BitVec.ofNat 64 (144 * aidx) from bv64_mul_144_eq aidx]
      -- Join `Jratio` -> `caSqrt_ratio_try`; body -> `caSqrt_prod_try`!
      refine wp_join0 (fun mR => ∃ stR arR csR, CaStep st stR ar arR cs csR ∧ csK.Extends csR ∧
          (CaCtxFullAt L ctx stR arR csR ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
           CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
           CaReadPre L stR csR xPtr x R') mR)
        (fun _ mR ⟨stR, arR, csR, hStR, hcsKR, hmR⟩ => by
          simp only [Blocks.get]
          have hcsRWf : csR.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hmR : (CaCtxFullAt L ctx stR arR csR ⋆ _) mR)).1
          obtain ⟨e0, eR, h0E, hRE, hkeR, _, _, _⟩ := hcsKR.2.2.2.1 k hkLtLen
          have he0Eq : e0 = ek := Option.some.inj (h0E.symm.trans hGetEK)
          have hKindR : eR.kind = .sqrtOf arg := by rw [hkeR, he0Eq, hKindEq]
          exact caSqrt_ratio_try Γ hCaDiv hSqrtRat hSetGen hCaMul hCert hCopy
            hStR hcsWf hcsRWf hwfX hscX hDenX hRE hKindR
            (Nat.lt_of_lt_of_le haidxLt hcsKR.2.2.1)
              (by rw [hcsKR.2.2.2.2.2.1 aidx haidxLt, hGetArg])
            (caElemWf_mono_ctx hcsKR hwfRk)
              (by rw [caFieldScale_elem_mono hcsKWf hcsKR hwfRk]; exact hscRk)
            (caDen_mono_ctx hcsKWf hcsKR hDenRk) hmR hFail hSucc
            (fun stN arN csN mN hStN hmN => hJnext mN ⟨stN, arN, csN, hStN, hmN⟩))
        (fun Jratio hJratio =>
          caSqrt_prod_try Γ hCaMul hSqrtRat hCaDiv hSetGen hCert hCopy
            hStepK hcsWf hcsKWf hwfX hscX hDenX hGetEK hKindEq haidxLt hGetArg hwfRk hscRk hDenRk
            (by framecalc using hmlK) hFail hSucc
            (fun stR arR csR mR hStR hcsKR hmR => hJratio mR ⟨stR, arR, csR, hStR, hcsKR, hmR⟩))
    -- Exit loop (`k >= csK.exts.length`): alloc `rad`, `scale`, `eslot` + `scale` +
    -- `caSqrt_jrad_body`!
    ·
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepK.2.2.1 rfl 144#64 rfl (by decide)
        (by framecalc using hmlK) (fun radPtr ar1 m1 har1 hE1 hm1 => ?_)
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
        (by framecalc using hm1) (fun scalePtr ar2 m2 har2 hE2 hm2 => ?_)
      refine wp_ca_arena_alloc_opt (al := 8) hAlloc har2 rfl 8#64 rfl (by decide)
        (by framecalc using hm2) (fun eslot ar3 m3 har3 hE3 hm3 => ?_)
      have hStep03 := CaStep.trans hStepK
        (CaStep.of_arena hStepK.1 har3
          (ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 hE3)))
      have hFailA : Q (0#64, ()) m3 := hFail stK ar3 csK _ m3 hStep03 (by framecalc using hm3)
      fbranch hrad0 hradNz; · exact hFailA
      fbranch hsc0 hscNz; · exact hFailA
      fbranch hes0 hesNz; · exact hFailA
      simp only [show radPtr ≠ 0#64 from hradNz, show scalePtr ≠ 0#64 from hscNz,
        show eslot ≠ 0#64 from hesNz, ↓reduceIte] at hm3
      obtain ⟨wEs, hm3Sl⟩ := caSqrt_alloc3_slots (m := m3) (by framecalc using hm3)
      have hCandNeSc : candPtr ≠ scalePtr :=
        caFullSlot_ne_caFullSlot_sm
          (by framecalc using hm3Sl : (CaFullSlot candPtr ⋆ CaFullSlot scalePtr ⋆ _) m3)
      have hRadNeSc : radPtr ≠ scalePtr :=
        caFullSlot_ne_caFullSlot_sm
          (by framecalc using hm3Sl : (CaFullSlot radPtr ⋆ CaFullSlot scalePtr ⋆ _) m3)
      -- Load `xf = &ctx->fields[x->field_idx]`, call `ca_one(ctx, scale)`
      have hRdXK : CaReads stK m3 xPtr x := by
        obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm3Sl :
          ((CaCtxFullAt L ctx stK ar3 csK ⋆ CaReadPre L stK csK xPtr x R') ⋆ _) m3)
        exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
      wp_unfold
      refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm3Sl),
        BitVec.ofNat 64 (caElemFieldIdx x), ?_, ?_⟩
      · cases x with
        | rat _ => exact absurd rfl (hNotRat _)
        | nf fi _ => exact hRdXK.1
        | mpolyQ fi _ _ => exact hRdXK.1
        | special tag => exact absurd rfl (hNotSp tag)
      rw [bv64_mul_96_sm]
      refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stK, ar3, csK, _, hStep03.1, har3, by framecalc using hm3Sl,
        fun ar4 m4 har4 hE4 hm4 => ?_⟩
      dsimp only
      have hStep04 := CaStep.trans hStep03 (CaStep.of_arena hStep03.1 har4 hE4)
      -- Join `Jrad` -> `caSqrt_jrad_body`!
      refine wp_join0 (fun mJ => ∃ stJ arJ csJ radE scaleE dVal P',
          CaStep st stJ ar arJ cs csJ ∧ CaElemWf csJ radE ∧ CaElemWf csJ scaleE ∧
          caFieldScale csJ (caElemFieldIdx radE) = 1 ∧ caFieldScale csJ (caElemFieldIdx scaleE) =
            1 ∧
          dVal ≠ (0, 0) ∧
          caDen csJ.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) ∧
          caDen csJ.toRef scaleE = some dVal ∧
          (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) ∧
          (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
           cell64 eslot wEs ⋆ CaFullAt stJ radPtr radE ⋆
           CaReadPre L stJ csJ scalePtr scaleE (CaReadPre L stJ csJ xPtr x R' ⋆ P')) mJ)
        (fun _ mJ ⟨stJ, arJ, csJ, radE, scaleE, dVal, P', hStJ, hwfR, hwfS, hscR, hscS,
          hdNe0, hDenR, hDenS, hScOne, hmJ⟩ => by
          simp only [Blocks.get]
          have hcsJWf : csJ.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hmJ : (CaCtxFullAt L ctx stJ arJ csJ ⋆ _) mJ)).1
          exact caSqrt_jrad_body Γ hFindUnary hSetGen hCaDiv hCert hCopy
            hStJ hcsJWf hCandNeSc hwfX hwfR hwfS hscR hscS hdNe0 hDenR hDenS hScOne hmJ hFail hSucc)
        (fun Jrad hJrad => ?_)
      let PDrop := CaFullSlot prodPtr ⋆ CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr
      have hDoCopy := fun J hJ =>
        caSqrt_do_copy_wp (X := X) (candPtr := candPtr) (eslot := eslot) (wEs := wEs)
          (radPtr := radPtr) (scalePtr := scalePtr) (PDrop := PDrop) (J := J) (m4 := m4)
          Γ hCopy hcsWf hcsKWf hStep04 hwfX hscX hDenX
          (by dsimp only [PDrop]; framecalc using hm4) hFail hJ
      -- Split `x` into `.nf` vs `.mpolyQ`
      cases x with
      | rat q => exact absurd rfl (hNotRat q)
      | special tag => exact absurd rfl (hNotSp tag)
      | nf fi poly =>
        have ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, _⟩ := hwfX
        have hGetFK : csK.fields[fi]? = some (.nf extIdx nfMod) := by
          rw [hStep04.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
        have hfiLtK : fi < csK.fields.length := (List.getElem?_eq_some_iff.mp hGetFK).1
        obtain ⟨_, hUnp4⟩ :=
          caCtxFullAt_unpack (by framecalc using hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆ _) m4)
        obtain ⟨_, hF4⟩ := caFieldArrayAt_split_sm hfiLtK
          (by framecalc using hUnp4 : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) m4)
        have hFEq : csK.fields[fi]'hfiLtK = .nf extIdx nfMod :=
          Option.some.inj ((List.getElem?_eq_getElem hfiLtK).symm.trans hGetFK)
        rw [hFEq] at hF4; unfold CaFieldFullAt at hF4
        obtain ⟨mF, mOF, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hF4
        have hldKind : loadVal m4 i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) = some 1#64 :=
          loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
            (loadVal_cell64 (by framecalc using hFCells))
        refine wp_join0 (fun mE => mE = m4) (fun _ mE hmE => by
          subst mE; simp only [Blocks.get]
          refine wp_join0 (fun mB => ∃ stJ arJ csJ radE scaleE dVal P',
              CaStep st stJ ar arJ cs csJ ∧ CaElemWf csJ radE ∧ CaElemWf csJ scaleE ∧
              caFieldScale csJ (caElemFieldIdx radE) = 1 ∧
                caFieldScale csJ (caElemFieldIdx scaleE) = 1 ∧
              dVal ≠ (0, 0) ∧
              caDen csJ.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) ∧
              caDen csJ.toRef scaleE = some dVal ∧
              (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) ∧
              (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
               cell64 eslot wEs ⋆ CaFullAt stJ radPtr radE ⋆
               CaReadPre L stJ csJ scalePtr scaleE
                 (CaReadPre L stJ csJ xPtr (.nf fi poly) R' ⋆ P')) mB)
            (fun _ mB hB => by simp only [Blocks.get]; wp_unfold; exact hJrad mB hB)
            (fun Jrad2 hJrad2 => by
              refine wp_join0 (fun mB => mB = m4) (fun _ mB hmB => by
                subst mB; simp only [Blocks.get]; exact hDoCopy Jrad2 hJrad2)
                (fun Jcp hJcp => by
                  wp_unfold; refine
                               ⟨1#64, hldKind, fun h => absurd h (by decide), fun _ =>
                                 hJcp m4 rfl⟩)))
          (fun Jelse hJelse => ?_)
        wp_unfold
        refine ⟨1#64, hldKind, fun _ => ?_, fun h => absurd rfl h⟩
        -- Load `x->nf.den` (`xPtr + 40`)
        have hRdX4 : CaReads stK m4 xPtr (.nf fi poly) := by
          obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm4 :
            ((CaCtxFullAt L ctx stK ar4 csK ⋆ CaReadPre L stK csK xPtr (.nf fi poly) R') ⋆ _) m4)
          exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
        obtain
          ⟨mX, hSubX, _, xden, hxDenPos, _, _, _, _, _, xdenH, _, _, _, _, _, _, hxDenD, hxCells⟩ :=
          hRdX4.2.2.2
        have hldXDen : loadVal m4 i64 (xPtr + 40#64) = some xdenH := by
          have hv := loadVal_of_memSub hSubX (loadVal_cell64 (by framecalc using hxCells :
            (cell64 (xPtr + 32#64 + 8#64) xdenH ⋆ _) mX))
          rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide] at hv
        obtain ⟨Fp4, hSpP4, _, _⟩ :=
          caCtxFullAt_split_pool (by framecalc using hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆ _) m4)
        have hOneD4 : BigInt.Denotes stK 3#64 1 :=
          Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
        refine ⟨xdenH, hldXDen, ?_⟩
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨stK, (xden : Int), 1, _, hStep04.1, hxDenD, hOneD4, by framecalc using hSpP4, ?_⟩
        dsimp only; wp_unfold
        fbranch hDenNe1 hDenEq1
        rotate_left; · exact hJelse m4 rfl
        exact caSqrt_scale_nf_wp (PDrop := PDrop) Γ hSetZ hCaMul hcsWf hcsKWf hStep04
          hwfX hscX hDenX hxDenPos hxDenD hldXDen (by dsimp only [PDrop]; framecalc using hm4)
          hFail hJrad
      | mpolyQ fi Nx Dx =>
        obtain ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hwfX
        have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
        have hGetFK : csK.fields[fi]? = some (.mpoly es ideal isVieta sc vp) := by
          rw [hStep04.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
        have hfiLtK : fi < csK.fields.length := (List.getElem?_eq_some_iff.mp hGetFK).1
        obtain ⟨_, hUnp4⟩ :=
          caCtxFullAt_unpack (by framecalc using hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆ _) m4)
        obtain ⟨_, hF4⟩ := caFieldArrayAt_split_sm hfiLtK
          (by framecalc using hUnp4 : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) m4)
        have hFEq : csK.fields[fi]'hfiLtK = .mpoly es ideal isVieta sc vp :=
          Option.some.inj ((List.getElem?_eq_getElem hfiLtK).symm.trans hGetFK)
        rw [hFEq] at hF4; unfold CaFieldFullAt at hF4
        obtain ⟨mF, mOF, huF, hdF, ⟨_, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF4
        have hldKind : loadVal m4 i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) = some 2#64 :=
          loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
            (loadVal_cell64 (by framecalc using hFCells))
        refine wp_join0 (fun mE => mE = m4) (fun _ mE hmE => by
          subst mE; simp only [Blocks.get]
          refine wp_join0 (fun mB => ∃ stJ arJ csJ radE scaleE dVal P',
              CaStep st stJ ar arJ cs csJ ∧ CaElemWf csJ radE ∧ CaElemWf csJ scaleE ∧
              caFieldScale csJ (caElemFieldIdx radE) = 1 ∧
                caFieldScale csJ (caElemFieldIdx scaleE) = 1 ∧
              dVal ≠ (0, 0) ∧
              caDen csJ.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) ∧
              caDen csJ.toRef scaleE = some dVal ∧
              (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) ∧
              (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
               cell64 eslot wEs ⋆ CaFullAt stJ radPtr radE ⋆
               CaReadPre L stJ csJ scalePtr scaleE
                 (CaReadPre L stJ csJ xPtr (.mpolyQ fi Nx Dx) R' ⋆ P')) mB)
            (fun _ mB hB => by simp only [Blocks.get]; wp_unfold; exact hJrad mB hB)
            (fun Jrad2 hJrad2 => by
              refine wp_join0 (fun mC => mC = m4) (fun _ mC hmC => by
                subst mC; simp only [Blocks.get]; exact hDoCopy Jrad2 hJrad2)
                (fun Jcp hJcp => by
                  wp_unfold; refine ⟨2#64, hldKind, fun _ => ?_, fun h => absurd rfl h⟩
                  obtain ⟨Fp4, hIsOnePre⟩ := caSqrt_mpoly_isOne_pre (m4 := m4) hStep04.2.1
                    (F := CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆
                      CaFullSlot radPtr ⋆ CaFullAt stK scalePtr (.rat 1) ⋆ PDrop)
                    (by dsimp only [PDrop]; framecalc using hm4)
                  refine wp_call_spec hMpIsOne ?_; dsimp only [vals, Arg.val]
                  refine ⟨stK, Dx, _, hStep04.1, hIsOnePre, ?_⟩
                  dsimp only; wp_unfold
                  fbranch hNotOne hIsOne
                  rotate_left; · exact hJcp m4 rfl
                  -- `caSqrt_scale_mpoly`!
                  have hm4ScSl :=
                    sep_mono (P' := CaFullSlot scalePtr) (fun _ h => caFullAt_to_caFullSlot h)
                    (by framecalc using hm4 : (CaFullAt stK scalePtr (.rat 1) ⋆ _) m4)
                  exact caSqrt_scale_mpoly Γ hInit hMpOne hCaMul hStep04 hcsKWf hRadNeSc hGetFK
                    (by change caFieldScale csK (caElemFieldIdx (.mpolyQ fi Nx Dx)) = 1
                        rw [caFieldScale_elem_mono (x := .mpolyQ fi Nx Dx) hcsWf hStep04.2.2.2.2.1
                          ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩]
                        exact hscX)
                    (caElemWf_mono_ctx hStep04.2.2.2.2.1
                      ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩)
                    (caDen_mono_ctx hcsWf hStep04.2.2.2.2.1 hDenX) (by framecalc using hm4ScSl)
                    hFail
                      (fun stJ arJ csJ radE scaleE dVal P' mJ hStJ hwfR hwfS hscR hscS hdNe0 hDenR
                        hDenS hScOne hmJ =>
                      hJrad2 mJ
                        ⟨stJ, arJ, csJ, radE, scaleE, dVal, P', hStJ, hwfR, hwfS, hscR, hscS,
                        hdNe0, hDenR, hDenS, hScOne, hmJ⟩))))
          (fun Jelse hJelse => by
            wp_unfold; refine
                         ⟨2#64, hldKind, fun h => absurd h (by decide), fun _ => hJelse m4 rfl⟩)

#assert_std3 ca_sqrt_wp

/-! ## 3. `ca_abs_wp` (Fn 43) -/

theorem ca_abs_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hAbs2 : Γ.Has "ca_abs2" caAbs2FullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec) :
    ∀ xs m Q X, caAbsFullSpec xs m Q X → Func.wp Γ ca_abs.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hscX, hConjX, hDefOrSp, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  dsimp only [Func.wp, ca_abs, ca_abs_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun a2 ar1 m1 har1 hExt1 hm1 => ?_)
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  fbranch ha20 ha2Nz
  · have hm1Sl : (CaCtxFullAt L ctx st ar1 cs ⋆ (if a2 = 0#64 then emp else region a2 144) ⋆
        CaFullSlot resPtr ⋆ R) m1 := by
      have h1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => by
        unfold CaUnaryPre at h; split at h
        · obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp h
          exact sep_iff.mpr ⟨mA, mB, rfl, hd, caFullAt_to_caFullSlot hA, hB⟩
        · obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp h
          exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩)
        (by framecalc using hm1 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m1)
      framecalc using h1
    exact hFail st ar1 cs _ m1 hStep01 (by framecalc using hm1Sl)
  simp only [show a2 ≠ 0#64 from ha2Nz, ↓reduceIte] at hm1
  have hm1Sl := sep_mono (P' := CaFullSlot a2) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm1 : (region a2 144 ⋆ _) m1)
  have ha2NeRes : a2 ≠ resPtr := by
    by_cases hEq : resPtr = xPtr
    · subst hEq
      have hAt : (CaFullSlot a2 ⋆ CaFullAt st resPtr x ⋆ (CaCtxFullAt L ctx st ar1 cs ⋆ R)) m1 := by
        have s1 := sep_mono (P' := CaFullAt st resPtr x ⋆ R) (fun _ h => by
          unfold CaUnaryPre at h; simp only [↓reduceIte] at h
          obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp h
          exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩)
          (by framecalc using hm1Sl : (CaUnaryPre L st cs resPtr resPtr x R ⋆ _) m1)
        framecalc using s1
      exact caFullSlot_ne_caFullAt_sm hAt
    · have hSl : (CaFullSlot a2 ⋆ CaFullSlot resPtr ⋆ (CaCtxFullAt L ctx st ar1 cs ⋆ R)) m1 := by
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => by
          unfold CaUnaryPre at h; simp only [hEq, ↓reduceIte] at h
          obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp h
          exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩)
          (by framecalc using hm1Sl : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m1)
        framecalc using s1
      exact caFullSlot_ne_caFullSlot_sm hSl
  have hAbs2Pre : (CaCtxFullAt L ctx st ar1 cs ⋆
      CaUnaryPre L st cs a2 xPtr x (CaFullSlot resPtr ⋆ R)) m1 := by
    by_cases hEq : resPtr = xPtr
    · subst hEq
      have hAt : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot a2 ⋆ (CaFullAt st resPtr x ⋆ R)) m1 := by
        have s1 := sep_mono (P' := CaFullAt st resPtr x ⋆ R) (fun _ h => by
          unfold CaUnaryPre at h; simp only [↓reduceIte] at h
          obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp h
          exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩)
          (by framecalc using hm1Sl : (CaUnaryPre L st cs resPtr resPtr x R ⋆ _) m1)
        framecalc using s1
      have hU := caFullSlot_readable_to_unaryPre_ctx (xPtr := resPtr) (x := x)
        (R := CaFullAt st resPtr x ⋆ R) hAt
        (fun mR hR => Or.inl (caFullAt_to_caReads (R := R) hR))
      have hDrop := sep_mono (P' := CaUnaryPre L st cs a2 resPtr x (CaFullSlot resPtr ⋆ R))
        (fun mU hU => by
          unfold CaUnaryPre at hU ⊢; simp only [ha2NeRes, ↓reduceIte] at hU ⊢
          obtain ⟨mA, mB, rfl, hd, hA, hRd, hB⟩ := sep_iff.mp hU
          obtain ⟨mX, mR, rfl, hd2, hX, hR⟩ := sep_iff.mp hB
          exact sep_iff.mpr ⟨mA, mX.union mR, rfl, hd, hA, hRd,
            sep_iff.mpr ⟨mX, mR, rfl, hd2, caFullAt_to_caFullSlot hX, hR⟩⟩)
        (by framecalc using hU : (CaUnaryPre L st cs a2 resPtr x (CaFullAt st resPtr x ⋆ R) ⋆ _) m1)
      framecalc using hDrop
    · have hRdLifted : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot a2 ⋆
          CaReadPre L st cs xPtr x (CaFullSlot resPtr ⋆ R)) m1 := by
        have s1 := sep_mono (P := CaUnaryPre L st cs resPtr xPtr x R)
          (P' := CaReadPre L st cs xPtr x (CaFullSlot resPtr ⋆ R))
          (fun _ hU => by
            unfold CaUnaryPre at hU; simp only [hEq, ↓reduceIte] at hU
            obtain ⟨mRes, mR, rfl, hd2, hRes, hRd, hR⟩ := sep_iff.mp hU
            exact ⟨CaReadable.mono_mem memSub_union_right (hRd hEq),
              sep_iff.mpr ⟨mRes, mR, rfl, hd2, hRes, hR⟩⟩)
          (by framecalc using hm1Sl : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m1)
        framecalc using s1
      have hU := caFullSlot_readable_to_unaryPre_ctx (xPtr := xPtr) (x := x)
        (R := CaReadPre L st cs xPtr x (CaFullSlot resPtr ⋆ R)) hRdLifted (fun _ h => h.1)
      have hDrop :=
        sep_mono
          (P := CaUnaryPre L st cs a2 xPtr x (CaReadPre L st cs xPtr x (CaFullSlot resPtr ⋆ R)))
        (P' := CaUnaryPre L st cs a2 xPtr x (CaFullSlot resPtr ⋆ R))
        (fun _ hU => by
          unfold CaUnaryPre at hU ⊢
          by_cases ha2x : a2 = xPtr <;> (
            simp only [ha2x, ↓reduceIte] at hU ⊢
            obtain ⟨mA, mB, rfl, hd, hA, hRd, hB⟩ := sep_iff.mp hU
            exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hRd, hB.2⟩))
        (by framecalc using hU : (CaUnaryPre L st cs a2 xPtr x _ ⋆ _) m1)
      framecalc using hDrop
  refine wp_call_spec hAbs2 ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar1, cs, x, _, hst, har1, hwfX, hAbs2Pre,
    fun rc1 st1 ar2 cs1 a2E m2 hrc1 hStep1 => ?_⟩
  dsimp only; refine ⟨fun h11 hwfA2 hscA2 hDenA2 hSpA2 hm2 => ?_, fun h01 hm2 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hStep02 := CaStep.trans hStep01 hStep1
    have hDefA2 : (∃ z, caDen cs1.toRef a2E = some z) ∨ ∃ tag, a2E = .special tag := by
      rcases hDefOrSp with ⟨zx, hzx⟩ | hSp
      · rcases hDenA2 zx hzx ⟨hConjX, hscX⟩ with h1 | h2
        · exact Or.inl ⟨_, h1⟩
        · exact Or.inr h2
      · exact Or.inr (hSpA2 hSp)
    have hSqrtPre : (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ CaFullSlot resPtr ⋆
        (fun mR => CaReads st1 mR a2 a2E ∧ (CaFullAt st1 a2 a2E ⋆ R) mR)) m2 := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm2 :
        ((CaCtxFullAt L ctx st1 ar2 cs1 ⋆ CaFullSlot resPtr) ⋆ (CaFullAt st1 a2 a2E ⋆ R)) m2)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨caFullAt_to_caReads (R := R) hO, hO⟩⟩
    refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar2, cs1, a2E, _, hStep02.1, hStep02.2.2.1, hwfA2, hscA2 hscX,
      ha2NeRes.symm, hDefA2, hSqrtPre, fun rc2 st2 ar3 cs2 xr m3 hrc2 hStep2 => ?_⟩
    dsimp only; refine ⟨fun h12 hwfR hscR _ hSqR hSpR hm3 => ?_, fun h02 hm3 => ?_⟩
    · subst h12; wp_unfold
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m3) (P := CaFullAt st1 a2 a2E) hStep2.2.2.1
          (by framecalc using hm3)
      refine (hQ 1#64 st2 arF cs2 xr m3 (Or.inr rfl)
        (CaStep.trans (CaStep.trans hStep02 hStep2) (CaStep.of_arena hStep2.1 harF hExtF))).1 rfl
        hwfR (fun _ => hscR (hscA2 hscX)) (fun z hz hcq _ _ => ?_) (by framecalc using hmF)
      rcases hDenA2 z hz ⟨hConjX, hscX⟩ with hA2Eq | hA2Sp
      · exact hSqR (z.1 * z.1 + z.2 * z.2, 0) hA2Eq (hStep02.2.2.2.2.2.1 hcq) (hscA2 hscX)
      · exact Or.inr (hSpR hA2Sp)
    · subst h02; wp_unfold
      exact hFail st2 ar3 cs2 _ m3 (CaStep.trans hStep02 hStep2) (by framecalc using hm3)
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFail st1 ar2 cs1 _ m2 (CaStep.trans hStep01 hStep1) (by framecalc using hm2)
    · exact absurd rfl hbad1

#assert_std3 ca_abs_wp

end

end LeanQbe.T.Examples.Flint.Proofs
