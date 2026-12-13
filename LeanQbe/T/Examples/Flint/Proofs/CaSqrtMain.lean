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



private theorem array64_append_sm {p : BitVec 64} {xs ys : List (BitVec 64)} {m : Mem 64} :
    array64 p (xs ++ ys) m ↔
      (array64 p xs ⋆ array64 (p + BitVec.ofNat 64 (8 * xs.length)) ys) m := by
  induction xs generalizing p m with
  | nil => simp [array64, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, array64, List.length_cons]
    have haddr : p + 8 + BitVec.ofNat 64 (8 * xt.length) =
        p + BitVec.ofNat 64 (8 * (xt.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
      omega
    constructor
    · intro h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2; rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩; framecalc using h0
    · intro h
      have h0 : (cell64 p x ⋆ (array64 (p + 8) xt ⋆
          array64 (p + BitVec.ofNat 64 (8 * (xt.length + 1))) ys)) m := by framecalc using h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2
      exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

private theorem array64_getElem_load_sm {p : BitVec 64} {ws : List (BitVec 64)}
    {i : Nat} (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p ws ⋆ R) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  have hsp : ws = ws.take i ++ (ws[i]'hi) :: ws.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i ws).symm
  have htk : (ws.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, array64_append_sm, htk] at h1; simp only [array64] at h1
  have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
  exact loadVal_cell64 (by framecalc using h0)

private theorem bv64_mul_8_sm (n : Nat) :
    BitVec.ofNat 64 n * 8 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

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
      CaReadPre L stK csK xPtr (.mpolyQ fi Nx Dx) (CaFullAt st xPtr (.mpolyQ fi Nx Dx) ⋆ R) ⋆ F)
      m4) :
    ∃ Fp : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr stK ⋆ (fun mR => FmpzMpolyReads stK mR (xPtr + 104#64) Dx ∧
        (Fp stK ⋆ CaReadPre L stK csK xPtr (.mpolyQ fi Nx Dx)
          (CaFullAt st xPtr (.mpolyQ fi Nx Dx) ⋆ R) ⋆ F) mR)) m4 := by
  obtain ⟨Fp, hSpP, _, _⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆ _) m4)
  obtain ⟨mBi, mO, huBi, hdBi, hBi, hO⟩ := sep_iff.mp (by framecalc using hSpP :
    (BiPool.At L.poolPtr stK ⋆ (Fp stK ⋆ CaReadPre L stK csK xPtr (.mpolyQ fi Nx Dx)
      (CaFullAt st xPtr (.mpolyQ fi Nx Dx) ⋆ R) ⋆ F)) m4)
  have hDxInO : FmpzMpolyReads stK mO (xPtr + 104#64) Dx := by
    obtain ⟨_, _, huX, hdX, ⟨_, hFull⟩, _⟩ := sep_iff.mp (by framecalc using hO :
      (CaReadPre L stK csK xPtr (.mpolyQ fi Nx Dx) (CaFullAt st xPtr (.mpolyQ fi Nx Dx) ⋆ R) ⋆ _)
        mO)
    have hRdX : CaReads stK mO xPtr (.mpolyQ fi Nx Dx) :=
      CaReads.mono_mem (by rw [← huX]; exact memSub_union_left hdX)
        (CaReads.mono hStExt (caFullAt_to_caReads hFull))
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using
      hRdX.2.2.2.2.2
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
      CaReadPre L stK csK xPtr x R ⋆ PDrop) m4)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st' cs' xPtr x R) m' → Q (0#64, ()) m')
    (hJ : ∀ mB, (∃ stJ arJ csJ radE scaleE dVal P',
      CaStep st stJ ar arJ cs csJ ∧ CaElemWf csJ radE ∧ CaElemWf csJ scaleE ∧
      caFieldScale csJ (caElemFieldIdx radE) = 1 ∧ caFieldScale csJ (caElemFieldIdx scaleE) = 1 ∧
      dVal ≠ (0, 0) ∧ caDen csJ.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) ∧
      caDen csJ.toRef scaleE = some dVal ∧ (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) ∧
      (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
       cell64 eslot wEs ⋆ CaFullAt stJ radPtr radE ⋆
       CaReadPre L stJ csJ scalePtr scaleE (CaReadPre L stJ csJ xPtr x R ⋆ P')) mB) → J () mB) :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
         (Arg.var ctx, Arg.var radPtr, Arg.var xPtr, ()) fun pCp =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pCp.1, Arg.imm 0, ()) } fun bCp =>
       .jnz (Arg.var bCp.1) (.ret (Arg.imm 0, ())) (.jump J ())) m4 := by
  have hCpPre : (CaCtxFullAt L ctx stK ar4 csK ⋆ CaUnaryPre L stK csK radPtr xPtr x
      (CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆
       CaFullAt stK scalePtr (.rat 1) ⋆ CaReadPre L stK csK xPtr x R ⋆ PDrop)) m4 :=
    caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm4)
      (fun mR hR => by
        obtain ⟨_, _, rfl, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp
          (by framecalc using hR : (CaReadPre L stK csK xPtr x R ⋆ _) mR)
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
        CaReadPre L stK csK scalePtr (.rat 1) (CaReadPre L stK csK xPtr x R ⋆
          (CaFullAt stK scalePtr (.rat 1) ⋆ PDrop))) mCp := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hmCp :
        ((CaCtxFullAt L ctx stK arCp csK ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
          cell64 eslot wEs ⋆ CaFullAt stK radPtr x) ⋆
         (CaReadPre L stK csK xPtr x R ⋆ (CaFullAt stK scalePtr (.rat 1) ⋆ PDrop))) mCp)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
        ⟨Or.inl (caFullAt_to_caReads (R := CaReadPre L stK csK xPtr x R ⋆ PDrop)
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
      CaReadPre L stK csK xPtr (.nf fi poly) R ⋆ PDrop) m4)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st' cs' xPtr (.nf fi poly) R) m' → Q (0#64, ()) m')
    (hJrad : ∀ mB, (∃ stJ arJ csJ radE scaleE dVal P',
      CaStep st stJ ar arJ cs csJ ∧ CaElemWf csJ radE ∧ CaElemWf csJ scaleE ∧
      caFieldScale csJ (caElemFieldIdx radE) = 1 ∧ caFieldScale csJ (caElemFieldIdx scaleE) = 1 ∧
      dVal ≠ (0, 0) ∧ caDen csJ.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) ∧
      caDen csJ.toRef scaleE = some dVal ∧ (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) ∧
      (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
       cell64 eslot wEs ⋆ CaFullAt stJ radPtr radE ⋆
       CaReadPre L stJ csJ scalePtr scaleE
         (CaReadPre L stJ csJ xPtr (.nf fi poly) R ⋆ P')) mB) → Jrad () mB) :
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
         CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆ CaReadPre L stK csK xPtr (.nf fi poly) R ⋆
         PDrop)) m5 :=
    caFullSlot_readable_to_binPre_ctx (by framecalc using hm5)
      (fun mR hR => by
        obtain ⟨_, _, rfl, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp
          (by framecalc using hR : (CaReadPre L stK csK xPtr (.nf fi poly) R ⋆ _) mR)
        exact CaReadable.mono_mem (memSub_union_left hdX) hRdX)
      (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
        cell64 eslot wEs ⋆ CaReadPre L stK csK xPtr (.nf fi poly) R ⋆ PDrop)
        (by framecalc using hR)))
  have hscXK : caFieldScale csK (caElemFieldIdx (.nf fi poly)) = 1 := by
    rw [caFieldScale_elem_mono hcsWf hStep04.2.2.2.2.1 hwfX]; exact hscX
  refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stK, ar5, csK, .nf fi poly, .rat ((xden : Int) : Rat), _, hStep05'.1, har5,
    caElemWf_mono_ctx hStep04.2.2.2.2.1 hwfX, trivial, hMul1Pre,
    fun rcM1 stM1 arM1 csM1 rad1 mM1 hrcM1 hStepM1 => ?_⟩
  have hStep0M1 := CaStep.trans hStep05' hStepM1
  dsimp only; refine ⟨fun h1M1 hwfR1 hscR1 hDenR1 _ _ hmM1 => ?_, fun h0M1 hmM1 => ?_⟩
  · subst h1M1; fbranch hbadM1 _hokM1; · exact absurd hbadM1 (by decide)
    have hcsM1Wf : csM1.Wf L := (caCtxFullAt_unpack
      (by framecalc using hmM1 : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ _) mM1)).1
    have hmM1L : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ CaFullAt stM1 radPtr rad1 ⋆
        CaFullAt stM1 scalePtr (.rat ((xden : Int) : Rat)) ⋆ CaFullSlot resPtr ⋆
        CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆ CaReadPre L stM1 csM1 xPtr (.nf fi poly) R ⋆
        PDrop) mM1 := by
      have s1 := sep_mono (P' := CaFullAt stM1 scalePtr (.rat ((xden : Int) : Rat)))
        (fun _ h => CaFullAt.mono hStepM1.2.1 h)
        (by framecalc using hmM1 : (CaFullAt stK scalePtr _ ⋆ _) mM1)
      have s2 := sep_mono (P := CaReadPre L stK csK xPtr (.nf fi poly) R)
        (P' := CaReadPre L stM1 csM1 xPtr (.nf fi poly) R)
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepM1.2.1 hStepM1.2.2.2.2.1 hr, hR⟩)
        (by framecalc using s1 : (CaReadPre L stK csK xPtr (.nf fi poly) R ⋆ _) mM1)
      framecalc using s2
    have hMul2Pre : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆
        CaBinPre L stM1 csM1 radPtr radPtr scalePtr rad1 (.rat ((xden : Int) : Rat))
          (CaFullAt stM1 scalePtr (.rat ((xden : Int) : Rat)) ⋆ CaFullSlot resPtr ⋆
           CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆
           CaReadPre L stM1 csM1 xPtr (.nf fi poly) R ⋆ PDrop)) mM1 := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (by framecalc using hmM1L :
        (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ (CaFullAt stM1 radPtr rad1 ⋆ _)) mM1)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        caFullAt_caReads_to_binPre_self (L := L) (st := stM1) (cs := csM1) (by framecalc using hO)
          (fun _ hR => caFullAt_to_caReads (R := CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
            cell64 eslot wEs ⋆ CaReadPre L stM1 csM1 xPtr (.nf fi poly) R ⋆ PDrop)
            (by framecalc using hR))⟩
    refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM1, arM1, csM1, rad1, .rat ((xden : Int) : Rat), _, hStep0M1.1, hStep0M1.2.2.1,
      hwfR1, trivial, hMul2Pre, fun rcM2 stM2 arM2 csM2 rad2 mM2 hrcM2 hStepM2 => ?_⟩
    have hStep0M2 := CaStep.trans hStep0M1 hStepM2
    dsimp only; refine ⟨fun h1M2 hwfR2 hscR2 hDenR2 _ _ hmM2 => ?_, fun h0M2 hmM2 => ?_⟩
    · subst h1M2; fbranch hbadM2 _hokM2; · exact absurd hbadM2 (by decide)
      wp_unfold
      have hcsM2Wf : csM2.Wf L := (caCtxFullAt_unpack
        (by framecalc using hmM2 : (CaCtxFullAt L ctx stM2 arM2 csM2 ⋆ _) mM2)).1
      have hmM2Sc : (CaCtxFullAt L ctx stM2 arM2 csM2 ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
          cell64 eslot wEs ⋆ CaFullAt stM2 radPtr rad2 ⋆
          CaReadPre L stM2 csM2 scalePtr (.rat ((xden : Int) : Rat))
            (CaReadPre L stM2 csM2 xPtr (.nf fi poly) R ⋆
              (CaFullAt stM2 scalePtr (.rat ((xden : Int) : Rat)) ⋆ PDrop))) mM2 := by
        have s1 := sep_mono (P' := CaFullAt stM2 scalePtr (.rat ((xden : Int) : Rat)))
          (fun _ h => CaFullAt.mono hStepM2.2.1 h)
          (by framecalc using hmM2 : (CaFullAt stM1 scalePtr _ ⋆ _) mM2)
        have s2 := sep_mono (P := CaReadPre L stM1 csM1 xPtr (.nf fi poly) R)
          (P' := CaReadPre L stM2 csM2 xPtr (.nf fi poly) R)
          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepM2.2.1 hStepM2.2.2.2.2.1 hr, hR⟩)
          (by framecalc using s1 : (CaReadPre L stM1 csM1 xPtr (.nf fi poly) R ⋆ _) mM2)
        obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using s2 :
          ((CaCtxFullAt L ctx stM2 arM2 csM2 ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
            cell64 eslot wEs ⋆ CaFullAt stM2 radPtr rad2) ⋆
           (CaReadPre L stM2 csM2 xPtr (.nf fi poly) R ⋆
            (CaFullAt stM2 scalePtr (.rat ((xden : Int) : Rat)) ⋆ PDrop))) mM2)
        exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
          ⟨Or.inl (caFullAt_to_caReads (R := CaReadPre L stM2 csM2 xPtr (.nf fi poly) R ⋆ PDrop)
            (by framecalc using hO)), hO⟩⟩
      have hdNe0 : (CReal.ofRat ((xden : Int) : Rat), (0 : CReal)) ≠ (0, 0) := fun h0 => by
        have := (CReal.ofRat_inj (p := ((xden : Int) : Rat)) (q := 0)).mp (congrArg Prod.fst h0)
        have hpos := Rat.natCast_pos.mpr hxDenPos; rw [Rat.intCast_natCast] at this; grind
      have hDenR1' : caDen csM1.toRef rad1 =
          some (CComplex.cMul zx (CReal.ofRat ((xden : Int) : Rat), 0)) :=
        hDenR1 _ _ (caDen_mono_ctx hcsWf hStep04.2.2.2.2.1 hDenX) rfl
      have hDenR2' : caDen csM2.toRef rad2 =
          some (CComplex.cMul (CComplex.cMul zx (CReal.ofRat ((xden : Int) : Rat), 0))
            (CReal.ofRat ((xden : Int) : Rat), 0)) :=
        hDenR2 _ _ hDenR1' rfl
      refine hJrad mM2 ⟨stM2, arM2, csM2, rad2, .rat ((xden : Int) : Rat),
        (CReal.ofRat ((xden : Int) : Rat), 0), _, hStep0M2, hwfR2, trivial,
        hscR2 (hscR1 hscXK (caFieldScale_zero hcsKWf)) (caFieldScale_zero hcsM1Wf),
        caFieldScale_zero hcsM2Wf, hdNe0, hDenR2', rfl,
        fun q hq hq1 => by cases hq; rw [hq1, CReal.ofRat_one], by framecalc using hmM2Sc⟩
    · subst h0M2; fbranch _hokM2 hbadM2
      · wp_unfold
        have s1 := sep_mono (P := CaReadPre L stM1 csM1 xPtr (.nf fi poly) R)
          (P' := CaReadPre L stM2 csM2 xPtr (.nf fi poly) R)
          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepM2.2.1 hStepM2.2.2.2.2.1 hr, hR⟩)
          (by framecalc using hmM2 : (CaReadPre L stM1 csM1 xPtr (.nf fi poly) R ⋆ _) mM2)
        exact hFail stM2 arM2 csM2 _ mM2 hStep0M2 (by framecalc using s1)
      · exact absurd rfl hbadM2
  · subst h0M1; fbranch _hokM1 hbadM1
    · wp_unfold
      have s1 := sep_mono (P := CaReadPre L stK csK xPtr (.nf fi poly) R)
        (P' := CaReadPre L stM1 csM1 xPtr (.nf fi poly) R)
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepM1.2.1 hStepM1.2.2.2.2.1 hr, hR⟩)
        (by framecalc using hmM1 : (CaReadPre L stK csK xPtr (.nf fi poly) R ⋆ _) mM1)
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
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.special tag) R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx (.special tag)) = 1 →
          caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ q : Rat, CaElemRef.special tag = .rat q →
          caDen cs'.toRef xr = some (caComplexSqrt (CReal.ofRat q, 0))) →
        (∀ z : CComplex, caDen cs.toRef (.special tag) = some z →
          caDen cs'.toRef xr = some (caComplexSqrt z)) →
        ((∃ t, CaElemRef.special tag = .special t) → ∃ t, xr = .special t) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_sqrt.body (ctx, resPtr, xPtr, ()) m Q X := by
  have hRdX0 : CaReads st m xPtr (.special tag) := by
    obtain ⟨mL, mO, rfl, hdO, hL, hO⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full
      (sep_iff.mpr ⟨mL, mO, rfl, hdO, hL, ⟨caUnaryPre_to_readable hO, hO⟩⟩)
  dsimp only [Func.wp, ca_sqrt, ca_sqrt_body]; wp_unfold
  have hNz : BitVec.ofNat 64 tag ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h; have hPos : 0 < tag := hwfX.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfX.2, show (0#64 : BitVec 64).toNat = 0 from rfl]
      at h1
    omega
  refine ⟨BitVec.ofNat 64 tag, hRdX0.2.1, ?_⟩
  fbranch _hSpNz hSp0; rotate_left; · exact absurd hSp0 hNz
  have hmSl : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ R) m := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr (.special tag) R ⋆ _) m)
    framecalc using s1
  obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DR0, hS0⟩, hOS0⟩ := sep_iff.mp
    (by framecalc using hmSl : (CaFullSlot resPtr ⋆ _) m)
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
  exact (hQ 1#64 st arF cs (.special 1) ms1 (Or.inr rfl) (CaStep.of_arena hst harF hExtF)).1 rfl
    ⟨by decide, by decide⟩ (fun _ => caFieldScale_zero hcsWf) (fun _ h => by cases h)
    (fun _ hz => by cases hz) (fun _ => ⟨1, rfl⟩) (by framecalc using hmF)

private abbrev caSqrtUnscaleXinExpr (ctx arenaPtr xinPtr xPtr : BitVec 64) (Jxin : Cont []) :
    Expr Val Cont [i64] :=
  .let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun p6 =>
  .load i64 (Arg.var p6.1) fun ld3 =>
  .load i64 (Arg.var xPtr) fun ld4 =>
  .let_ { code := .mul i64, args := (Arg.var ld4, Arg.imm 96, ()) } fun p7 =>
  .let_ { code := .add i64, args := (Arg.var ld3, Arg.var p7.1, ()) } fun p8 =>
  .let_ { code := .add i64, args := (Arg.var p8.1, Arg.imm 80, ()) } fun p9 =>
  .load i64 (Arg.var p9.1) fun ld5 =>
  .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var ld5, Arg.imm 0, ()) } fun p10 =>
  .jnz (Arg.var p10.1)
    (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun p11 =>
     .load i64 (Arg.var p11.1) fun ld6 =>
     .load i64 (Arg.var xPtr) fun ld7 =>
     .let_ { code := .mul i64, args := (Arg.var ld7, Arg.imm 96, ()) } fun p12 =>
     .let_ { code := .add i64, args := (Arg.var ld6, Arg.var p12.1, ()) } fun p13 =>
     .let_ { code := .add i64, args := (Arg.var p13.1, Arg.imm 8, ()) } fun p14 =>
     .load i64 (Arg.var p14.1) fun ld8 =>
     .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
       (Arg.var arenaPtr, Arg.imm 8, ()) fun p15 =>
     .let_ { code := .mul i64, args := (Arg.var ld8, Arg.imm 8, ()) } fun p16 =>
     .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
       (Arg.var arenaPtr, Arg.var p16.1, ()) fun p17 =>
     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p15.1, Arg.imm 0, ()) } fun p18 =>
     .jnz (Arg.var p18.1) (.ret (Arg.imm 0, ()))
       (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p17.1, Arg.imm 0, ()) } fun p19 =>
        .jnz (Arg.var p19.1) (.ret (Arg.imm 0, ()))
          (.group (sig := [[i64]]) (fun Js1 =>
            Blocks.cons (fun p20 =>
              .let_ { code := .cmp .ult i64 .bool rfl, args := (Arg.var p20.1, Arg.var ld8, ()) }
                fun p21 =>
              .jnz (Arg.var p21.1)
                (.let_ { code := .mul i64, args := (Arg.var p20.1, Arg.imm 8, ()) } fun pa =>
                 .let_ { code := .add i64, args := (Arg.var p17.1, Arg.var pa.1, ()) } fun pb =>
                 .let_ { code := .add i64, args := (Arg.var p13.1, Arg.imm 16, ()) } fun p22 =>
                 .load i64 (Arg.var p22.1) fun lde =>
                 .let_ { code := .mul i64, args := (Arg.var p20.1, Arg.imm 8, ()) } fun p23 =>
                 .let_ { code := .add i64, args := (Arg.var lde, Arg.var p23.1, ()) } fun p24 =>
                 .load i64 (Arg.var p24.1) fun ldv =>
                 .store (t := i64) (Arg.var ldv) (Arg.var pb.1)
                   (.let_ { code := .add i64, args := (Arg.var p20.1, Arg.imm 1, ()) } fun pn =>
                    .jump Js1.1 (Arg.var pn.1, ())))
                (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_ctx_field_mpoly_from_exts"
                   (Arg.var ctx, Arg.var p15.1, Arg.var p17.1, Arg.var ld8, ()) fun p22 =>
                 .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p22.1, Arg.imm 0, ()) }
                   fun p23 =>
                 .jnz (Arg.var p23.1) (.ret (Arg.imm 0, ()))
                   (.load i64 (Arg.var p15.1) fun ldfi =>
                    .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_lift_to_field"
                      (Arg.var ctx, Arg.var xinPtr, Arg.var xPtr, Arg.var ldfi, ()) fun pl =>
                    .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pl.1, Arg.imm 0, ()) }
                      fun bl =>
                    .jnz (Arg.var bl.1) (.ret (Arg.imm 0, ())) (.jump Jxin ())))) Blocks.nil)
           fun Js => .jump Js.1 (Arg.imm 0, ()))))
    (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
       (Arg.var ctx, Arg.var xinPtr, Arg.var xPtr, ()) fun pc =>
     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pc.1, Arg.imm 0, ()) } fun bc =>
     .jnz (Arg.var bc.1) (.ret (Arg.imm 0, ())) (.jump Jxin ()))

private theorem caSqrt_unscale_xin_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hMpolyFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr xin : BitVec 64}
    {st : PoolState} {ar ar1 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {zx : CComplex} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {Jxin : Cont []} {m1 : Mem 64}
    (hStep1 : CaStep st st ar ar1 cs cs) (hcsWf : cs.Wf L)
    (hwfX : CaElemWf cs x) (hNotSp : ∀ tag, x ≠ .special tag)
    (hDenX : caDen cs.toRef x = some zx)
    (hm1 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot xin ⋆ CaUnaryPre L st cs resPtr xPtr x R) m1)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hJxin : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xinE : CaElemRef)
      (P' : Mem 64 → Prop) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' → CaElemWf cs' xinE →
      caFieldScale cs' (caElemFieldIdx xinE) = 1 → (∀ tag, xinE ≠ .special tag) →
      caDen cs'.toRef xinE = some zx →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ CaFullAt st' xin xinE ⋆ P' ⋆ R) m' →
      Jxin () m') :
    wp Γ Q X (caSqrtUnscaleXinExpr ctx L.arenaPtr xin xPtr Jxin) m1 := by
  dsimp only [caSqrtUnscaleXinExpr]
  have hRdX : CaReads st m1 xPtr x := by
    obtain ⟨mL, _, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm1 :
      ((CaCtxFullAt L ctx st ar1 cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) ⋆ _) m1)
    obtain ⟨mC, mU, rfl, hdCU, hC, hU⟩ := sep_iff.mp hL
    exact CaReads.mono_mem (memSub_union_left hdO)
      (caReadable_to_caReads_full (sep_iff.mpr ⟨mC, mU, rfl, hdCU, hC,
        ⟨caUnaryPre_to_readable hU, hU⟩⟩))
  have hCopyBranch : caFieldScale cs (caElemFieldIdx x) = 1 →
      wp Γ Q X
        (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
           (Arg.var ctx, Arg.var xin, Arg.var xPtr, ()) fun pc =>
         .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pc.1, Arg.imm 0, ()) } fun bc =>
         .jnz (Arg.var bc.1) (.ret (Arg.imm 0, ())) (.jump Jxin ())) m1 := fun hscX => by
    have hCpPre : (CaCtxFullAt L ctx st ar1 cs ⋆
        CaUnaryPre L st cs xin xPtr x (CaUnaryPre L st cs resPtr xPtr x R)) m1 :=
      caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm1)
        (fun _ hU => caUnaryPre_to_readable hU)
    refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨L, st, ar1, cs, x, _, hStep1.1, hStep1.2.2.1, hwfX, hCpPre,
      fun rcCp ar2 m2 hrcCp har2 hE2 => ?_⟩
    have hStep2 := CaStep.trans hStep1 (CaStep.of_arena hStep1.1 har2 hE2)
    dsimp only; refine ⟨fun h1Cp hm2 => ?_, fun h0Cp hm2 => ?_⟩
    · subst h1Cp; fbranch hbad _hok; · exact absurd hbad (by decide)
      wp_unfold
      have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
        (by framecalc using hm2 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m2)
      exact hJxin st ar2 cs x emp m2 hStep2 hwfX hscX hNotSp hDenX (by framecalc using s1)
    · subst h0Cp; fbranch _hok hbad
      · wp_unfold
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
          (by framecalc using hm2 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m2)
        exact hFail st ar2 cs _ m2 hStep2 (by framecalc using s1)
      · exact absurd rfl hbad
  obtain ⟨_, hUnp1⟩ :=
    caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st ar1 cs ⋆ _) m1)
  wp_unfold
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm1), 0#64, hRdX.1, ?_⟩
    rw [show (0#64 : BitVec 64) * 96 = 0#64 by decide, BitVec.add_zero]
    have h0Lt : 0 < cs.fields.length := (List.getElem?_eq_some_iff.mp hcsWf.2.2.2.2.1).1
    obtain ⟨_, hF0⟩ := caFieldArrayAt_split_sm h0Lt
      (by framecalc using hUnp1 : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m1)
    have hGet0 : cs.fields[0]'h0Lt = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hcsWf.2.2.2.2.1)
    rw [hGet0, show BitVec.ofNat 64 (96 * 0) = 0#64 by decide, BitVec.add_zero] at hF0
    unfold CaFieldFullAt at hF0; dsimp only at hF0
    refine ⟨0#64, loadVal_cell64 (by framecalc using hF0), ?_⟩
    fbranch hbad _h0; · exact absurd rfl hbad
    exact hCopyBranch (caFieldScale_zero hcsWf)
  | nf fi poly =>
    obtain ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, _⟩ := hwfX
    refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm1),
      BitVec.ofNat 64 fi, hRdX.1, ?_⟩
    rw [bv64_mul_96_sm]
    obtain ⟨_, hF⟩ := caFieldArrayAt_split_sm hfiLt
      (by framecalc using hUnp1 : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m1)
    have hFEq : cs.fields[fi]'hfiLt = .nf extIdx nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hF
    refine ⟨0#64, loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
      (loadVal_cell64 (by framecalc using hFCells)), ?_⟩
    fbranch hbad _h0; · exact absurd rfl hbad
    exact hCopyBranch (by unfold caFieldScale caElemFieldIdx; rw [hGetF]; rfl)
  | mpolyQ fi Nx Dx =>
    obtain ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hwfX
    have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    have hFWf := hcsWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
    refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm1),
      BitVec.ofNat 64 fi, hRdX.1, ?_⟩
    rw [bv64_mul_96_sm]
    obtain ⟨_, hF⟩ := caFieldArrayAt_split_sm hfiLt
      (by framecalc using hUnp1 : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m1)
    have hFEq : cs.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨extPtr, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF
    have hSubF : memSub mF m1 := by rw [← huF]; exact memSub_union_left hdF
    have hldV : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) =
        some (if isVieta then 1#64 else 0#64) :=
      loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
    refine ⟨if isVieta then 1#64 else 0#64, hldV, ?_⟩
    cases isVieta
    · simp only [Bool.false_eq_true, ↓reduceIte]
      fbranch hbad _h0; · exact absurd rfl hbad
      exact hCopyBranch (by unfold caFieldScale caElemFieldIdx; rw [hGetF]; rfl)
    · simp only [↓reduceIte]; fbranch _h1 hbad; rotate_left; · exact absurd hbad (by decide)
      have hesLt : es.length < 2 ^ 24 := hFWf.2.2.1
      have hesPos : 0 < es.length := hFWf.2.2.2.2.2.2.1
      have hwfX' : CaElemWf cs (.mpolyQ fi Nx Dx) :=
        ⟨es, ideal, true, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩
      have hldLen : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) =
          some (BitVec.ofNat 64 es.length) :=
        loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
      refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm1),
        BitVec.ofNat 64 fi, hRdX.1, ?_⟩
      rw [bv64_mul_96_sm]
      refine ⟨BitVec.ofNat 64 es.length, hldLen, ?_⟩
      refine wp_ca_arena_alloc_opt (al := 8) hAlloc hStep1.2.2.1 rfl 8#64 rfl (by decide)
        (by framecalc using hm1) (fun ufslot ar2 m2 har2 hE2 hm2 => ?_)
      wp_unfold; rw [bv64_mul_8_sm]
      refine wp_ca_arena_alloc_opt (al := 8 * es.length) hAlloc har2 rfl
        (BitVec.ofNat 64 (8 * es.length)) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega)
        (by framecalc using hm2) (fun ebuf ar3 m3 har3 hE3 hm3 => ?_)
      have hStep3 := CaStep.trans hStep1
        (CaStep.of_arena hStep1.1 har3 (ArenaState.Extends.trans hE2 hE3))
      have hFail3 : Q (0#64, ()) m3 := by
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
          (by framecalc using hm3 :
            (CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m3)
        exact hFail st ar3 cs _ m3 hStep3 (by framecalc using s1)
      fbranch huf0 hufNz; · exact hFail3
      fbranch heb0 hebNz; · exact hFail3
      simp only [show ufslot ≠ 0#64 from hufNz, show ebuf ≠ 0#64 from hebNz, ↓reduceIte] at hm3
      obtain ⟨mUf, mOUf, huUf, hdUf, hUfR, hOUf⟩ := sep_iff.mp
        (by framecalc using hm3 : (region ufslot 8 ⋆ _) m3)
      obtain ⟨wUf, hwUf⟩ := region8_to_cell64 hUfR
      have hm3Uf := sep_iff.mpr ⟨mUf, mOUf, huUf, hdUf, hwUf, hOUf⟩
      obtain ⟨mEb, mOEb, huEb, hdEb, hEbR, hOEb⟩ := sep_iff.mp
        (by framecalc using hm3Uf : (region ebuf (8 * es.length) ⋆ _) m3)
      obtain ⟨buf0, hbuf0Len, hbuf0Arr⟩ := region_to_array64C es.length ebuf (by omega) hEbR
      have hm3Arr := sep_iff.mpr ⟨mEb, mOEb, huEb, hdEb, hbuf0Arr, hOEb⟩
      let FrameL : Mem 64 → Prop :=
        CaCtxFullAt L ctx st ar3 cs ⋆ cell64 ufslot wUf ⋆ CaFullSlot xin ⋆
        CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R
      let InvU : Nat → Prop := fun ui => ui ≤ es.length
      let MemU : Nat → Mem 64 → Prop := fun ui =>
        array64 ebuf ((es.take ui).map (BitVec.ofNat 64)) ⋆
        array64 (ebuf + BitVec.ofNat 64 (8 * ui)) (buf0.drop ui)
      refine wp_while_record (α := Nat) (proj := fun ui => (BitVec.ofNat 64 ui, ()))
        (μ := fun ui => es.length - ui) InvU MemU FrameL
        (fun Ju hJu => by
          wp_unfold
          exact hJu 0 m3 (Nat.zero_le _) (by
            dsimp only [MemU, FrameL]
            simp only [List.take_zero, List.map_nil, array64, List.drop_zero,
              show BitVec.ofNat 64 (8 * 0) = 0#64 by decide, BitVec.add_zero]
            framecalc using hm3Arr))
        (fun Ju ui ml hUiLe hml ihU => ?_)
      simp only [Blocks.get]; wp_unfold; dsimp only [MemU, FrameL] at hml
      have huiNat : (BitVec.ofNat 64 ui).toNat = ui := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlenNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      fbranch huiLt huiGe
      · have huiLtN : ui < es.length := by rw [huiNat, hlenNat] at huiLt; exact huiLt
        obtain ⟨_, hUnpL⟩ :=
          caCtxFullAt_unpack (by framecalc using hml : (CaCtxFullAt L ctx st ar3 cs ⋆ _) ml)
        obtain ⟨_, hFL⟩ := caFieldArrayAt_split_sm hfiLt
          (by framecalc using hUnpL : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) ml)
        rw [hFEq] at hFL; unfold CaFieldFullAt at hFL
        obtain ⟨mFL, _, huFL, hdFL, ⟨extPtrL, _, _, _, _, _, _, hFCL⟩, _⟩ := sep_iff.mp hFL
        have hSubFL : memSub mFL ml := by rw [← huFL]; exact memSub_union_left hdFL
        have hldEP : loadVal ml i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) =
            some extPtrL := loadVal_of_memSub hSubFL (loadVal_cell64 (by framecalc using hFCL))
        have hldElem : loadVal ml i64 (extPtrL + BitVec.ofNat 64 (8 * ui)) =
            some (BitVec.ofNat 64 (es[ui]'huiLtN)) := by
          have h1 := array64_getElem_load_sm (i := ui) (ws := es.map (BitVec.ofNat 64))
            (by simp [huiLtN]) (by framecalc using hFCL : (array64 extPtrL _ ⋆ _) mFL)
          simpa only [List.getElem_map] using loadVal_of_memSub hSubFL h1
        rw [bv64_mul_8_sm]
        refine ⟨extPtrL, hldEP, BitVec.ofNat 64 (es[ui]'huiLtN), hldElem, ?_⟩
        have hDropCons : buf0.drop ui = (buf0[ui]'(by omega)) :: buf0.drop (ui + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hDropCons] at hml; simp only [array64] at hml
        obtain ⟨hstS, hml2⟩ := store_cell64 (BitVec.ofNat 64 (es[ui]'huiLtN))
          (by framecalc using hml : (cell64 (ebuf + BitVec.ofNat 64 (8 * ui)) _ ⋆ _) ml)
        refine ⟨hstS, ?_⟩
        generalize storeMem ml i64 (ebuf + BitVec.ofNat 64 (8 * ui))
          (BitVec.ofNat 64 (es[ui]'huiLtN)) = ml2 at hml2 ⊢
        rw [bv64_ofNat_add_one (by omega)]
        refine ihU (ui + 1) ml2 (by omega) (by omega) ?_
        dsimp only [MemU, FrameL]
        have hTakeSucc : (es.take (ui + 1)).map (BitVec.ofNat 64) =
            (es.take ui).map (BitVec.ofNat 64) ++ [BitVec.ofNat 64 (es[ui]'huiLtN)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem huiLtN, Option.toList_some,
            List.map_append]; rfl
        have hTkLen : ((es.take ui).map (BitVec.ofNat 64)).length = ui := by simp; omega
        have hNextAddr : ebuf + BitVec.ofNat 64 (8 * ui) + 8 =
            ebuf + BitVec.ofNat 64 (8 * (ui + 1)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
          omega
        rw [hNextAddr] at hml2
        obtain ⟨mA, mB, huAB, hdAB, hA, hB⟩ := sep_iff.mp (by framecalc using hml2 :
          ((array64 ebuf ((es.take ui).map (BitVec.ofNat 64)) ⋆
            cell64 (ebuf + BitVec.ofNat 64 (8 * ui)) (BitVec.ofNat 64 (es[ui]'huiLtN))) ⋆ _) ml2)
        have hApp : array64 ebuf ((es.take (ui + 1)).map (BitVec.ofNat 64)) mA := by
          rw [hTakeSucc, array64_append_sm, hTkLen]; simp only [array64, sep_emp]; exact hA
        have ht := sep_iff.mpr ⟨mA, mB, huAB, hdAB, hApp, hB⟩; framecalc using ht
      · -- Loop exit: `ui = es.length` -> `ca_ctx_field_mpoly_from_exts` -> `ca_lift_to_field`
        have huiEq : ui = es.length := by rw [huiNat, hlenNat] at huiGe; omega
        subst huiEq
        simp only [List.take_length, show buf0.drop es.length = [] by
          rw [List.drop_eq_nil_iff]; omega, array64] at hml
        have hInLen : (es.map (BitVec.ofNat 64)).length = (BitVec.ofNat 64 es.length).toNat := by
          simp [hlenNat]
        have hInBounds : ∀ w ∈ es.map (BitVec.ofNat 64), w.toNat < cs.exts.length := by
          intro w hw; obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hw
          have heLt := hFWf.2.1 e0 he0
          have hcap : cs.exts.length ≤ L.extCap := hcsWf.2.1
          have h24 : L.extCap < 2 ^ 24 := hcsWf.1.2.2.2.2.1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact heLt
        refine wp_call_spec hMpolyFromExts ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar3, cs, wUf, es.map (BitVec.ofNat 64), _, hStep3.1, har3, hInLen,
          hInBounds, by framecalc using hml, fun rcM stM arM csM fiM mM hrcM hStepM _ => ?_⟩
        have hStep0M := CaStep.trans hStep3 hStepM
        dsimp only; refine ⟨fun h1M hfM hmM => ?_, fun h0M _ hcsEqM hmM => ?_⟩
        · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
          wp_unfold
          obtain ⟨fM, hGetFM, hScFM, _⟩ := hfM
          refine ⟨BitVec.ofNat 64 fiM, loadVal_cell64 (by framecalc using hmM), ?_⟩
          have hcsMWf : csM.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)).1
          have hfiMToNat : (BitVec.ofNat 64 fiM).toNat = fiM := by
            have h1 := (List.getElem?_eq_some_iff.mp hGetFM).1
            have h2 := hcsMWf.2.2.1; have h3 := hcsMWf.1.2.2.2.2.2.2.1
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hmML := sep_mono (P' := CaUnaryPre L stM csM resPtr xPtr (.mpolyQ fi Nx Dx) R)
            (fun _ h => caUnaryPre_mono hStepM.2.1 hStepM.2.2.2.2.1 h)
            (by framecalc using hmM :
              (CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mM)
          have hLiftPre : (CaCtxFullAt L ctx stM arM csM ⋆
              CaUnaryPre L stM csM xin xPtr (.mpolyQ fi Nx Dx)
                (CaUnaryPre L stM csM resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
                 cell64 ufslot (BitVec.ofNat 64 fiM) ⋆
                 array64 ebuf (es.map (BitVec.ofNat 64)))) mM :=
            caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmML)
              (fun mR hR => by
                obtain ⟨_, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
                  (CaUnaryPre L stM csM resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mR)
                exact CaReadable.mono_mem (memSub_union_left hdU) (caUnaryPre_to_readable hU))
          refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stM, arM, csM, .mpolyQ fi Nx Dx, fM, _, hStep0M.1, hStep0M.2.2.1,
            caElemWf_mono_ctx hStepM.2.2.2.2.1 hwfX', by rwa [hfiMToNat], hLiftPre,
            fun rcL stL arL xinE mL hrcL hPL => ?_⟩
          have hStep0L := CaStep.trans hStep0M (CaStep.of_poly hPL)
          dsimp only; refine ⟨fun h1L hwfIn hNotSpL _ hDenL _ hmL => ?_, fun h0L hmL => ?_⟩
          · subst h1L; fbranch hbadL _hokL; · exact absurd hbadL (by decide)
            wp_unfold
            obtain ⟨hNotSpIn, hFiIn⟩ := hNotSpL hNotSp
            have hDenIn : caDen csM.toRef xinE = some zx :=
              (hDenL zx (caDen_mono_ctx hcsWf hStepM.2.2.2.2.1 hDenX)).1
            have hScIn : caFieldScale csM (caElemFieldIdx xinE) = 1 := by
              rw [hFiIn, hfiMToNat]; unfold caFieldScale; rw [hGetFM]; exact hScFM
            have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ h => caUnaryPre_to_caFullSlot h)
              (by framecalc using hmL :
                (CaUnaryPre L stM csM resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mL)
            exact hJxin stL arL csM xinE _ mL hStep0L hwfIn hScIn hNotSpIn hDenIn
              (by framecalc using s1)
          · subst h0L; fbranch _hokL hbadL
            · wp_unfold
              have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                (fun _ h => caUnaryPre_to_caFullSlot h)
                (by framecalc using hmL :
                  (CaUnaryPre L stM csM resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mL)
              exact hFail stL arL csM _ mL hStep0L (by framecalc using s1)
            · exact absurd rfl hbadL
        · subst h0M; cases hcsEqM; fbranch _hokM hbadM
          · wp_unfold
            have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ h => caUnaryPre_to_caFullSlot h)
              (by framecalc using hmM :
                (CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mM)
            exact hFail stM arM cs _ mM hStep0M (by framecalc using s1)
          · exact absurd rfl hbadM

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
    (hFindUnary : Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec)
    (hMpolyFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec) :
    ∀ xs m Q X, caSqrtFullSpec xs m Q X → Func.wp Γ ca_sqrt.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hDefOrSp, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  by_cases hSp : ∃ tag, x = .special tag
  · obtain ⟨tag, rfl⟩ := hSp
    exact ca_sqrt_wp_special Γ hInit hst har hcsWf hwfX hm hQ
  have hNotSp : ∀ tag, x ≠ .special tag := fun tag h => hSp ⟨tag, h⟩
  obtain ⟨zx, hDenX⟩ : ∃ zx, caDen cs.toRef x = some zx :=
    hDefOrSp.elim id (fun ⟨tag, hEq⟩ => absurd hEq (hNotSp tag))
  have hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  have hSucc0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexSqrt zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      refine (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfR (fun _ => hscR)
        (fun q hx => ?_) (fun z hz => by rw [Option.some.inj (hz.symm.trans hDenX)]; exact hDenR)
        (fun ⟨tag, hx⟩ => absurd hx (hNotSp tag)) (by framecalc using hmF)
      subst hx; simp only [caDen] at hDenX; rw [Option.some.inj hDenX]; exact hDenR
  dsimp only [Func.wp, ca_sqrt, ca_sqrt_body]; wp_unfold
  have hRdX0 : CaReads st m xPtr x := by
    obtain ⟨mL, mO, rfl, hdO, hL, hO⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full
      (sep_iff.mpr ⟨mL, mO, rfl, hdO, hL, ⟨caUnaryPre_to_readable hO, hO⟩⟩)
  obtain ⟨spX, hldSp, hSpIff⟩ := caSqrt_ld_special hwfX hRdX0
  refine ⟨spX, hldSp, ?_⟩
  fbranch hSpNz hSp0; · exact absurd (hSpIff.mpr hNotSp) hSpNz
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm),
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun xin ar1 m1 har1 hE1 hm1 => ?_)
  have hStep1 := CaStep.of_arena (cs := cs) hst har1 hE1
  fbranch hxin0 hxinNz
  · have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using hm1 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m1)
    exact hFail0 st ar1 cs _ m1 hStep1 (by framecalc using s1)
  simp only [show xin ≠ 0#64 from hxinNz, ↓reduceIte] at hm1
  have hm1Sl := sep_mono (P' := CaFullSlot xin) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm1 : (region xin 144 ⋆ _) m1)
  -- Join `Jxin` after unscaling Vieta / copying into `xin`
  refine wp_join0 (fun mJ => ∃ stJ arJ csJ xinE PJ,
      CaStep st stJ ar arJ cs csJ ∧ CaElemWf csJ xinE ∧
      caFieldScale csJ (caElemFieldIdx xinE) = 1 ∧ (∀ tag, xinE ≠ .special tag) ∧
      caDen csJ.toRef xinE = some zx ∧
      (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullAt stJ xin xinE ⋆ PJ ⋆ R) mJ)
    (fun _ mJ ⟨st1, ar1', cs1, xinE, P1, hStep01, hwfIn, hscIn, hNotSpIn, hDenIn, hmJ⟩ => ?_)
    (fun Jxin hJxin => caSqrt_unscale_xin_wp Γ hAlloc hCopy hMpolyFromExts hLift
      hStep1 hcsWf hwfX hNotSp hDenX (by framecalc using hm1Sl) hFail0
      (fun st' ar' cs' xinE P' m' hSt' hwf' hsc' hns' hd' hm' =>
        hJxin m' ⟨st', ar', cs', xinE, P', hSt', hwf', hsc', hns', hd', hm'⟩))
  simp only [Blocks.get]; wp_unfold
  have hcs1Wf : cs1.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hmJ : (CaCtxFullAt L ctx st1 ar1' cs1 ⋆ _) mJ)).1
  have hRdIn0 : CaReads st1 mJ xin xinE :=
    caFullAt_to_caReads (by framecalc using hmJ : (CaFullAt st1 xin xinE ⋆ _) mJ)
  obtain ⟨fiW, hldFi, hFi0Rat, hFiNzNotRat⟩ := caSqrt_ld_fieldIdx hcs1Wf hwfIn hNotSpIn hRdIn0
  refine ⟨fiW, hldFi, ?_⟩
  fbranch hFi0 hFiNz
  · -- `xin->field_idx == 0ULL`: `return ca_sqrt_rat(ctx, res, &xin->q)`
    obtain ⟨q, rfl⟩ := hFi0Rat hFi0
    have hRatPre : (CaCtxFullAt L ctx st1 ar1' cs1 ⋆ CaFullSlot resPtr ⋆
        (fun mR => BigRatReads st1 mR (xin + 16#64) q ∧
          (CaFullAt st1 xin (.rat q) ⋆ P1 ⋆ R) mR)) mJ := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hmJ :
        ((CaCtxFullAt L ctx st1 ar1' cs1 ⋆ CaFullSlot resPtr) ⋆
         (CaFullAt st1 xin (.rat q) ⋆ P1 ⋆ R)) mJ)
      have hRdQ : CaReads st1 mO xin (.rat q) :=
        caFullAt_to_caReads (R := P1 ⋆ R) (by framecalc using hO)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨hRdQ.2.2, hO⟩⟩
    refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar1', cs1, q, _, hStep01.1, hStep01.2.2.1, hRatPre,
      fun rcR stR arR csR xr mR hrcR hStepR => ?_⟩
    have hStep0R := CaStep.trans hStep01 hStepR
    dsimp only; refine ⟨fun h1R hwfR hscR hDenR hmR => ?_, fun h0R hmR => ?_⟩
    · subst h1R; wp_unfold
      simp only [caDen] at hDenIn; have hzq := Option.some.inj hDenIn; subst hzq
      exact hSucc0 stR arR csR xr _ mR hStep0R hwfR hscR hDenR (by framecalc using hmR)
    · subst h0R; wp_unfold
      exact hFail0 stR arR csR _ mR hStep0R (by framecalc using hmR)
  -- `xin->field_idx != 0ULL`
  have hNotRatIn : ∀ q, xinE ≠ .rat q := hFiNzNotRat hFiNz
  -- Branch 3: `if (ca_sqrt_denest_nf(ctx, res, xin) != 0ULL) return 1ULL;`
  have hDenPre : (CaCtxFullAt L ctx st1 ar1' cs1 ⋆
      CaUnaryPre L st1 cs1 resPtr xin xinE (CaFullAt st1 xin xinE ⋆ P1 ⋆ R)) mJ :=
    caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmJ)
      (fun _ hR => Or.inl (caFullAt_to_caReads (R := P1 ⋆ R) (by framecalc using hR)))
  refine wp_call_spec hDenest ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st1, ar1', cs1, xinE, _, hStep01.1, hStep01.2.2.1, hwfIn, hscIn, hNotSpIn, hDenPre,
    fun rcD stD arD csD xrD mD hrcD hStepD => ?_⟩
  have hStep0D := CaStep.trans hStep01 hStepD
  dsimp only; refine ⟨fun h1D hwfD hscD hDenD hmD => ?_, fun h0D hmD => ?_⟩
  · subst h1D; fbranch _hokD hbadD; rotate_left; · exact absurd hbadD (by decide)
    wp_unfold
    exact hSucc0 stD arD csD xrD _ mD hStep0D hwfD hscD (hDenD zx hDenIn) (by framecalc using hmD)
  · subst h0D; fbranch hbadD _hokD; · exact absurd rfl hbadD
    let RIn := CaFullAt st1 xin xinE ⋆ (P1 ⋆ R)
    have hmDL : (CaCtxFullAt L ctx stD arD csD ⋆ CaFullSlot resPtr ⋆
        CaReadPre L stD csD xin xinE RIn) mD := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by dsimp only [RIn]; framecalc using hmD :
        ((CaCtxFullAt L ctx stD arD csD ⋆ CaFullSlot resPtr) ⋆ RIn) mD)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
        ⟨Or.inl (CaReads.mono hStepD.2.1 (caFullAt_to_caReads (R := P1 ⋆ R) hO)), hO⟩⟩
    have hFailIn : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
        (m' : Mem 64), CaStep st1 st' ar1' ar' cs1 cs' →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆
          CaReadPre L st' cs' xin xinE RIn) m' → Q (0#64, ()) m' :=
      fun st' ar' cs' P m' hSt' hm' => by
        have s1 := sep_mono (P' := RIn) (fun _ h => h.2)
          (by framecalc using hm' : (CaReadPre L st' cs' xin xinE RIn ⋆ _) m')
        dsimp only [RIn] at s1
        exact hFail0 st' ar' cs' _ m' (CaStep.trans hStep01 hSt') (by framecalc using s1)
    have hSuccIn : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
        (P : Mem 64 → Prop) (m' : Mem 64), CaStep st1 st' ar1' ar' cs1 cs' → CaElemWf cs' xr →
        caFieldScale cs' (caElemFieldIdx xr) = 1 →
        caDen cs'.toRef xr = some (caComplexSqrt zx) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
          CaReadPre L st' cs' xin xinE RIn) m' → Q (1#64, ()) m' :=
      fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' => by
        have s1 := sep_mono (P' := RIn) (fun _ h => h.2)
          (by framecalc using hm' : (CaReadPre L st' cs' xin xinE RIn ⋆ _) m')
        dsimp only [RIn] at s1
        exact hSucc0 st' ar' cs' xr _ m' (CaStep.trans hStep01 hSt') hwfR hscR hDenR
          (by framecalc using s1)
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
    have hE05 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
      (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4 hE5)))
    have hStep05 := CaStep.trans hStepD (CaStep.of_arena hStepD.1 har5 hE05)
    have hFailA : Q (0#64, ()) m5 := hFailIn stD ar5 csD _ m5 hStep05 (by framecalc using hm5)
    fbranch hp0 hpNz; · exact hFailA
    fbranch hr0 hrNz; · exact hFailA
    fbranch hw0 hwNz; · exact hFailA
    fbranch hg0 hgNz; · exact hFailA
    fbranch hc0 hcNz; · exact hFailA
    simp only [show prodPtr ≠ 0#64 from hpNz, show ratPtr ≠ 0#64 from hrNz,
      show wPtr ≠ 0#64 from hwNz, show gPtr ≠ 0#64 from hgNz, show candPtr ≠ 0#64 from hcNz,
      ↓reduceIte] at hm5
    have hm5Sl := caSqrt_alloc5_slots (m := m5) (by framecalc using hm5)
    let InvK : Nat × PoolState × ArenaState × CaCtxState → Prop := fun ⟨k, stK, arK, csK⟩ =>
      k ≤ L.extCap ∧ CaStep st1 stK ar1' arK cs1 csK
    let MemK : Nat × PoolState × ArenaState × CaCtxState → Mem 64 → Prop :=
      fun ⟨_, stK, arK, csK⟩ =>
      CaCtxFullAt L ctx stK arK csK ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
      CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
      CaReadPre L stK csK xin xinE RIn
    refine wp_while_record (α := Nat × PoolState × ArenaState × CaCtxState)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => L.extCap - s.1) InvK MemK emp
      (fun Jk hJk => by
        wp_unfold; exact hJk (0, stD, ar5, csD) m5 ⟨Nat.zero_le _, hStep05⟩
          (by dsimp only [MemK]; framecalc using hm5Sl))
      (fun Jk ⟨k, stK, arK, csK⟩ mlK ⟨hkLeCap, hStepK⟩ hmlK ihK => ?_)
    simp only [Blocks.get]; wp_unfold; dsimp only [MemK] at hmlK
    have hcsKWf : csK.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)).1
    have hCap24 : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlenNat : (BitVec.ofNat 64 csK.exts.length).toNat = csK.exts.length := by
      have := hcsKWf.2.1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨BitVec.ofNat 64 csK.exts.length, caCtxFullAt_load_extLen (by framecalc using hmlK), ?_⟩
    fbranch hkLt hkGe
    · have hkLtLen : k < csK.exts.length := by rw [hkNat, hlenNat] at hkLt; exact hkLt
      have hk1LeCap : k + 1 ≤ L.extCap := by have := hcsKWf.2.1; omega
      obtain ⟨_, hUnpK⟩ :=
        caCtxFullAt_unpack (by framecalc using hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)
      obtain ⟨_, hEK⟩ := caExtArrayAt_split_sm hkLtLen
        (by framecalc using hUnpK : (CaExtArrayAt stK L.extsPtr csK.exts ⋆ _) mlK)
      let ek := csK.exts[k]'hkLtLen
      have hGetEK : csK.exts[k]? = some ek := List.getElem?_eq_getElem hkLtLen
      refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hmlK), ?_⟩
      rw [bv64_mul_224_sm]
      refine wp_join0 (fun mN => ∃ stN arN csN, CaStep st1 stN ar1' arN cs1 csN ∧
          MemK (0, stN, arN, csN) mN)
        (fun _ mN ⟨stN, arN, csN, hStN, hmN⟩ => by
          simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          exact ihK (k + 1, stN, arN, csN) mN (by dsimp only; omega) ⟨hk1LeCap, hStN⟩
            (by dsimp only [MemK] at hmN ⊢; framecalc using hmN))
        (fun Jnext hJnext => ?_)
      wp_unfold; unfold CaExtFullAt at hEK
      obtain ⟨mE, _, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hEK
      have hSubE : memSub mE mlK := by rw [← huE]; exact memSub_union_left hdE
      refine ⟨caExtTag ek.kind,
        loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells)), ?_⟩
      fbranch hKind5 hKindNe5
      rotate_left
      · exact hJnext mlK ⟨stK, arK, csK, hStepK, by dsimp only [MemK]; framecalc using hmlK⟩
      have hKindSq : ∃ arg, ek.kind = .sqrtOf arg := by
        cases hK : ek.kind <;> simp [caExtTag, hK] at hKind5; exact ⟨_, rfl⟩
      obtain ⟨arg, hKindEq⟩ := hKindSq
      have heWfSq := (hcsKWf.2.2.2.2.2.1 k hkLtLen).2.2; rw [hKindEq] at heWfSq
      obtain ⟨aidx, rkE, hAI, hGetArg, hwfRk, hscRk, hDenRk, _⟩ := heWfSq
      have haidxLt : aidx < csK.args.length := (List.getElem?_eq_some_iff.mp hGetArg).1
      rw [hAI] at hECells; dsimp only at hECells
      have hldAI : loadVal mlK i64 (L.extsPtr + BitVec.ofNat 64 (224 * k) + 16#64) =
          some (BitVec.ofNat 64 aidx) :=
        loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
      refine ⟨BitVec.ofNat 64 aidx, hldAI, ?_⟩
      fbranch hHasArg hNoArg
      rotate_left
      · exact hJnext mlK ⟨stK, arK, csK, hStepK, by dsimp only [MemK]; framecalc using hmlK⟩
      refine ⟨L.argsPtr, caCtxFullAt_load_args (by framecalc using hmlK),
        BitVec.ofNat 64 aidx, hldAI, ?_⟩
      rw [show BitVec.ofNat 64 aidx * 144 = BitVec.ofNat 64 (144 * aidx) from bv64_mul_144_eq aidx]
      refine wp_join0 (fun mR => ∃ stR arR csR, CaStep st1 stR ar1' arR cs1 csR ∧
          csK.Extends csR ∧ MemK (0, stR, arR, csR) mR)
        (fun _ mR ⟨stR, arR, csR, hStR, hcsKR, hmR⟩ => by
          simp only [Blocks.get]; dsimp only [MemK] at hmR
          have hcsRWf : csR.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hmR : (CaCtxFullAt L ctx stR arR csR ⋆ _) mR)).1
          obtain ⟨e0, eR, h0E, hRE, hkeR, _, _, _⟩ := hcsKR.2.2.2.1 k hkLtLen
          have he0Eq : e0 = ek := Option.some.inj (h0E.symm.trans hGetEK)
          have hKindR : eR.kind = .sqrtOf arg := by rw [hkeR, he0Eq, hKindEq]
          exact caSqrt_ratio_try Γ hCaDiv hSqrtRat hSetGen hCaMul hCert hCopy
            hStR hcs1Wf hcsRWf hwfIn hscIn hDenIn hRE hKindR
            (Nat.lt_of_lt_of_le haidxLt hcsKR.2.2.1)
            (by rw [hcsKR.2.2.2.2.2.1 aidx haidxLt, hGetArg])
            (caElemWf_mono_ctx hcsKR hwfRk)
            (by rw [caFieldScale_elem_mono hcsKWf hcsKR hwfRk]; exact hscRk)
            (caDen_mono_ctx hcsKWf hcsKR hDenRk) hmR hFailIn hSuccIn
            (fun stN arN csN mN hStN hmN => hJnext mN ⟨stN, arN, csN, hStN, hmN⟩))
        (fun Jratio hJratio =>
          caSqrt_prod_try Γ hCaMul hSqrtRat hCaDiv hSetGen hCert hCopy
            hStepK hcs1Wf hcsKWf hwfIn hscIn hDenIn hGetEK hKindEq haidxLt hGetArg hwfRk hscRk
            hDenRk (by framecalc using hmlK) hFailIn hSuccIn
            (fun stR arR csR mR hStR hcsKR hmR => hJratio mR ⟨stR, arR, csR, hStR, hcsKR, hmR⟩))
    · refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepK.2.2.1 rfl 144#64 rfl (by decide)
        (by framecalc using hmlK) (fun radPtr ar1 m1 har1 hE1 hm1 => ?_)
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
        (by framecalc using hm1) (fun scalePtr ar2 m2 har2 hE2 hm2 => ?_)
      refine wp_ca_arena_alloc_opt (al := 8) hAlloc har2 rfl 8#64 rfl (by decide)
        (by framecalc using hm2) (fun eslot ar3 m3 har3 hE3 hm3 => ?_)
      have hStep03 := CaStep.trans hStepK
        (CaStep.of_arena hStepK.1 har3
          (ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 hE3)))
      have hFailA : Q (0#64, ()) m3 := hFailIn stK ar3 csK _ m3 hStep03 (by framecalc using hm3)
      fbranch hrad0 hradNz; · exact hFailA
      fbranch hsc0 hscNz; · exact hFailA
      fbranch hes0 hesNz; · exact hFailA
      simp only [show radPtr ≠ 0#64 from hradNz, show scalePtr ≠ 0#64 from hscNz,
        show eslot ≠ 0#64 from hesNz, ↓reduceIte] at hm3
      obtain ⟨wEs, hm3Sl⟩ := caSqrt_alloc3_slots (m := m3) (by framecalc using hm3)
      have hCandNeSc : candPtr ≠ scalePtr := caFullSlot_ne_caFullSlot_sm
        (by framecalc using hm3Sl : (CaFullSlot candPtr ⋆ CaFullSlot scalePtr ⋆ _) m3)
      have hRadNeSc : radPtr ≠ scalePtr := caFullSlot_ne_caFullSlot_sm
        (by framecalc using hm3Sl : (CaFullSlot radPtr ⋆ CaFullSlot scalePtr ⋆ _) m3)
      have hRdXK : CaReads stK m3 xin xinE := by
        obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm3Sl :
          ((CaCtxFullAt L ctx stK ar3 csK ⋆ CaReadPre L stK csK xin xinE RIn) ⋆ _) m3)
        exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
      wp_unfold
      refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm3Sl),
        BitVec.ofNat 64 (caElemFieldIdx xinE), ?_, ?_⟩
      · cases xinE with
        | rat _ => exact absurd rfl (hNotRatIn _)
        | nf fi _ => exact hRdXK.1
        | mpolyQ fi _ _ => exact hRdXK.1
        | special tag => exact absurd rfl (hNotSpIn tag)
      rw [bv64_mul_96_sm]
      refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stK, ar3, csK, _, hStep03.1, har3, by framecalc using hm3Sl,
        fun ar4 m4 har4 hE4 hm4 => ?_⟩
      dsimp only
      have hStep04 := CaStep.trans hStep03 (CaStep.of_arena hStep03.1 har4 hE4)
      let JradInv (e : CaElemRef) (mJ : Mem 64) : Prop :=
        ∃ stJ arJ csJ radE scaleE dVal P',
          CaStep st1 stJ ar1' arJ cs1 csJ ∧ CaElemWf csJ radE ∧ CaElemWf csJ scaleE ∧
          caFieldScale csJ (caElemFieldIdx radE) = 1 ∧
          caFieldScale csJ (caElemFieldIdx scaleE) = 1 ∧ dVal ≠ (0, 0) ∧
          caDen csJ.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) ∧
          caDen csJ.toRef scaleE = some dVal ∧
          (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) ∧
          (CaCtxFullAt L ctx stJ arJ csJ ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
           cell64 eslot wEs ⋆ CaFullAt stJ radPtr radE ⋆
           CaReadPre L stJ csJ scalePtr scaleE (CaReadPre L stJ csJ xin e RIn ⋆ P')) mJ
      refine wp_join0 (JradInv xinE)
        (fun _ mJ ⟨stJ, arJ, csJ, radE, scaleE, dVal, P', hStJ, hwfR, hwfS, hscR, hscS,
          hdNe0, hDenR, hDenS, hScOne, hmJ⟩ => by
          simp only [Blocks.get]
          have hcsJWf : csJ.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hmJ : (CaCtxFullAt L ctx stJ arJ csJ ⋆ _) mJ)).1
          exact caSqrt_jrad_body Γ hFindUnary hSetGen hCaDiv hCert hCopy
            hStJ hcs1Wf hcsJWf hCandNeSc hwfIn hDenIn hwfR hwfS hscR hscS hdNe0 hDenR hDenS
            hScOne hmJ hFailIn hSuccIn)
        (fun Jrad hJrad => ?_)
      let PDrop := CaFullSlot prodPtr ⋆ CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr
      have hDoCopy := fun J hJ =>
        caSqrt_do_copy_wp (X := X) (candPtr := candPtr) (eslot := eslot) (wEs := wEs)
          (radPtr := radPtr) (scalePtr := scalePtr) (PDrop := PDrop) (J := J) (m4 := m4)
          Γ hCopy hcs1Wf hcsKWf hStep04 hwfIn hscIn hDenIn
          (by dsimp only [PDrop]; framecalc using hm4) hFailIn hJ
      cases xinE with
      | rat q => exact absurd rfl (hNotRatIn q)
      | special tag => exact absurd rfl (hNotSpIn tag)
      | nf fi poly =>
        have ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, _⟩ := hwfIn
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
        obtain ⟨mF, _, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hF4
        have hldKind : loadVal m4 i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) = some 1#64 :=
          loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
            (loadVal_cell64 (by framecalc using hFCells))
        refine wp_join0 (fun mE => mE = m4) (fun _ mE hmE => by
          subst mE; simp only [Blocks.get]
          refine wp_join0 (JradInv (.nf fi poly))
            (fun _ mB hB => by simp only [Blocks.get]; wp_unfold; exact hJrad mB hB)
            (fun Jrad2 hJrad2 => by
              refine wp_join0 (fun mB => mB = m4) (fun _ mB hmB => by
                subst mB; simp only [Blocks.get]; exact hDoCopy Jrad2 hJrad2)
                (fun Jcp hJcp => by
                  wp_unfold; refine ⟨1#64, hldKind, fun h => absurd h (by decide),
                    fun _ => hJcp m4 rfl⟩)))
          (fun Jelse hJelse => ?_)
        wp_unfold; refine ⟨1#64, hldKind, fun _ => ?_, fun h => absurd rfl h⟩
        have hRdX4 : CaReads stK m4 xin (.nf fi poly) := by
          obtain ⟨mL, _, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm4 :
            ((CaCtxFullAt L ctx stK ar4 csK ⋆ CaReadPre L stK csK xin (.nf fi poly) RIn) ⋆ _) m4)
          exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
        obtain
          ⟨mX, hSubX, _, xden, hxDenPos, _, _, _, _, _, xdenH, _, _, _, _, _, _, hxDenD, hxCells⟩ :=
          hRdX4.2.2.2
        have hldXDen : loadVal m4 i64 (xin + 40#64) = some xdenH := by
          have hv := loadVal_of_memSub hSubX (loadVal_cell64 (by framecalc using hxCells :
            (cell64 (xin + 32#64 + 8#64) xdenH ⋆ _) mX))
          rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide] at hv
        obtain ⟨Fp4, hSpP4, _, _⟩ :=
          caCtxFullAt_split_pool (by framecalc using hm4 : (CaCtxFullAt L ctx stK ar4 csK ⋆ _) m4)
        have hOneD4 : BigInt.Denotes stK 3#64 1 :=
          Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
        refine ⟨xdenH, hldXDen, ?_⟩
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨stK, (xden : Int), 1, _, hStep04.1, hxDenD, hOneD4, by framecalc using hSpP4, ?_⟩
        dsimp only; wp_unfold; fbranch hDenNe1 hDenEq1
        rotate_left; · exact hJelse m4 rfl
        exact caSqrt_scale_nf_wp (PDrop := PDrop) Γ hSetZ hCaMul hcs1Wf hcsKWf hStep04
          hwfIn hscIn hDenIn hxDenPos hxDenD hldXDen (by dsimp only [PDrop]; framecalc using hm4)
          hFailIn hJrad
      | mpolyQ fi Nx Dx =>
        obtain ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hwfIn
        have hfiLt : fi < cs1.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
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
        obtain ⟨mF, _, huF, hdF, ⟨_, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF4
        have hldKind : loadVal m4 i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) = some 2#64 :=
          loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
            (loadVal_cell64 (by framecalc using hFCells))
        refine wp_join0 (fun mE => mE = m4) (fun _ mE hmE => by
          subst mE; simp only [Blocks.get]
          refine wp_join0 (JradInv (.mpolyQ fi Nx Dx))
            (fun _ mB hB => by simp only [Blocks.get]; wp_unfold; exact hJrad mB hB)
            (fun Jrad2 hJrad2 => by
              refine wp_join0 (fun mC => mC = m4) (fun _ mC hmC => by
                subst mC; simp only [Blocks.get]; exact hDoCopy Jrad2 hJrad2)
                (fun Jcp hJcp => by
                  wp_unfold; refine ⟨2#64, hldKind, fun _ => ?_, fun h => absurd rfl h⟩
                  obtain ⟨Fp4, hIsOnePre⟩ := caSqrt_mpoly_isOne_pre (m4 := m4) hStep04.2.1
                    (F := CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆
                      CaFullSlot radPtr ⋆ CaFullAt stK scalePtr (.rat 1) ⋆ PDrop)
                    (by dsimp only [RIn, PDrop]; framecalc using hm4)
                  refine wp_call_spec hMpIsOne ?_; dsimp only [vals, Arg.val]
                  refine ⟨stK, Dx, _, hStep04.1, hIsOnePre, ?_⟩
                  dsimp only; wp_unfold; fbranch hNotOne hIsOne
                  rotate_left; · exact hJcp m4 rfl
                  have hm4ScSl :=
                    sep_mono (P' := CaFullSlot scalePtr) (fun _ h => caFullAt_to_caFullSlot h)
                    (by framecalc using hm4 : (CaFullAt stK scalePtr (.rat 1) ⋆ _) m4)
                  exact caSqrt_scale_mpoly Γ hInit hMpOne hCaMul hStep04 hcsKWf hRadNeSc hGetFK
                    (by change caFieldScale csK (caElemFieldIdx (.mpolyQ fi Nx Dx)) = 1
                        rw [caFieldScale_elem_mono (x := .mpolyQ fi Nx Dx) hcs1Wf hStep04.2.2.2.2.1
                          ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩]
                        exact hscIn)
                    (caElemWf_mono_ctx hStep04.2.2.2.2.1
                      ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩)
                    (caDen_mono_ctx hcs1Wf hStep04.2.2.2.2.1 hDenIn) (by framecalc using hm4ScSl)
                    hFailIn
                    (fun stJ arJ csJ radE scaleE dVal P' mJ hStJ hwfR hwfS hscR hscS hdNe0 hDenR
                      hDenS hScOne hmJ =>
                      hJrad2 mJ ⟨stJ, arJ, csJ, radE, scaleE, dVal, P', hStJ, hwfR, hwfS, hscR,
                        hscS, hdNe0, hDenR, hDenS, hScOne, hmJ⟩))))
          (fun Jelse hJelse => by
            wp_unfold; refine ⟨2#64, hldKind, fun h => absurd h (by decide),
              fun _ => hJelse m4 rfl⟩)

#assert_std3 ca_sqrt_wp

/-! ## 3. `ca_abs_wp` (Fn 43) -/

theorem ca_abs_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hAbs2 : Γ.Has "ca_abs2" caAbs2FullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec) :
    ∀ xs m Q X, caAbsFullSpec xs m Q X → Func.wp Γ ca_abs.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hDefOrSp, hm, hQ⟩
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  dsimp only [Func.wp, ca_abs, ca_abs_body]; wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun a2 ar1 m1 har1 hExt1 hm1 => ?_)
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  fbranch ha20 ha2Nz
  · have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using hm1 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m1)
    exact hFail st ar1 cs _ m1 hStep01 (by framecalc using s1)
  simp only [show a2 ≠ 0#64 from ha2Nz, ↓reduceIte] at hm1
  have hm1Sl := sep_mono (P' := CaFullSlot a2) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm1 : (region a2 144 ⋆ _) m1)
  have hAbs2Pre : (CaCtxFullAt L ctx st ar1 cs ⋆
      CaUnaryPre L st cs a2 xPtr x (CaFullSlot resPtr ⋆ R)) m1 := by
    have hU := caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm1Sl :
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot a2 ⋆ CaUnaryPre L st cs resPtr xPtr x R) m1)
      (fun _ h => caUnaryPre_to_readable h)
    have hDrop := sep_mono
      (P := CaUnaryPre L st cs a2 xPtr x (CaUnaryPre L st cs resPtr xPtr x R))
      (P' := CaUnaryPre L st cs a2 xPtr x (CaFullSlot resPtr ⋆ R))
      (fun _ hU => by
        unfold CaUnaryPre at hU ⊢
        by_cases ha2x : a2 = xPtr <;> (
          simp only [ha2x, ↓reduceIte] at hU ⊢
          obtain ⟨mA, mB, rfl, hd, hA, hRd, hB⟩ := sep_iff.mp hU
          exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hRd, caUnaryPre_to_caFullSlot hB⟩))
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
      · exact Or.inl ⟨_, hDenA2 zx hzx trivial⟩
      · exact Or.inr (hSpA2 hSp)
    have hSqrtPre : (CaCtxFullAt L ctx st1 ar2 cs1 ⋆
        CaUnaryPre L st1 cs1 resPtr a2 a2E (CaFullAt st1 a2 a2E ⋆ R)) m2 :=
      caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm2)
        (fun _ hR => Or.inl (caFullAt_to_caReads (R := R) hR))
    refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar2, cs1, a2E, _, hStep02.1, hStep02.2.2.1, hwfA2, hDefA2, hSqrtPre,
      fun rc2 st2 ar3 cs2 xr m3 hrc2 hStep2 => ?_⟩
    dsimp only; refine ⟨fun h12 hwfR hscR _ hSqR _ hm3 => ?_, fun h02 hm3 => ?_⟩
    · subst h12; wp_unfold
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m3) (P := CaFullAt st1 a2 a2E) hStep2.2.2.1
          (by framecalc using hm3)
      refine (hQ 1#64 st2 arF cs2 xr m3 (Or.inr rfl)
        (CaStep.trans (CaStep.trans hStep02 hStep2) (CaStep.of_arena hStep2.1 harF hExtF))).1 rfl
        hwfR (fun hsc => hscR (hscA2 hsc)) (fun z hz => ?_) (by framecalc using hmF)
      have hA2Eq := hDenA2 z hz trivial
      have hSq := hSqR (z.1 * z.1 + z.2 * z.2, 0) hA2Eq
      rwa [caComplexSqrt_real_nonneg
        (CReal.add_nonneg (CReal.sq_nonneg z.1) (CReal.sq_nonneg z.2))] at hSq
    · subst h02; wp_unfold
      exact hFail st2 ar3 cs2 _ m3 (CaStep.trans hStep02 hStep2) (by framecalc using hm3)
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFail st1 ar2 cs1 _ m2 (CaStep.trans hStep01 hStep1) (by framecalc using hm2)
    · exact absurd rfl hbad1

#assert_std3 ca_abs_wp

end

end LeanQbe.T.Examples.Flint.Proofs
