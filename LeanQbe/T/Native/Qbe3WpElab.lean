/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Native.Qbe3WpWrap
public import LeanQbe.T.Native.Qbe3WpDetFloatMod
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
public meta import Lean
public meta import LeanQbe.T.Native.Qbe3Wp
public meta import LeanQbe.T.Native.Qbe3WpWrap
public meta import LeanQbe.T.Native.Qbe3WpDetFloatMod
public meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Axiom PHOAS 3-`ByteArray` Elaborator Bridge (`LeanQbe.T.Native.Qbe3WpElab`)

Pure-Lean `<= std3` canonical-constant proof wrappers (`mod : Module`, `fn : Sym`, explicit
`SizedBytes` / `zeroByteArray` / `ByteArray.empty` buffers — ensuring `evalQbe3Wp` always receives
a monomorphic `Module` constant, a string literal `fn`, and `O(1)` compact `ByteArray` terms) plus
the `MetaM` proof-term builder used by `attest/LeanQbeAttest.lean` (`0` minted axioms, `<= std3`,
preserving the `NativeProc.post_of_returns proc insE obsE hRet` outer head).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

/-! ## 1. Pure `<= std3` Canonical `O(1)` Proof Combinators & `@[qbe_ops_det]` Syntax -/

/-- Extract `U.mod.opsDet = true` from `U.mod.exprOpsDet = true` via `U.bodyEnv_ok`. -/
public theorem qbeUnit_opsDet_of_exprOpsDet (U : QbeUnit) (h : U.mod.exprOpsDet = true) :
    U.mod.opsDet = true :=
  LeanQbe.T.Module.opsDet_of_exprOpsDet (fun fn hfn => by
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
    exact (U.bodyEnv_ok.fnsOk pre fn post hsplit).1) h

mutual
private theorem denote_opsDet_of_tflat {rs : List Ty} :
    ∀ (tf : LeanQbe.T.TFlat rs) (vs : List ((_ : LeanQbe.T.Ty) × Unit))
      (ls : List ((_ : List LeanQbe.T.Ty) × Unit)),
      tf.opsDet = true →
      (LeanQbe.T.denote (fun _ => Unit) (fun _ => Unit) tf vs ls).opsDet = true
  | .let_ op k, vs, ls, h => by
    simp only [LeanQbe.T.TFlat.opsDet, Bool.and_eq_true] at h
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArgs vs op.args with
    | none => rfl
    | some _ =>
      simp only [LeanQbe.T.Expr.opsDet, h.1, Bool.true_and]
      exact denote_opsDet_of_tflat k _ ls h.2
  | .roAddr _ k, vs, ls, h => denote_opsDet_of_tflat k _ ls h
  | .fnAddr _ k, vs, ls, h => denote_opsDet_of_tflat k _ ls h
  | .load _ a k, vs, ls, h => by
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArg vs a with
    | none => rfl
    | some _ => exact denote_opsDet_of_tflat k _ ls h
  | .store v a k, vs, ls, h => by
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArg vs v <;> cases LeanQbe.T.denoteArg vs a <;>
      first | rfl | exact denote_opsDet_of_tflat k vs ls h
  | .call _ _ args k _, vs, ls, h => by
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArgs vs args with
    | none => rfl
    | some _ => exact denote_opsDet_of_tflat k _ ls h
  | .callTable _ _ idx args k, vs, ls, h => by
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArg vs idx <;> cases LeanQbe.T.denoteArgs vs args <;>
      first | rfl | exact denote_opsDet_of_tflat k _ ls h
  | .callInd fn _ args k, vs, ls, h => by
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArg vs fn <;> cases LeanQbe.T.denoteArgs vs args <;>
      first | rfl | exact denote_opsDet_of_tflat k _ ls h
  | .stackalloc _ _ _ _ _, _, _, h => nomatch h
  | .jnz c t e, vs, ls, h => by
    simp only [LeanQbe.T.TFlat.opsDet, Bool.and_eq_true] at h
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArg vs c with
    | none => rfl
    | some _ =>
      simp only [LeanQbe.T.Expr.opsDet, denote_opsDet_of_tflat t vs ls h.1,
        denote_opsDet_of_tflat e vs ls h.2, Bool.and_self]
  | .jump (ts := ts) j args, vs, ls, _ => by
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.lookupL ls ts j <;> first | rfl | (
      cases LeanQbe.T.denoteArgs vs args <;> rfl)
  | .ret args, vs, _, _ => by
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArgs vs args <;> rfl
  | .exit _ args, vs, _, _ => by
    dsimp only [LeanQbe.T.denote]
    cases LeanQbe.T.denoteArgs vs args <;> rfl
  | .hlt, _, _, _ => rfl
  | .group bodies k, vs, ls, h => by
    simp only [LeanQbe.T.TFlat.opsDet, Bool.and_eq_true] at h
    dsimp only [LeanQbe.T.denote, LeanQbe.T.Expr.opsDet]
    rw [denoteBlocks_opsDet_of_tblocks bodies vs _ h.1,
      denote_opsDet_of_tflat k vs _ h.2]
    rfl

private theorem denoteBlocks_opsDet_of_tblocks {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : LeanQbe.T.TBlocks rs sig)
      (vs : List ((_ : LeanQbe.T.Ty) × Unit)) (ls : List ((_ : List LeanQbe.T.Ty) × Unit)),
      bs.opsDet = true →
      (LeanQbe.T.denoteB (fun _ => Unit) (fun _ => Unit) bs vs ls).opsDet = true
  | [], .nil, _, _, _ => rfl
  | _ :: _, .cons b bs, vs, ls, h => by
    simp only [LeanQbe.T.TBlocks.opsDet, Bool.and_eq_true] at h
    dsimp only [LeanQbe.T.denoteB, LeanQbe.T.Blocks.opsDet]
    rw [denote_opsDet_of_tflat b _ ls h.1, denoteBlocks_opsDet_of_tblocks bs vs ls h.2]
    rfl
end

/-- Fast first-order `opsDet` certificate for materialized `TFlatFn` modules (avoids PHOAS
`denoteFunc` reduction in the kernel!). -/
public theorem qbeUnit_opsDet_of_flatFns (U : QbeUnit) (flatFns : List LeanQbe.T.TFlatFn)
    (heq : U.mod.fns = flatFns.map LeanQbe.T.TFlatFn.toFn)
    (hdet : flatFns.all (fun tf => tf.body.opsDet) = true) :
    U.mod.opsDet = true := by
  refine qbeUnit_opsDet_of_exprOpsDet U ?_
  rw [LeanQbe.T.Module.exprOpsDet, heq, List.all_map, List.all_eq_true]
  intro tf htf
  exact denote_opsDet_of_tflat tf.body _ [] (List.all_eq_true.mp hdet tf htf)

/-- Computable check that `wrapNm` does not collide with any function name in `mod.fns`. -/
@[expose] public def qbe3AllNameNe (mod : LeanQbe.T.Module) (wrapNm : LeanQbe.T.Sym) : Bool :=
  mod.fns.all (fun f => f.name != wrapNm)

/-- Prove `wrapNm ∉ mod.fns.map Fn.name` from `qbe3AllNameNe mod wrapNm = true`. -/
public theorem qbe3_fresh_of_all_ne (mod : LeanQbe.T.Module) (wrapNm : LeanQbe.T.Sym)
    (h : qbe3AllNameNe mod wrapNm = true) :
    wrapNm ∉ mod.fns.map LeanQbe.T.Fn.name := by
  intro hmem
  obtain ⟨fn, hfn, hnm⟩ := List.mem_map.mp hmem
  have hne := List.all_eq_true.mp h fn hfn
  simp [hnm] at hne

/-- `O(1)` length-only slot size for `qbe3PackBufs` (reads `SizedBytes.len` only). -/
@[expose] public def qbe3PackSlotLen (bs : Array SizedBytes) (scratch : ScratchSpec) (k : Nat) :
    Nat :=
  if h : k < bs.size then bs[k].len
  else (scratch[k - bs.size]?).getD 0

public theorem qbe3PackSlot_size (bs : Array SizedBytes) (scratch : ScratchSpec) (k : Nat) :
    (qbe3PackSlot bs scratch k).size = qbe3PackSlotLen bs scratch k := by
  unfold qbe3PackSlot qbe3PackSlotLen
  split
  · exact sizedBytes_toByteArray_size _
  · cases scratch[k - bs.size]? with
    | none => rfl
    | some sz => exact zeroByteArray_size sz

public theorem qbe3PackBufs_fit_of_lens (bs : Array SizedBytes) (scratch : ScratchSpec)
    (h : qbe3PackSlotLen bs scratch 0 + qbe3PackSlotLen bs scratch 1 +
         qbe3PackSlotLen bs scratch 2 ≤ qbe3MaxBytes) :
    let p := qbe3PackBufs bs scratch
    p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes := by
  dsimp only [qbe3PackBufs]
  rw [qbe3PackSlot_size, qbe3PackSlot_size, qbe3PackSlot_size]
  exact h

/-- Parametric `O(1)` `qbe3PackBufs` unfolding lemmas for all 10 `(numIns, numScratch)` shapes
with `numIns + numScratch ≤ 3` (never unfolds `SizedBytes.toByteArray` in the kernel!). -/
public theorem qbe3PackBufs_0_0 :
    qbe3PackBufs #[] #[] = (ByteArray.empty, ByteArray.empty, ByteArray.empty) := rfl
public theorem qbe3PackBufs_0_1 (w0 : Nat) :
    qbe3PackBufs #[] #[w0] = (zeroByteArray w0, ByteArray.empty, ByteArray.empty) := rfl
public theorem qbe3PackBufs_0_2 (w0 w1 : Nat) :
    qbe3PackBufs #[] #[w0, w1] = (zeroByteArray w0, zeroByteArray w1, ByteArray.empty) := rfl
public theorem qbe3PackBufs_0_3 (w0 w1 w2 : Nat) :
    qbe3PackBufs #[] #[w0, w1, w2] = (zeroByteArray w0, zeroByteArray w1, zeroByteArray w2) := rfl
public theorem qbe3PackBufs_1_0 (sb0 : SizedBytes) :
    qbe3PackBufs #[sb0] #[] = (sb0.toByteArray, ByteArray.empty, ByteArray.empty) := rfl
public theorem qbe3PackBufs_1_1 (sb0 : SizedBytes) (w0 : Nat) :
    qbe3PackBufs #[sb0] #[w0] = (sb0.toByteArray, zeroByteArray w0, ByteArray.empty) := rfl
public theorem qbe3PackBufs_1_2 (sb0 : SizedBytes) (w0 w1 : Nat) :
    qbe3PackBufs #[sb0] #[w0, w1] = (sb0.toByteArray, zeroByteArray w0, zeroByteArray w1) := rfl
public theorem qbe3PackBufs_2_0 (sb0 sb1 : SizedBytes) :
    qbe3PackBufs #[sb0, sb1] #[] = (sb0.toByteArray, sb1.toByteArray, ByteArray.empty) := rfl
public theorem qbe3PackBufs_2_1 (sb0 sb1 : SizedBytes) (w0 : Nat) :
    qbe3PackBufs #[sb0, sb1] #[w0] = (sb0.toByteArray, sb1.toByteArray, zeroByteArray w0) := rfl
public theorem qbe3PackBufs_3_0 (sb0 sb1 sb2 : SizedBytes) :
    qbe3PackBufs #[sb0, sb1, sb2] #[] =
      (sb0.toByteArray, sb1.toByteArray, sb2.toByteArray) := rfl

/-- Canonical-`mod`/`fn` `O(1)` wrapper around `qbe3WpSingleton_of_in2Scr1`. -/
public theorem qbe3WpSingleton_of_in2Scr1_canon {P : NativeProc} {mod : LeanQbe.T.Module}
    {fn : LeanQbe.T.Sym} {w : Nat} {outsSpec : Array (Nat × Nat)} {sb0 sb1 : SizedBytes}
    (hmod : P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = []) (hdet : P.unit.mod.opsDet = true)
    (habi : P.abi = (Qbe3Layout.in2Scr1 w outsSpec).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes) :
    Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) := by
  subst hmod; subst hfn
  have h1 : #[sb0.toByteArray.data.toList, sb1.toByteArray.data.toList] =
      sizedInputs #[sb0, sb1] := by
    simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  exact qbe3WpSingleton_of_in2Scr1 hext hdet habi sb0.toByteArray sb1.toByteArray
    (h1 ▸ hdom) (by simpa [sizedBytes_toByteArray_size] using hfit)

/-- Canonical-`mod`/`fn` `O(1)` wrapper around `qbe3WpSingleton_of_in1Scr2`. -/
public theorem qbe3WpSingleton_of_in1Scr2_canon {P : NativeProc} {mod : LeanQbe.T.Module}
    {fn : LeanQbe.T.Sym} {w0 w1 : Nat} {sb0 : SizedBytes}
    (hmod : P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = []) (hdet : P.unit.mod.opsDet = true)
    (habi : P.abi = (Qbe3Layout.in1Scr2 w0 w1).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + w0 + w1 ≤ qbe3MaxBytes) :
    Qbe3WpSingleton mod fn sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1) := by
  subst hmod; subst hfn
  have h1 : #[sb0.toByteArray.data.toList] = sizedInputs #[sb0] := by
    simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  exact qbe3WpSingleton_of_in1Scr2 hext hdet habi sb0.toByteArray
    (h1 ▸ hdom) (by simpa [sizedBytes_toByteArray_size] using hfit)

/-- Canonical-`mod`/`fn` `O(1)` wrapper around `qbe3WpSingleton_of_in3Scr0`. -/
public theorem qbe3WpSingleton_of_in3Scr0_canon {P : NativeProc} {mod : LeanQbe.T.Module}
    {fn : LeanQbe.T.Sym} {sb0 sb1 sb2 : SizedBytes}
    (hmod : P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = []) (hdet : P.unit.mod.opsDet = true)
    (habi : P.abi = Qbe3Layout.in3Scr0.abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1, sb2]) = true)
    (hfit : sb0.len + sb1.len + sb2.len ≤ qbe3MaxBytes) :
    Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray sb2.toByteArray := by
  subst hmod; subst hfn
  have h1 : #[sb0.toByteArray.data.toList, sb1.toByteArray.data.toList,
      sb2.toByteArray.data.toList] = sizedInputs #[sb0, sb1, sb2] := by
    simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  exact qbe3WpSingleton_of_in3Scr0 hext hdet habi sb0.toByteArray sb1.toByteArray sb2.toByteArray
    (h1 ▸ hdom) (by simpa [sizedBytes_toByteArray_size] using hfit)

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {w : Nat} {sb0 sb1 : SizedBytes} {rc : UInt64}
    (hmod : P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut hext habi hdom hfit hwp hrc

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {w outLen : Nat} {sb0 sb1 : SizedBytes}
    {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hmod : P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc)
    (hb2 : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).2.2.2 =
      paddedByteArray pfxLen pfxNat w)
    (hrem : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1 hext habi hdom hfit hle hwp hrc hb2 hrem

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {w outLen : Nat} {sb0 sb1 : SizedBytes}
    {rc : UInt64} {outNat : Nat}
    (hmod : P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc)
    (hb2 : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).2.2.2 =
      zeroByteArray w)
    (hrem : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero hext habi hdom hfit hle hwp hrc hb2 hrem

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_evalQbe3Wp_in1Scr2`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_in1Scr2_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {w0 w1 : Nat} {sb0 : SizedBytes} {rc : UInt64}
    (hmod : P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in1Scr2 w0 w1).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + w0 + w1 ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1))
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1) hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_evalQbe3Wp_in1Scr2 hext habi hdom hfit hwp hrc

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_evalQbe3Wp_in3Scr0`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_in3Scr0_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {sb0 sb1 sb2 : SizedBytes} {rc : UInt64}
    (hmod : P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = Qbe3Layout.in3Scr0.abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1, sb2]) = true)
    (hfit : sb0.len + sb1.len + sb2.len ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray sb2.toByteArray)
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray sb2.toByteArray hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0, sb1, sb2]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_evalQbe3Wp_in3Scr0 hext habi hdom hfit hwp hrc

/-- Canonical-`wMod` + explicit-buffer wrapper around `qbe3WpSingleton_of_wrapped`. -/
public theorem qbe3WpSingleton_of_wrapped_canon {P : NativeProc} {wMod : LeanQbe.T.Module}
    {wrapNm : LeanQbe.T.Sym} {bs : Array SizedBytes} {b0 b1 b2 : ByteArray}
    (hwMod : qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList = wMod)
    (hext : P.unit.mod.externs = []) (hdet : P.unit.mod.opsDet = true)
    (hfresh : wrapNm ∉ P.unit.mod.fns.map LeanQbe.T.Fn.name)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : qbe3PackSlotLen bs P.abi.scratch 0 + qbe3PackSlotLen bs P.abi.scratch 1 +
            qbe3PackSlotLen bs P.abi.scratch 2 ≤ qbe3MaxBytes)
    (hpack : qbe3PackBufs bs P.abi.scratch = (b0, b1, b2)) :
    Qbe3WpSingleton wMod wrapNm b0 b1 b2 := by
  subst hwMod
  have h := qbe3WpSingleton_of_wrapped hext hdet hfresh h3 hdom
    (qbe3PackBufs_fit_of_lens bs P.abi.scratch hfit)
  simpa [hpack] using h

/-- Canonical-`wMod` + explicit-buffer wrapper around
`nativeProc_returns_of_evalQbe3Wp_wrapped_noOut`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_wrapped_noOut_canon {P : NativeProc}
    {wMod : LeanQbe.T.Module} {wrapNm : LeanQbe.T.Sym} {bs : Array SizedBytes}
    {b0 b1 b2 : ByteArray} {rc : UInt64}
    (hwMod : qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList = wMod)
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map LeanQbe.T.Fn.name)
    (houts : P.abi.outs = #[])
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : qbe3PackSlotLen bs P.abi.scratch 0 + qbe3PackSlotLen bs P.abi.scratch 1 +
            qbe3PackSlotLen bs P.abi.scratch 2 ≤ qbe3MaxBytes)
    (hpack : qbe3PackBufs bs P.abi.scratch = (b0, b1, b2))
    (hwp : Qbe3WpSingleton wMod wrapNm b0 b1 b2)
    (hrc : (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp).1 = rc) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  subst hwMod
  have hwp' : let p := qbe3PackBufs bs P.abi.scratch
      Qbe3WpSingleton (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 := by simpa [hpack] using hwp
  have hrc' : let p := qbe3PackBufs bs P.abi.scratch
      (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 hwp').1 = rc := by
    dsimp only; revert hwp'; rw [hpack]; intro _; exact hrc
  exact nativeProc_returns_of_evalQbe3Wp_wrapped_noOut hext hfresh houts h3 hdom
    (qbe3PackBufs_fit_of_lens bs P.abi.scratch hfit) hwp' hrc'

/-- Canonical-`wMod` + explicit-buffer wrapper around
`nativeProc_returns_of_evalQbe3Wp_wrapped_out1`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_wrapped_out1_canon {P : NativeProc}
    {wMod : LeanQbe.T.Module} {wrapNm : LeanQbe.T.Sym} {bs : Array SizedBytes}
    {b0 b1 b2 : ByteArray} {outLen w : Nat} {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hwMod : qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList = wMod)
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map LeanQbe.T.Fn.name)
    (houts : P.abi.outs = #[(0, outLen)])
    (hscr0 : P.abi.scratch[0]? = some w)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : qbe3PackSlotLen bs P.abi.scratch 0 + qbe3PackSlotLen bs P.abi.scratch 1 +
            qbe3PackSlotLen bs P.abi.scratch 2 ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hpack : qbe3PackBufs bs P.abi.scratch = (b0, b1, b2))
    (hwp : Qbe3WpSingleton wMod wrapNm b0 b1 b2)
    (hrc : (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp).1 = rc)
    (hbuf : qbe3OutBuf (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp) bs.size =
      paddedByteArray pfxLen pfxNat w)
    (hrem : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  subst hwMod
  have hwp' : let p := qbe3PackBufs bs P.abi.scratch
      Qbe3WpSingleton (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 := by simpa [hpack] using hwp
  have hrc' : let p := qbe3PackBufs bs P.abi.scratch
      (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 hwp').1 = rc := by
    dsimp only; revert hwp'; rw [hpack]; intro _; exact hrc
  have hbuf' : let p := qbe3PackBufs bs P.abi.scratch
      qbe3OutBuf (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 hwp') bs.size = paddedByteArray pfxLen pfxNat w := by
    dsimp only; clear hrc'; revert hwp'; rw [hpack]; intro _; exact hbuf
  exact nativeProc_returns_of_evalQbe3Wp_wrapped_out1 hext hfresh houts hscr0 h3 hdom
    (qbe3PackBufs_fit_of_lens bs P.abi.scratch hfit) hle hwp' hrc' hbuf' hrem

/-- Canonical-`wMod` + explicit-buffer wrapper around
`nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero_canon {P : NativeProc}
    {wMod : LeanQbe.T.Module} {wrapNm : LeanQbe.T.Sym} {bs : Array SizedBytes}
    {b0 b1 b2 : ByteArray} {outLen w : Nat} {rc : UInt64} {outNat : Nat}
    (hwMod : qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList = wMod)
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map LeanQbe.T.Fn.name)
    (houts : P.abi.outs = #[(0, outLen)])
    (hscr0 : P.abi.scratch[0]? = some w)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : qbe3PackSlotLen bs P.abi.scratch 0 + qbe3PackSlotLen bs P.abi.scratch 1 +
            qbe3PackSlotLen bs P.abi.scratch 2 ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hpack : qbe3PackBufs bs P.abi.scratch = (b0, b1, b2))
    (hwp : Qbe3WpSingleton wMod wrapNm b0 b1 b2)
    (hrc : (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp).1 = rc)
    (hbuf : qbe3OutBuf (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp) bs.size = zeroByteArray w)
    (hrem : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  subst hwMod
  have hwp' : let p := qbe3PackBufs bs P.abi.scratch
      Qbe3WpSingleton (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 := by simpa [hpack] using hwp
  have hrc' : let p := qbe3PackBufs bs P.abi.scratch
      (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 hwp').1 = rc := by
    dsimp only; revert hwp'; rw [hpack]; intro _; exact hrc
  have hbuf' : let p := qbe3PackBufs bs P.abi.scratch
      qbe3OutBuf (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 hwp') bs.size = zeroByteArray w := by
    dsimp only; clear hrc'; revert hwp'; rw [hpack]; intro _; exact hbuf
  exact nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero hext hfresh houts hscr0 h3 hdom
    (qbe3PackBufs_fit_of_lens bs P.abi.scratch hfit) hle hwp' hrc' hbuf' hrem

/-- Canonical-`mod`/`fn` `O(1)` wrapper around `qbe3WpSingleton_detFloatMod_in2Scr1`. -/
public theorem qbe3WpSingleton_detFloatMod_in2Scr1_canon {P : NativeProc} {mod : LeanQbe.T.Module}
    {fn : LeanQbe.T.Sym} {w : Nat} {outsSpec : Array (Nat × Nat)} {sb0 sb1 : SizedBytes}
    (hmod : detFloatMod P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = (Qbe3Layout.in2Scr1 w outsSpec).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes) :
    Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) := by
  subst hmod; subst hfn
  have h1 : #[sb0.toByteArray.data.toList, sb1.toByteArray.data.toList] =
      sizedInputs #[sb0, sb1] := by
    simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  exact qbe3WpSingleton_detFloatMod_in2Scr1 hext hno habi sb0.toByteArray sb1.toByteArray
    (h1 ▸ hdom) (by simpa [sizedBytes_toByteArray_size] using hfit)

/-- Canonical-`mod`/`fn` `O(1)` wrapper around `qbe3WpSingleton_detFloatMod_in1Scr2`. -/
public theorem qbe3WpSingleton_detFloatMod_in1Scr2_canon {P : NativeProc} {mod : LeanQbe.T.Module}
    {fn : LeanQbe.T.Sym} {w0 w1 : Nat} {sb0 : SizedBytes}
    (hmod : detFloatMod P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = (Qbe3Layout.in1Scr2 w0 w1).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + w0 + w1 ≤ qbe3MaxBytes) :
    Qbe3WpSingleton mod fn sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1) := by
  subst hmod; subst hfn
  have h1 : #[sb0.toByteArray.data.toList] = sizedInputs #[sb0] := by
    simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  exact qbe3WpSingleton_detFloatMod_in1Scr2 hext hno habi sb0.toByteArray
    (h1 ▸ hdom) (by simpa [sizedBytes_toByteArray_size] using hfit)

/-- Canonical-`mod`/`fn` `O(1)` wrapper around `qbe3WpSingleton_detFloatMod_in3Scr0`. -/
public theorem qbe3WpSingleton_detFloatMod_in3Scr0_canon {P : NativeProc} {mod : LeanQbe.T.Module}
    {fn : LeanQbe.T.Sym} {sb0 sb1 sb2 : SizedBytes}
    (hmod : detFloatMod P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (habi : P.abi = Qbe3Layout.in3Scr0.abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1, sb2]) = true)
    (hfit : sb0.len + sb1.len + sb2.len ≤ qbe3MaxBytes) :
    Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray sb2.toByteArray := by
  subst hmod; subst hfn
  have h1 : #[sb0.toByteArray.data.toList, sb1.toByteArray.data.toList,
      sb2.toByteArray.data.toList] = sizedInputs #[sb0, sb1, sb2] := by
    simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  exact qbe3WpSingleton_detFloatMod_in3Scr0 hext hno habi sb0.toByteArray sb1.toByteArray
    sb2.toByteArray (h1 ▸ hdom) (by simpa [sizedBytes_toByteArray_size] using hfit)

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_detFloatMod_in2Scr1_noOut`. -/
public theorem nativeProc_returns_of_detFloatMod_in2Scr1_noOut_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {w : Nat} {sb0 sb1 : SizedBytes} {rc : UInt64}
    (hmod : detFloatMod P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_detFloatMod_in2Scr1_noOut hext habi hdom hfit hwp hrc

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_detFloatMod_in2Scr1_out1`. -/
public theorem nativeProc_returns_of_detFloatMod_in2Scr1_out1_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {w outLen : Nat} {sb0 sb1 : SizedBytes}
    {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hmod : detFloatMod P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc)
    (hb2 : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).2.2.2 =
      paddedByteArray pfxLen pfxNat w)
    (hrem : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_detFloatMod_in2Scr1_out1 hext habi hdom hfit hle hwp hrc hb2 hrem

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_detFloatMod_in2Scr1_out1_zero`. -/
public theorem nativeProc_returns_of_detFloatMod_in2Scr1_out1_zero_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {w outLen : Nat} {sb0 sb1 : SizedBytes}
    {rc : UInt64} {outNat : Nat}
    (hmod : detFloatMod P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 = rc)
    (hb2 : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).2.2.2 =
      zeroByteArray w)
    (hrem : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_detFloatMod_in2Scr1_out1_zero hext habi hdom hfit hle hwp hrc hb2 hrem

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_detFloatMod_in1Scr2`. -/
public theorem nativeProc_returns_of_detFloatMod_in1Scr2_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {w0 w1 : Nat} {sb0 : SizedBytes} {rc : UInt64}
    (hmod : detFloatMod P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in1Scr2 w0 w1).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + w0 + w1 ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1))
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1) hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_detFloatMod_in1Scr2 hext habi hdom hfit hwp hrc

/-- Canonical-`mod`/`fn` wrapper around `nativeProc_returns_of_detFloatMod_in3Scr0`. -/
public theorem nativeProc_returns_of_detFloatMod_in3Scr0_canon {P : NativeProc}
    {mod : LeanQbe.T.Module} {fn : LeanQbe.T.Sym} {sb0 sb1 sb2 : SizedBytes} {rc : UInt64}
    (hmod : detFloatMod P.unit.mod = mod) (hfn : P.fn = fn)
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = Qbe3Layout.in3Scr0.abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1, sb2]) = true)
    (hfit : sb0.len + sb1.len + sb2.len ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton mod fn sb0.toByteArray sb1.toByteArray sb2.toByteArray)
    (hrc : (evalQbe3Wp mod fn sb0.toByteArray sb1.toByteArray sb2.toByteArray hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0, sb1, sb2]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  subst hmod; subst hfn
  exact nativeProc_returns_of_detFloatMod_in3Scr0 hext habi hdom hfit hwp hrc

/-- Canonical-`wMod` + explicit-buffer wrapper around `qbe3WpSingleton_detFloatMod_wrapped`. -/
public theorem qbe3WpSingleton_detFloatMod_wrapped_canon {P : NativeProc} {wMod : LeanQbe.T.Module}
    {wrapNm : LeanQbe.T.Sym} {bs : Array SizedBytes} {b0 b1 b2 : ByteArray}
    (hwMod : qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList = wMod)
    (hext : P.unit.mod.externs = []) (hno : P.unit.mod.noStackAlloc = true)
    (hfresh : wrapNm ∉ P.unit.mod.fns.map LeanQbe.T.Fn.name)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : qbe3PackSlotLen bs P.abi.scratch 0 + qbe3PackSlotLen bs P.abi.scratch 1 +
            qbe3PackSlotLen bs P.abi.scratch 2 ≤ qbe3MaxBytes)
    (hpack : qbe3PackBufs bs P.abi.scratch = (b0, b1, b2)) :
    Qbe3WpSingleton wMod wrapNm b0 b1 b2 := by
  subst hwMod
  have h := qbe3WpSingleton_detFloatMod_wrapped hext hno hfresh h3 hdom
    (qbe3PackBufs_fit_of_lens bs P.abi.scratch hfit)
  simpa [hpack] using h

/-- Canonical-`wMod` + explicit-buffer wrapper around
`nativeProc_returns_of_detFloatMod_wrapped_noOut`. -/
public theorem nativeProc_returns_of_detFloatMod_wrapped_noOut_canon {P : NativeProc}
    {wMod : LeanQbe.T.Module} {wrapNm : LeanQbe.T.Sym} {bs : Array SizedBytes}
    {b0 b1 b2 : ByteArray} {rc : UInt64}
    (hwMod : qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList = wMod)
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map LeanQbe.T.Fn.name)
    (houts : P.abi.outs = #[])
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : qbe3PackSlotLen bs P.abi.scratch 0 + qbe3PackSlotLen bs P.abi.scratch 1 +
            qbe3PackSlotLen bs P.abi.scratch 2 ≤ qbe3MaxBytes)
    (hpack : qbe3PackBufs bs P.abi.scratch = (b0, b1, b2))
    (hwp : Qbe3WpSingleton wMod wrapNm b0 b1 b2)
    (hrc : (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp).1 = rc) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  subst hwMod
  have hwp' : let p := qbe3PackBufs bs P.abi.scratch
      Qbe3WpSingleton (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 := by simpa [hpack] using hwp
  have hrc' : let p := qbe3PackBufs bs P.abi.scratch
      (evalQbe3Wp (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 hwp').1 = rc := by
    dsimp only; revert hwp'; rw [hpack]; intro _; exact hrc
  exact nativeProc_returns_of_detFloatMod_wrapped_noOut hext hfresh houts h3 hdom
    (qbe3PackBufs_fit_of_lens bs P.abi.scratch hfit) hwp' hrc'

/-- Canonical-`wMod` + explicit-buffer wrapper around
`nativeProc_returns_of_detFloatMod_wrapped_out1`. -/
public theorem nativeProc_returns_of_detFloatMod_wrapped_out1_canon {P : NativeProc}
    {wMod : LeanQbe.T.Module} {wrapNm : LeanQbe.T.Sym} {bs : Array SizedBytes}
    {b0 b1 b2 : ByteArray} {outLen w : Nat} {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hwMod : qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList = wMod)
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map LeanQbe.T.Fn.name)
    (houts : P.abi.outs = #[(0, outLen)])
    (hscr0 : P.abi.scratch[0]? = some w)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : qbe3PackSlotLen bs P.abi.scratch 0 + qbe3PackSlotLen bs P.abi.scratch 1 +
            qbe3PackSlotLen bs P.abi.scratch 2 ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hpack : qbe3PackBufs bs P.abi.scratch = (b0, b1, b2))
    (hwp : Qbe3WpSingleton wMod wrapNm b0 b1 b2)
    (hrc : (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp).1 = rc)
    (hbuf : qbe3OutBuf (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp) bs.size =
      paddedByteArray pfxLen pfxNat w)
    (hrem : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  subst hwMod
  have hwp' : let p := qbe3PackBufs bs P.abi.scratch
      Qbe3WpSingleton (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 := by simpa [hpack] using hwp
  have hrc' : let p := qbe3PackBufs bs P.abi.scratch
      (evalQbe3Wp (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 hwp').1 = rc := by
    dsimp only; revert hwp'; rw [hpack]; intro _; exact hrc
  have hbuf' : let p := qbe3PackBufs bs P.abi.scratch
      qbe3OutBuf (evalQbe3Wp (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size
        P.abi.args.toList) wrapNm p.1 p.2.1 p.2.2 hwp') bs.size =
        paddedByteArray pfxLen pfxNat w := by
    dsimp only; clear hrc'; revert hwp'; rw [hpack]; intro _; exact hbuf
  exact nativeProc_returns_of_detFloatMod_wrapped_out1 hext hfresh houts hscr0 h3 hdom
    (qbe3PackBufs_fit_of_lens bs P.abi.scratch hfit) hle hwp' hrc' hbuf' hrem

/-- Canonical-`wMod` + explicit-buffer wrapper around
`nativeProc_returns_of_detFloatMod_wrapped_out1_zero`. -/
public theorem nativeProc_returns_of_detFloatMod_wrapped_out1_zero_canon {P : NativeProc}
    {wMod : LeanQbe.T.Module} {wrapNm : LeanQbe.T.Sym} {bs : Array SizedBytes}
    {b0 b1 b2 : ByteArray} {outLen w : Nat} {rc : UInt64} {outNat : Nat}
    (hwMod : qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList = wMod)
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map LeanQbe.T.Fn.name)
    (houts : P.abi.outs = #[(0, outLen)])
    (hscr0 : P.abi.scratch[0]? = some w)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : qbe3PackSlotLen bs P.abi.scratch 0 + qbe3PackSlotLen bs P.abi.scratch 1 +
            qbe3PackSlotLen bs P.abi.scratch 2 ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hpack : qbe3PackBufs bs P.abi.scratch = (b0, b1, b2))
    (hwp : Qbe3WpSingleton wMod wrapNm b0 b1 b2)
    (hrc : (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp).1 = rc)
    (hbuf : qbe3OutBuf (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp) bs.size = zeroByteArray w)
    (hrem : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  subst hwMod
  have hwp' : let p := qbe3PackBufs bs P.abi.scratch
      Qbe3WpSingleton (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 := by simpa [hpack] using hwp
  have hrc' : let p := qbe3PackBufs bs P.abi.scratch
      (evalQbe3Wp (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size P.abi.args.toList)
        wrapNm p.1 p.2.1 p.2.2 hwp').1 = rc := by
    dsimp only; revert hwp'; rw [hpack]; intro _; exact hrc
  have hbuf' : let p := qbe3PackBufs bs P.abi.scratch
      qbe3OutBuf (evalQbe3Wp (qbe3WrapMod (detFloatMod P.unit.mod) wrapNm P.fn bs.size
        P.abi.args.toList) wrapNm p.1 p.2.1 p.2.2 hwp') bs.size = zeroByteArray w := by
    dsimp only; clear hrc'; revert hwp'; rw [hpack]; intro _; exact hbuf
  exact nativeProc_returns_of_detFloatMod_wrapped_out1_zero hext hfresh houts hscr0 h3 hdom
    (qbe3PackBufs_fit_of_lens bs P.abi.scratch hfit) hle hwp' hrc' hbuf' hrem

/-- Minimal 1-instruction QBE function (`ret 42`) for `detectVerifiedKernelMode` Mode-V probe. -/
@[expose] public def qbe3ProbeFn : LeanQbe.T.Fn :=
  ⟨"qbe3_probe", qbe3Sig, [.bits 64], fun _ _ _ => .ret (.imm 42#64, ())⟩

/-- Minimal 1-function QBE module used by `detectVerifiedKernelMode` to probe `evalQbe3Wp`. -/
@[expose] public def qbe3ProbeMod : LeanQbe.T.Module where
  fns := [qbe3ProbeFn]
  externs := []
  exits := []

/-- `Qbe3WpSingleton` certificate for `qbe3ProbeMod` (`<= std3`, zero axioms). -/
public theorem qbe3ProbeMod_singleton :
    Qbe3WpSingleton qbe3ProbeMod "qbe3_probe" ByteArray.empty ByteArray.empty ByteArray.empty := by
  refine ⟨(42, ByteArray.empty, ByteArray.empty, ByteArray.empty), rfl, rfl, by decide,
    (fun _ _ _ _ _ _ _ => False), qbe3ProbeFn.body, ?_, List.mem_singleton_self _, ?_⟩
  · refine ⟨List.Pairwise.cons (fun _ h => nomatch h) .nil, fun pre fn post hsplit => ?_⟩
    cases pre with
    | nil =>
      cases hsplit
      exact ⟨fun _ _ _ _ _ _ => .ret (.cons (.imm _) .nil), by trivial,
        fun _ _ _ _ h => False.elim h⟩
    | cons _ pre' => cases pre' <;> cases hsplit
  · refine ⟨(42, ByteArray.empty, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    simp only [qbe3ReadOut, vals, Arg.val, ByteArray.size_empty, mem_loadBytes_def]
    rfl

public section
/-- Attribute registering a `unit.mod.opsDet = true` proof for `O(1)` lookup in `Qbe3WpElab`. -/
syntax (name := qbeOpsDetAttr) "qbe_ops_det" (ppSpace ident)? : attr
/-- Attribute registering a `unit.mod.noStackAlloc = true` proof for `O(1)` lookup in
`Qbe3WpElab`'s `detFloatMod` path. -/
syntax (name := qbeNoStackAllocAttr) "qbe_no_stack_alloc" (ppSpace ident)? : attr
/-- Attribute registering a pre-defined `detFloatMod unit.mod` constant for `O(1)` imported
JIT code-cache hits in `Qbe3WpElab`. -/
syntax (name := qbeDetFloatModAttr) "qbe_det_float_mod" (ppSpace ident)? : attr
end

#assert_std3 qbeUnit_opsDet_of_exprOpsDet
#assert_std3 qbeUnit_opsDet_of_flatFns
#assert_std3 qbe3AllNameNe
#assert_std3 qbe3_fresh_of_all_ne
#assert_std3 qbe3PackSlotLen
#assert_std3 qbe3PackSlot_size
#assert_std3 qbe3PackBufs_fit_of_lens
#assert_std3 qbe3PackBufs_0_0
#assert_std3 qbe3PackBufs_0_1
#assert_std3 qbe3PackBufs_0_2
#assert_std3 qbe3PackBufs_0_3
#assert_std3 qbe3PackBufs_1_0
#assert_std3 qbe3PackBufs_1_1
#assert_std3 qbe3PackBufs_1_2
#assert_std3 qbe3PackBufs_2_0
#assert_std3 qbe3PackBufs_2_1
#assert_std3 qbe3PackBufs_3_0
#assert_std3 qbe3WpSingleton_of_in2Scr1_canon
#assert_std3 qbe3WpSingleton_of_in1Scr2_canon
#assert_std3 qbe3WpSingleton_of_in3Scr0_canon
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut_canon
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_canon
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero_canon
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in1Scr2_canon
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in3Scr0_canon
#assert_std3 qbe3WpSingleton_of_wrapped_canon
#assert_std3 nativeProc_returns_of_evalQbe3Wp_wrapped_noOut_canon
#assert_std3 nativeProc_returns_of_evalQbe3Wp_wrapped_out1_canon
#assert_std3 nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero_canon
#assert_std3 qbe3WpSingleton_detFloatMod_in2Scr1_canon
#assert_std3 qbe3WpSingleton_detFloatMod_in1Scr2_canon
#assert_std3 qbe3WpSingleton_detFloatMod_in3Scr0_canon
#assert_std3 nativeProc_returns_of_detFloatMod_in2Scr1_noOut_canon
#assert_std3 nativeProc_returns_of_detFloatMod_in2Scr1_out1_canon
#assert_std3 nativeProc_returns_of_detFloatMod_in2Scr1_out1_zero_canon
#assert_std3 nativeProc_returns_of_detFloatMod_in1Scr2_canon
#assert_std3 nativeProc_returns_of_detFloatMod_in3Scr0_canon
#assert_std3 qbe3WpSingleton_detFloatMod_wrapped_canon
#assert_std3 nativeProc_returns_of_detFloatMod_wrapped_noOut_canon
#assert_std3 nativeProc_returns_of_detFloatMod_wrapped_out1_canon
#assert_std3 nativeProc_returns_of_detFloatMod_wrapped_out1_zero_canon
#assert_std3 qbe3ProbeMod_singleton

/-! ## 2. `MetaM` Zero-Axiom `evalQbe3Wp` Proof-Term Builder -/

public meta section

open Lean Meta Elab

/-- Explicit attestation kernel mode (`""`/`"auto"`, `"verified"`, or `"upstream"`). -/
register_option leanqbe.attest.mode : String := {
  defValue := ""
  descr := "Attestation kernel mode for LeanQbe.Attest (auto, verified, or upstream)"
}

private initialize gVerifiedKernelAuto : IO.Ref (Option Bool) ← IO.mkRef none

/-- Detect whether `LeanQbe.Attest` runs in zero-axiom verified-kernel (`evalQbe3Wp` PHOAS JIT)
mode (`true`) or upstream pinned-observation mode (`false`). Both `LEANQBE_KERNEL_MODE` and
`leanqbe.attest.mode` are validated against `{"", "auto", "verified", "upstream"}` (fail-closed on
invalid values), and `LEANQBE_KERNEL_MODE=verified` cannot be downgraded by in-file
`leanqbe.attest.mode` (`upstream` throws; `auto` stays verified). Otherwise falls back to a cached
1-shot `Kernel.whnf` probe on `qbe3ProbeMod` when `LK_PHOAS_JIT_SO` is non-empty. -/
def detectVerifiedKernelMode : MetaM Bool := do
  let optMode := (leanqbe.attest.mode.get (← getOptions)).trimAscii.toString
  let envMode := ((← IO.getEnv "LEANQBE_KERNEL_MODE").getD "").trimAscii.toString
  let valid (s : String) : Bool := s.isEmpty || s == "auto" || s == "verified" || s == "upstream"
  unless valid envMode do
    throwError "attest: invalid LEANQBE_KERNEL_MODE `{envMode}` \
      (expected `verified`, `upstream`, or `auto`)"
  unless valid optMode do
    throwError "attest: invalid leanqbe.attest.mode `{optMode}` \
      (expected `verified`, `upstream`, or `auto`)"
  if envMode == "verified" then
    if optMode == "upstream" then
      throwError "attest: leanqbe.attest.mode=`upstream` cannot downgrade \
        LEANQBE_KERNEL_MODE=`verified`"
    return true
  let raw := if !optMode.isEmpty then optMode else envMode
  match raw with
  | "verified" => return true
  | "upstream" => return false
  | _ =>
    if let some cached ← gVerifiedKernelAuto.get then return cached
    let so := ((← IO.getEnv "LK_PHOAS_JIT_SO").getD "").trimAscii.toString
    if so.isEmpty then
      gVerifiedKernelAuto.set (some false)
      return false
    let env := (← getEnv).setExporting false
    unless env.contains ``qbe3ProbeMod && env.contains ``qbe3ProbeMod_singleton do
      return false
    let probeE := mkApp6 (mkConst ``evalQbe3Wp)
      (mkConst ``qbe3ProbeMod) (mkStrLit "qbe3_probe")
      (mkConst ``ByteArray.empty) (mkConst ``ByteArray.empty) (mkConst ``ByteArray.empty)
      (mkConst ``qbe3ProbeMod_singleton)
    let ok := match Kernel.whnf env {} probeE with
      | .ok r => r.consumeMData.getAppFn.isConstOf ``Prod.mk
      | .error _ => false
    gVerifiedKernelAuto.set (some ok)
    return ok

/-- Entry in the untrusted `@[qbe_ops_det]` discovery registry. -/
structure QbeOpsDetEntry where
  unitConst : Name
  thmConst : Name
  deriving BEq, Repr, Inhabited

/-- Persistent registry of `@[qbe_ops_det]` theorems (`unit.mod.opsDet = true`). -/
initialize qbeOpsDetExt :
    SimplePersistentEnvExtension QbeOpsDetEntry (Array QbeOpsDetEntry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanQbe.T.Native.qbeOpsDetExt
    addEntryFn := fun arr e => arr.push e
    addImportedFn := fun xss => xss.foldl (init := #[]) (· ++ ·)
  }

/-- Look up a registered `unit.mod.opsDet = true` theorem for `unitConst` (newest first). -/
def findQbeOpsDet? (env : Environment) (unitConst : Name) : Option Name :=
  if unitConst == .anonymous then none
  else (qbeOpsDetExt.getState env).reverse.findSome? fun e =>
    if e.unitConst == unitConst then some e.thmConst else none

initialize registerBuiltinAttribute {
  ref := by exact decl_name%
  name := `qbeOpsDetAttr
  descr := "Register a `unit.mod.opsDet = true` proof for `Qbe3WpElab`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "qbe_ops_det: attribute must be global"
    let env ← getEnv
    let env' := env.setExporting false
    let some ci := env'.find? decl | throwError "qbe_ops_det: unknown `{decl}`"
    let explicitUnit ← if stx[1].isNone then pure none else
      some <$> Elab.realizeGlobalConstNoOverloadWithInfo stx[1][0]
    let inferredUnit : Option Name :=
      match ci.type.consumeMData.getAppFnArgs with
      | (``Eq, #[_, lhs, _]) =>
        match lhs.consumeMData.getAppFnArgs with
        | (``LeanQbe.T.Module.opsDet, #[m]) =>
          match m.consumeMData.getAppFnArgs with
          | (``QbeUnit.mod, #[u]) => unitConst? env u
          | _ => none
        | _ => none
      | _ => none
    let some uc := explicitUnit.orElse (fun _ => inferredUnit)
      | throwError "qbe_ops_det: cannot determine `QbeUnit` constant for `{decl}`"
    setEnv (qbeOpsDetExt.addEntry env { unitConst := uc, thmConst := decl })
}

/-- Persistent registry of `@[qbe_no_stack_alloc]` theorems (`unit.mod.noStackAlloc = true`). -/
initialize qbeNoStackAllocExt :
    SimplePersistentEnvExtension QbeOpsDetEntry (Array QbeOpsDetEntry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanQbe.T.Native.qbeNoStackAllocExt
    addEntryFn := fun arr e => arr.push e
    addImportedFn := fun xss => xss.foldl (init := #[]) (· ++ ·)
  }

/-- Look up a registered `unit.mod.noStackAlloc = true` theorem for `unitConst` (newest first). -/
def findQbeNoStackAlloc? (env : Environment) (unitConst : Name) : Option Name :=
  if unitConst == .anonymous then none
  else (qbeNoStackAllocExt.getState env).reverse.findSome? fun e =>
    if e.unitConst == unitConst then some e.thmConst else none

initialize registerBuiltinAttribute {
  ref := by exact decl_name%
  name := `qbeNoStackAllocAttr
  descr := "Register a `unit.mod.noStackAlloc = true` proof for `Qbe3WpElab`'s `detFloatMod` path"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "qbe_no_stack_alloc: attribute must be global"
    let env ← getEnv
    let env' := env.setExporting false
    let some ci := env'.find? decl | throwError "qbe_no_stack_alloc: unknown `{decl}`"
    let explicitUnit ← if stx[1].isNone then pure none else
      some <$> Elab.realizeGlobalConstNoOverloadWithInfo stx[1][0]
    let inferredUnit : Option Name :=
      match ci.type.consumeMData.getAppFnArgs with
      | (``Eq, #[_, lhs, _]) =>
        match lhs.consumeMData.getAppFnArgs with
        | (``LeanQbe.T.Module.noStackAlloc, #[m]) =>
          match m.consumeMData.getAppFnArgs with
          | (``QbeUnit.mod, #[u]) => unitConst? env u
          | _ => none
        | _ => none
      | _ => none
    let some uc := explicitUnit.orElse (fun _ => inferredUnit)
      | throwError "qbe_no_stack_alloc: cannot determine `QbeUnit` constant for `{decl}`"
    setEnv (qbeNoStackAllocExt.addEntry env { unitConst := uc, thmConst := decl })
}

/-- Persistent registry of `@[qbe_det_float_mod]` constants (`detFloatMod unit.mod`). -/
initialize qbeDetFloatModExt :
    SimplePersistentEnvExtension QbeOpsDetEntry (Array QbeOpsDetEntry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanQbe.T.Native.qbeDetFloatModExt
    addEntryFn := fun arr e => arr.push e
    addImportedFn := fun xss => xss.foldl (init := #[]) (· ++ ·)
  }

/-- Look up a registered `detFloatMod unit.mod` constant for `unitConst` (newest first). -/
def findQbeDetFloatMod? (env : Environment) (unitConst : Name) : Option Name :=
  if unitConst == .anonymous then none
  else (qbeDetFloatModExt.getState env).reverse.findSome? fun e =>
    if e.unitConst == unitConst then some e.thmConst else none

initialize registerBuiltinAttribute {
  ref := by exact decl_name%
  name := `qbeDetFloatModAttr
  descr := "Register a pre-defined `detFloatMod unit.mod` constant for `Qbe3WpElab`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "qbe_det_float_mod: attribute must be global"
    let env ← getEnv
    let env' := env.setExporting false
    let some ci := env'.find? decl | throwError "qbe_det_float_mod: unknown `{decl}`"
    let explicitUnit ← if stx[1].isNone then pure none else
      some <$> Elab.realizeGlobalConstNoOverloadWithInfo stx[1][0]
    let inferredUnit : Option Name :=
      match ci.value? with
      | some val =>
        match val.consumeMData.getAppFnArgs with
        | (``detFloatMod, #[m]) =>
          match m.consumeMData.getAppFnArgs with
          | (``QbeUnit.mod, #[u]) => unitConst? env u
          | _ => none
        | _ => none
      | none => none
    let some uc := explicitUnit.orElse (fun _ => inferredUnit)
      | throwError "qbe_det_float_mod: cannot determine `QbeUnit` constant for `{decl}`"
    setEnv (qbeDetFloatModExt.addEntry env { unitConst := uc, thmConst := decl })
}

private inductive Qbe3CallShape where
  | directIn2Scr1 (w : Nat) (outLen? : Option Nat)
  | directIn1Scr2 (w0 w1 : Nat)
  | directIn3Scr0
  | wrapped (outInfo? : Option (Nat × Nat))
  deriving Repr

/-- Hoisted per-batch proof artifacts shared across all inputs of a `runExecBatch` call. -/
structure Qbe3BatchPrep where
  proc : Lean.Expr
  unitCanon : Lean.Expr
  callModConst : Lean.Expr
  fn : String
  abi : NativeAbi
  numIns : Nat
  hext : Lean.Expr
  hdet : Lean.Expr
  useDetFloat : Bool := false
  private shape : Qbe3CallShape
  wrapNm : String := ""
  hfresh? : Option Lean.Expr := none

private def isIn2Scr1Args (args : Array NativeArg) : Bool :=
  args == #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]

private def isIn1Scr2Args (args : Array NativeArg) : Bool :=
  args == #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]

private def isIn3Scr0Args (args : Array NativeArg) : Bool :=
  args == #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]

private def classifyQbe3Shape (abi : NativeAbi) (numIns : Nat) : MetaM Qbe3CallShape := do
  if numIns + abi.scratch.size > 3 then
    throwError "attest: procedure uses {numIns} inputs + {abi.scratch.size} scratch (> 3 buffers)"
  if abi.outs.size > 1 then
    throwError "attest: procedure has {abi.outs.size} output slices (> 1 not supported by Qbe3Wp)"
  let outLen? : Option Nat ← match abi.outs[0]? with
    | none => pure none
    | some (0, len) => pure (some len)
    | some (j, _) =>
      throwError "attest: output slice on scratch[{j}] (only scratch[0] supported by Qbe3Wp)"
  if numIns == 2 && abi.scratch.size == 1 && isIn2Scr1Args abi.args then
    return .directIn2Scr1 abi.scratch[0]! outLen?
  if numIns == 1 && abi.scratch.size == 2 && outLen?.isNone && isIn1Scr2Args abi.args then
    return .directIn1Scr2 abi.scratch[0]! abi.scratch[1]!
  if numIns == 3 && abi.scratch.isEmpty && outLen?.isNone && isIn3Scr0Args abi.args then
    return .directIn3Scr0
  match outLen? with
  | none => return .wrapped none
  | some ol =>
    let some w := abi.scratch[0]? | throwError "attest: output slice on empty scratch"
    return .wrapped (some (ol, w))

/-- Follow `QbeUnit` definitions (without unfolding field 0 `Module`) to recover a monomorphic
`Module` constant name when `unitE` is defined as `QbeUnit.mk modConst _ _`. -/
private partial def extractModConst? (env : Environment) (unitE : Lean.Expr) :
    Option Lean.Expr :=
  let e := unitE.consumeMData.headBeta
  match e with
  | .const c [] =>
    match env.find? c with
    | some (.defnInfo v) => extractModConst? env v.value
    | _ => none
  | _ =>
    match e.getAppFnArgs with
    | (``QbeUnit.mk, #[m, _, _]) =>
      match m.consumeMData with
      | .const mc [] => some (mkConst mc)
      | _ => none
    | _ => none

private def findLocalModConst? (env : Environment) (modVal : Lean.Expr) : Option Name :=
  env.constants.map₂.foldl (init := none) fun acc nm ci =>
    match acc with
    | some _ => acc
    | none =>
      match ci with
      | .defnInfo v =>
        if v.levelParams.isEmpty && v.safety == .safe && v.hints != .opaque &&
            v.value == modVal then some nm else none
      | _ => none

/-- Recover a monomorphic `Module` constant from a registered `@[qbe_ops_det]` or
`@[qbe_no_stack_alloc]` theorem type, when present. -/
private def extractModConstFromOpsDet? (env : Environment) (uc : Name) : Option Lean.Expr :=
  let fromThm (thm? : Option Name) (predConst : Name) : Option Lean.Expr := do
    let thm ← thm?
    let ci ← env.find? thm
    match ci.type.consumeMData.getAppFnArgs with
    | (``Eq, #[_, lhs, _]) =>
      match lhs.consumeMData.getAppFnArgs with
      | (c, #[m]) =>
        if c == predConst then
          match m.consumeMData with
          | .const mc [] => some (mkConst mc)
          | _ => none
        else none
      | _ => none
    | _ => none
  (fromThm (findQbeOpsDet? env uc) ``LeanQbe.T.Module.opsDet).orElse fun _ =>
    fromThm (findQbeNoStackAlloc? env uc) ``LeanQbe.T.Module.noStackAlloc

/-- Ensure `modVal : Module` is represented by a monomorphic `Expr.const c []` so the in-kernel
`evalQbe3Wp` PHOAS JIT bridge receives a constant name (reusing any matching local `def` or
creating a transparent safe local `def` only when needed). -/
private def ensureModConst (modVal : Lean.Expr) : MetaM Lean.Expr := do
  match modVal.consumeMData with
  | .const c [] => return mkConst c
  | _ =>
    if let some nm := findLocalModConst? (← getEnv) modVal then
      return mkConst nm
    let nm ← mkAuxDeclName `_qbe3_mod
    addDecl (.defnDecl {
      name := nm, levelParams := [], type := mkConst ``LeanQbe.T.Module,
      value := modVal, hints := .abbrev, safety := .safe })
    return mkConst nm

private def ensureLocalThm (ty val : Lean.Expr) (pfx : Name) : MetaM Lean.Expr := do
  let env := (← getEnv).setExporting false
  let pfxStr := pfx.toString
  let existing? := env.constants.map₂.foldl (init := none) fun acc nm ci =>
    match acc with
    | some _ => acc
    | none =>
      match ci with
      | .thmInfo v =>
        if v.levelParams.isEmpty && (nm.toString.splitOn pfxStr).length > 1 &&
            v.type == ty && v.value == val then
          some nm
        else none
      | _ => none
  if let some nm := existing? then return mkConst nm
  let nm ← mkAuxDeclName pfx
  addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := val })
  return mkConst nm

private def tryResolveOpsDetProof (env : Environment)
    (chkS : Lean.Expr → Lean.Expr → MetaM Unit) (unit modE : Lean.Expr) (uc : Name) :
    MetaM (Option Lean.Expr) := do
  let expTy ← mkEq (mkApp (mkConst ``LeanQbe.T.Module.opsDet) modE) (mkConst ``Bool.true)
  if let some thm := findQbeOpsDet? env uc then
    let c := mkConst thm
    chkS c expTy
    return some c
  -- Skip expensive `exprOpsDet` walk when the unit is explicitly registered for `detFloatMod`.
  if (findQbeNoStackAlloc? env uc).isSome || (findQbeDetFloatMod? env uc).isSome then
    return none
  if (← kWhnf env (mkApp (mkConst ``LeanQbe.T.Module.exprOpsDet) modE)).isConstOf ``Bool.true then
    let val := mkApp2 (mkConst ``qbeUnit_opsDet_of_exprOpsDet) unit
      (← mkEqRefl (mkConst ``Bool.true))
    let uTy ← mkEq (mkApp (mkConst ``LeanQbe.T.Module.opsDet) (mkApp (mkConst ``QbeUnit.mod) unit))
      (mkConst ``Bool.true)
    return some (← ensureLocalThm uTy val `_qbe3_opsDet)
  return none

private def resolveNoStackAllocProof (env : Environment)
    (chkS : Lean.Expr → Lean.Expr → MetaM Unit) (unit modE : Lean.Expr) (uc : Name) :
    MetaM Lean.Expr := do
  let expTy ← mkEq (mkApp (mkConst ``LeanQbe.T.Module.noStackAlloc) modE) (mkConst ``Bool.true)
  if let some thm := findQbeNoStackAlloc? env uc then
    let c := mkConst thm
    chkS c expTy
    return c
  kBoolTrue env "module uses `stackalloc` (`noStackAlloc` required for `detFloatMod`)"
    (mkApp (mkConst ``moduleExprNoStackAlloc) modE)
  let val := mkApp2 (mkConst ``qbeUnit_noStackAlloc_of_exprNoStackAlloc) unit
    (← mkEqRefl (mkConst ``Bool.true))
  let uTy ← mkEq (mkApp (mkConst ``LeanQbe.T.Module.noStackAlloc)
    (mkApp (mkConst ``QbeUnit.mod) unit)) (mkConst ``Bool.true)
  ensureLocalThm uTy val `_qbe3_noStackAlloc

private def mkFreshWrapName (env : Environment) (modE : Lean.Expr) :
    MetaM (String × Lean.Expr) := do
  let mut idx := 0
  while idx < 16 do
    let nm := if idx == 0 then "__qbe3_wrap" else s!"__qbe3_wrap_{idx}"
    let allE := mkApp2 (mkConst ``qbe3AllNameNe) modE (mkStrLit nm)
    if (← kWhnf env allE).isConstOf ``Bool.true then
      let hfresh := mkApp3 (mkConst ``qbe3_fresh_of_all_ne) modE (mkStrLit nm)
        (← mkEqRefl (mkConst ``Bool.true))
      return (nm, hfresh)
    idx := idx + 1
  throwError "attest: failed to pick fresh Qbe3Wp wrapper name"

private def mkDecideLeProof (a b : Lean.Expr) : MetaM Lean.Expr := do
  return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b (← mkEqRefl (mkConst ``Bool.true))

/-- Hoist per-unit/per-proc `Qbe3Wp` preparation once per `runExecBatch`. Uses `opsDet` directly
for integer modules and falls back to `detFloatMod` for floating-point/SIMD `noStackAlloc` modules.
May register one transparent safe `Module` helper `def` when `qbe3WrapMod`, uncached `detFloatMod`,
or an anonymous `QbeUnit` is used. -/
def prepareQbe3Batch (chkS : Lean.Expr → Lean.Expr → MetaM Unit) (proc unit modE : Lean.Expr)
    (uc : Name) (fn : String) (abi : NativeAbi) (numIns : Nat) : MetaM Qbe3BatchPrep := do
  let env := (← getEnv).setExporting false
  let eqDef x y := Kernel.isDefEq env {} x y matches .ok true
  let unitCanon := if uc != .anonymous && eqDef (mkConst uc) unit then mkConst uc else unit
  let rawMod := if unitCanon == unit then modE else mkApp (mkConst ``QbeUnit.mod) unitCanon
  let baseMod :=
    match (extractModConst? env unitCanon).orElse (fun _ => extractModConstFromOpsDet? env uc) with
    | some mc => if eqDef mc rawMod then mc else rawMod
    | none => rawMod
  let hext ← kExternsEmpty env baseMod
  let (useDetFloat, hdet, targetMod) ←
    match ← tryResolveOpsDetProof env chkS unitCanon baseMod uc with
    | some hOps => pure (false, hOps, baseMod)
    | none =>
      let hno ← resolveNoStackAllocProof env chkS unitCanon baseMod uc
      let detApp := mkApp (mkConst ``detFloatMod) baseMod
      let detMod ← match findQbeDetFloatMod? env uc with
        | some dc =>
          let dcE := mkConst dc
          chkS dcE (mkConst ``LeanQbe.T.Module)
          pure (if eqDef dcE detApp then dcE else detApp)
        | none => pure detApp
      pure (true, hno, detMod)
  let shape ← classifyQbe3Shape abi numIns
  match shape with
  | .wrapped _ =>
    let (wrapNm, hfresh) ← mkFreshWrapName env baseMod
    let argsListE := mkApp2 (mkConst ``Array.toList [Level.zero]) (mkConst ``NativeArg)
      (mkApp (mkConst ``NativeAbi.args) (mkApp (mkConst ``NativeProc.abi) proc))
    let wModVal := mkApp5 (mkConst ``qbe3WrapMod) targetMod (mkStrLit wrapNm) (mkStrLit fn)
      (mkRawNatLit numIns) argsListE
    let callModConst ← ensureModConst wModVal
    return { proc, unitCanon, callModConst, fn, abi, numIns, hext, hdet, useDetFloat, shape,
             wrapNm, hfresh? := some hfresh }
  | _ =>
    let callModConst ← ensureModConst targetMod
    return { proc, unitCanon, callModConst, fn, abi, numIns, hext, hdet, useDetFloat, shape }

private def mkSbExpr (b : ByteArray) : Lean.Expr :=
  mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit b.size) (mkRawNatLit (encodeByteArray b))

private def mkPackedSlotExpr (inputs : Array ByteArray) (scratch : ScratchSpec) (k : Nat) :
    Lean.Expr :=
  if h : k < inputs.size then
    mkApp (mkConst ``SizedBytes.toByteArray) (mkSbExpr inputs[k])
  else match scratch[k - inputs.size]? with
    | some sz => mkApp (mkConst ``zeroByteArray) (mkRawNatLit sz)
    | none => mkConst ``ByteArray.empty

private def stripTrailingZeros (ba : ByteArray) : Nat := Id.run do
  let mut i := ba.size
  while i > 0 do
    if ba.get! (i - 1) != 0 then
      return i
    i := i - 1
  return 0

private def kDecodeByteArrayExpr (env : Environment) (e : Lean.Expr) : MetaM ByteArray := do
  let listE := mkApp2 (mkConst ``Array.toList [Level.zero]) (mkConst ``UInt8)
    (mkApp (mkConst ``ByteArray.data) e)
  let elems ← kListElems env listE
  let mut out := ByteArray.emptyWithCapacity elems.size
  for bE in elems do
    let n ← kNatLit env (mkApp (mkConst ``UInt8.toNat) bE)
    out := out.push n.toUInt8
  return out

private def extractProd4 (env : Environment) (e : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (``Prod.mk, #[_, _, a, rest1]) := (← kWhnf env e).getAppFnArgs
    | throwError "attest: evalQbe3Wp did not reduce to a 4-tuple (1)"
  let (``Prod.mk, #[_, _, b, rest2]) := (← kWhnf env rest1).getAppFnArgs
    | throwError "attest: evalQbe3Wp did not reduce to a 4-tuple (2)"
  let (``Prod.mk, #[_, _, c, d]) := (← kWhnf env rest2).getAppFnArgs
    | throwError "attest: evalQbe3Wp did not reduce to a 4-tuple (3)"
  return (a, b, c, d)

private def decodeOutBuf (env : Environment) (bufE : Lean.Expr) (outLen w : Nat) :
    MetaM (ByteArray × Option (Nat × Nat)) := do
  match bufE.consumeMData.getAppFnArgs with
  | (``zeroByteArray, #[_]) =>
    return (ByteArray.mk (Array.replicate outLen 0), none)
  | (``paddedByteArray, #[pfxLenE, pfxNatE, _]) =>
    let pfxLen ← kNatLit env pfxLenE
    let pfxNat ← kNatLit env pfxNatE
    let outBA := (paddedByteArray pfxLen pfxNat w).extract 0 outLen
    return (outBA, some (pfxLen, pfxNat))
  | _ =>
    let ba ← kDecodeByteArrayExpr env bufE
    let nz := stripTrailingZeros ba
    if nz == 0 then
      return (ByteArray.mk (Array.replicate outLen 0), none)
    else
      let pfxNat := encodeByteArray (ba.extract 0 nz)
      let outBA := (paddedByteArray nz pfxNat w).extract 0 outLen
      return (outBA, some (nz, pfxNat))

private def mkNatAdd (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Nat.add) a b

private def mkSlotLenSum (bsE scratchE : Lean.Expr) : Lean.Expr :=
  let s (k : Nat) := mkApp3 (mkConst ``qbe3PackSlotLen) bsE scratchE (mkRawNatLit k)
  mkNatAdd (mkNatAdd (s 0) (s 1)) (s 2)

private def mkPackBufsProof (sbEs : Array Lean.Expr) (scratch : ScratchSpec) :
    MetaM Lean.Expr := do
  let wEs := scratch.map mkRawNatLit
  match sbEs.size, wEs.size with
  | 0, 0 => return mkConst ``qbe3PackBufs_0_0
  | 0, 1 => return mkApp (mkConst ``qbe3PackBufs_0_1) wEs[0]!
  | 0, 2 => return mkApp2 (mkConst ``qbe3PackBufs_0_2) wEs[0]! wEs[1]!
  | 0, 3 => return mkApp3 (mkConst ``qbe3PackBufs_0_3) wEs[0]! wEs[1]! wEs[2]!
  | 1, 0 => return mkApp (mkConst ``qbe3PackBufs_1_0) sbEs[0]!
  | 1, 1 => return mkApp2 (mkConst ``qbe3PackBufs_1_1) sbEs[0]! wEs[0]!
  | 1, 2 => return mkApp3 (mkConst ``qbe3PackBufs_1_2) sbEs[0]! wEs[0]! wEs[1]!
  | 2, 0 => return mkApp2 (mkConst ``qbe3PackBufs_2_0) sbEs[0]! sbEs[1]!
  | 2, 1 => return mkApp3 (mkConst ``qbe3PackBufs_2_1) sbEs[0]! sbEs[1]! wEs[0]!
  | 3, 0 => return mkApp3 (mkConst ``qbe3PackBufs_3_0) sbEs[0]! sbEs[1]! sbEs[2]!
  | n, m => throwError "attest: unsupported (inputs={n}, scratch={m}) buffer shape (> 3)"

private def mkOutsSpec1 (outLen : Nat) : Lean.Expr :=
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)
  mkApp2 (mkConst ``Array.mk [Level.zero]) pairTy
    (mkApp3 (mkConst ``List.cons [Level.zero]) pairTy
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)
        (mkRawNatLit 0) (mkRawNatLit outLen))
      (mkApp (mkConst ``List.nil [Level.zero]) pairTy))

private def mkOutsSpec0 : Lean.Expr :=
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)
  mkApp (mkConst ``Array.empty [Level.zero]) pairTy

/-- Execute one batch item through `evalQbe3Wp` (`Kernel.whnf`) and construct the zero-axiom
`NativeProc.post_of_returns proc insE obsE hRet` proof (`<= std3`, `0` minted axioms). -/
def runQbe3Item (prep : Qbe3BatchPrep) (inputs : Array ByteArray)
    (bsE insE hdom : Lean.Expr) (mech : ExecMechanism) : MetaM (ExecResult × Lean.Expr) := do
  let env := (← getEnv).setExporting false
  let maxE := mkConst ``qbe3MaxBytes
  let fnLit := mkStrLit prep.fn
  let sbEs := inputs.map mkSbExpr
  let hmodRefl ← mkEqRefl prep.callModConst
  let hfnRefl ← mkEqRefl fnLit
  let (callFnE, b0E, b1E, b2E, hwp, outInfo?) ← match prep.shape with
    | .directIn2Scr1 w outLen? =>
      let (sb0E, sb1E) := (sbEs[0]!, sbEs[1]!)
      let (b0E, b1E, b2E) := (mkApp (mkConst ``SizedBytes.toByteArray) sb0E,
        mkApp (mkConst ``SizedBytes.toByteArray) sb1E,
        mkApp (mkConst ``zeroByteArray) (mkRawNatLit w))
      let outsSpecE := match outLen? with | none => mkOutsSpec0 | some ol => mkOutsSpec1 ol
      let layAbi := mkApp (mkConst ``Qbe3Layout.abi)
        (mkApp2 (mkConst ``Qbe3Layout.in2Scr1) (mkRawNatLit w) outsSpecE)
      let habi ← mkEqRefl layAbi
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E)
        (mkApp (mkConst ``SizedBytes.len) sb1E)) (mkRawNatLit w)
      let hfit ← mkDecideLeProof sumE maxE
      let hwpC := if prep.useDetFloat then ``qbe3WpSingleton_detFloatMod_in2Scr1_canon
        else ``qbe3WpSingleton_of_in2Scr1_canon
      let hwp := mkAppN (mkConst hwpC)
        #[prep.proc, prep.callModConst, fnLit, mkRawNatLit w, outsSpecE, sb0E, sb1E,
          hmodRefl, hfnRefl, prep.hext, prep.hdet, habi, hdom, hfit]
      pure (fnLit, b0E, b1E, b2E, hwp, outLen?.map (·, w))
    | .directIn1Scr2 w0 w1 =>
      let sb0E := sbEs[0]!
      let (b0E, b1E, b2E) := (mkApp (mkConst ``SizedBytes.toByteArray) sb0E,
        mkApp (mkConst ``zeroByteArray) (mkRawNatLit w0),
        mkApp (mkConst ``zeroByteArray) (mkRawNatLit w1))
      let layAbi := mkApp (mkConst ``Qbe3Layout.abi)
        (mkApp2 (mkConst ``Qbe3Layout.in1Scr2) (mkRawNatLit w0) (mkRawNatLit w1))
      let habi ← mkEqRefl layAbi
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E) (mkRawNatLit w0))
        (mkRawNatLit w1)
      let hfit ← mkDecideLeProof sumE maxE
      let hwpC := if prep.useDetFloat then ``qbe3WpSingleton_detFloatMod_in1Scr2_canon
        else ``qbe3WpSingleton_of_in1Scr2_canon
      let hwp := mkAppN (mkConst hwpC)
        #[prep.proc, prep.callModConst, fnLit, mkRawNatLit w0, mkRawNatLit w1, sb0E,
          hmodRefl, hfnRefl, prep.hext, prep.hdet, habi, hdom, hfit]
      pure (fnLit, b0E, b1E, b2E, hwp, none)
    | .directIn3Scr0 =>
      let (sb0E, sb1E, sb2E) := (sbEs[0]!, sbEs[1]!, sbEs[2]!)
      let (b0E, b1E, b2E) := (mkApp (mkConst ``SizedBytes.toByteArray) sb0E,
        mkApp (mkConst ``SizedBytes.toByteArray) sb1E,
        mkApp (mkConst ``SizedBytes.toByteArray) sb2E)
      let habi ← mkEqRefl (mkApp (mkConst ``Qbe3Layout.abi) (mkConst ``Qbe3Layout.in3Scr0))
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E)
        (mkApp (mkConst ``SizedBytes.len) sb1E)) (mkApp (mkConst ``SizedBytes.len) sb2E)
      let hfit ← mkDecideLeProof sumE maxE
      let hwpC := if prep.useDetFloat then ``qbe3WpSingleton_detFloatMod_in3Scr0_canon
        else ``qbe3WpSingleton_of_in3Scr0_canon
      let hwp := mkAppN (mkConst hwpC)
        #[prep.proc, prep.callModConst, fnLit, sb0E, sb1E, sb2E,
          hmodRefl, hfnRefl, prep.hext, prep.hdet, habi, hdom, hfit]
      pure (fnLit, b0E, b1E, b2E, hwp, none)
    | .wrapped outInfo? =>
      let some hfresh := prep.hfresh? | throwError "attest: missing hfresh"
      let wrapLit := mkStrLit prep.wrapNm
      let (b0E, b1E, b2E) := (mkPackedSlotExpr inputs prep.abi.scratch 0,
        mkPackedSlotExpr inputs prep.abi.scratch 1, mkPackedSlotExpr inputs prep.abi.scratch 2)
      let scratchE := mkApp (mkConst ``NativeAbi.scratch)
        (mkApp (mkConst ``NativeProc.abi) prep.proc)
      let h3 ← mkDecideLeProof (mkNatAdd (mkApp2 (mkConst ``Array.size [Level.zero])
        (mkConst ``SizedBytes) bsE) (mkApp2 (mkConst ``Array.size [Level.zero]) (mkConst ``Nat)
        scratchE)) (mkRawNatLit 3)
      let hfit ← mkDecideLeProof (mkSlotLenSum bsE scratchE) maxE
      let hpack ← mkPackBufsProof sbEs prep.abi.scratch
      let hwpC := if prep.useDetFloat then ``qbe3WpSingleton_detFloatMod_wrapped_canon
        else ``qbe3WpSingleton_of_wrapped_canon
      let hwp := mkAppN (mkConst hwpC)
        #[prep.proc, prep.callModConst, wrapLit, bsE, b0E, b1E, b2E,
          hmodRefl, prep.hext, prep.hdet, hfresh, h3, hdom, hfit, hpack]
      pure (wrapLit, b0E, b1E, b2E, hwp, outInfo?)
  let evalE := mkApp6 (mkConst ``evalQbe3Wp) prep.callModConst callFnE b0E b1E b2E hwp
  let (rcRawE, b0OutE, b1OutE, b2OutE) ← extractProd4 env evalE
  let rcNat ← kNatLit env (mkApp (mkConst ``UInt64.toNat) rcRawE)
  let rc := rcNat.toUInt64
  let rcE := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit rcNat)
  let hrc ← mkEqRefl rcE
  let (outs, obsE, hRet) ← match prep.shape with
    | .directIn2Scr1 w none =>
      let obsE ← mkObsExpr rc #[]
      let (sb0E, sb1E) := (sbEs[0]!, sbEs[1]!)
      let layAbi := mkApp (mkConst ``Qbe3Layout.abi)
        (mkApp2 (mkConst ``Qbe3Layout.in2Scr1) (mkRawNatLit w) mkOutsSpec0)
      let habi ← mkEqRefl layAbi
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E)
        (mkApp (mkConst ``SizedBytes.len) sb1E)) (mkRawNatLit w)
      let hfit ← mkDecideLeProof sumE maxE
      let retC := if prep.useDetFloat then ``nativeProc_returns_of_detFloatMod_in2Scr1_noOut_canon
        else ``nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut_canon
      let hRet := mkAppN (mkConst retC)
        #[prep.proc, prep.callModConst, fnLit, mkRawNatLit w, sb0E, sb1E, rcE,
          hmodRefl, hfnRefl, prep.hext, habi, hdom, hfit, hwp, hrc]
      pure (#[], obsE, hRet)
    | .directIn2Scr1 w (some outLen) =>
      let (outBA, pfx?) ← decodeOutBuf env b2OutE outLen w
      let outNat := encodeByteArray outBA
      let outs := #[outBA]
      let obsE ← mkObsExpr rc outs
      let (sb0E, sb1E) := (sbEs[0]!, sbEs[1]!)
      let layAbi := mkApp (mkConst ``Qbe3Layout.abi)
        (mkApp2 (mkConst ``Qbe3Layout.in2Scr1) (mkRawNatLit w) (mkOutsSpec1 outLen))
      let habi ← mkEqRefl layAbi
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E)
        (mkApp (mkConst ``SizedBytes.len) sb1E)) (mkRawNatLit w)
      let hfit ← mkDecideLeProof sumE maxE
      let hle ← mkDecideLeProof (mkRawNatLit outLen) (mkRawNatLit w)
      let hRet ← match pfx? with
        | none =>
          let hb2 ← mkEqRefl (mkApp (mkConst ``zeroByteArray) (mkRawNatLit w))
          let hrem ← mkEqRefl (mkRawNatLit 0)
          let retC := if prep.useDetFloat then
              ``nativeProc_returns_of_detFloatMod_in2Scr1_out1_zero_canon
            else ``nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero_canon
          pure <| mkAppN (mkConst retC)
            #[prep.proc, prep.callModConst, fnLit, mkRawNatLit w, mkRawNatLit outLen,
              sb0E, sb1E, rcE, mkRawNatLit outNat,
              hmodRefl, hfnRefl, prep.hext, habi, hdom, hfit, hle, hwp, hrc, hb2, hrem]
        | some (pfxLen, pfxNat) =>
          let hb2 ← mkEqRefl (mkApp3 (mkConst ``paddedByteArray)
            (mkRawNatLit pfxLen) (mkRawNatLit pfxNat) (mkRawNatLit w))
          let remVal := outNat % (Nat.shiftLeft 1 (8 * outLen))
          let hrem ← mkEqRefl (mkRawNatLit remVal)
          let retC := if prep.useDetFloat then
              ``nativeProc_returns_of_detFloatMod_in2Scr1_out1_canon
            else ``nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_canon
          pure <| mkAppN (mkConst retC)
            #[prep.proc, prep.callModConst, fnLit, mkRawNatLit w, mkRawNatLit outLen,
              sb0E, sb1E, rcE, mkRawNatLit pfxLen, mkRawNatLit pfxNat, mkRawNatLit outNat,
              hmodRefl, hfnRefl, prep.hext, habi, hdom, hfit, hle, hwp, hrc, hb2, hrem]
      pure (outs, obsE, hRet)
    | .directIn1Scr2 w0 w1 =>
      let obsE ← mkObsExpr rc #[]
      let sb0E := sbEs[0]!
      let layAbi := mkApp (mkConst ``Qbe3Layout.abi)
        (mkApp2 (mkConst ``Qbe3Layout.in1Scr2) (mkRawNatLit w0) (mkRawNatLit w1))
      let habi ← mkEqRefl layAbi
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E) (mkRawNatLit w0))
        (mkRawNatLit w1)
      let hfit ← mkDecideLeProof sumE maxE
      let retC := if prep.useDetFloat then ``nativeProc_returns_of_detFloatMod_in1Scr2_canon
        else ``nativeProc_returns_of_evalQbe3Wp_in1Scr2_canon
      let hRet := mkAppN (mkConst retC)
        #[prep.proc, prep.callModConst, fnLit, mkRawNatLit w0, mkRawNatLit w1, sb0E, rcE,
          hmodRefl, hfnRefl, prep.hext, habi, hdom, hfit, hwp, hrc]
      pure (#[], obsE, hRet)
    | .directIn3Scr0 =>
      let obsE ← mkObsExpr rc #[]
      let (sb0E, sb1E, sb2E) := (sbEs[0]!, sbEs[1]!, sbEs[2]!)
      let habi ← mkEqRefl (mkApp (mkConst ``Qbe3Layout.abi) (mkConst ``Qbe3Layout.in3Scr0))
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E)
        (mkApp (mkConst ``SizedBytes.len) sb1E)) (mkApp (mkConst ``SizedBytes.len) sb2E)
      let hfit ← mkDecideLeProof sumE maxE
      let retC := if prep.useDetFloat then ``nativeProc_returns_of_detFloatMod_in3Scr0_canon
        else ``nativeProc_returns_of_evalQbe3Wp_in3Scr0_canon
      let hRet := mkAppN (mkConst retC)
        #[prep.proc, prep.callModConst, fnLit, sb0E, sb1E, sb2E, rcE,
          hmodRefl, hfnRefl, prep.hext, habi, hdom, hfit, hwp, hrc]
      pure (#[], obsE, hRet)
    | .wrapped _ =>
      let some hfresh := prep.hfresh? | throwError "attest: missing hfresh"
      let wrapLit := mkStrLit prep.wrapNm
      let scratchE := mkApp (mkConst ``NativeAbi.scratch)
        (mkApp (mkConst ``NativeProc.abi) prep.proc)
      let h3 ← mkDecideLeProof (mkNatAdd (mkApp2 (mkConst ``Array.size [Level.zero])
        (mkConst ``SizedBytes) bsE) (mkApp2 (mkConst ``Array.size [Level.zero]) (mkConst ``Nat)
        scratchE)) (mkRawNatLit 3)
      let hfit ← mkDecideLeProof (mkSlotLenSum bsE scratchE) maxE
      let hpack ← mkPackBufsProof sbEs prep.abi.scratch
      match outInfo? with
      | none =>
        let obsE ← mkObsExpr rc #[]
        let houts ← mkEqRefl mkOutsSpec0
        let retC := if prep.useDetFloat then
            ``nativeProc_returns_of_detFloatMod_wrapped_noOut_canon
          else ``nativeProc_returns_of_evalQbe3Wp_wrapped_noOut_canon
        let hRet := mkAppN (mkConst retC)
          #[prep.proc, prep.callModConst, wrapLit, bsE, b0E, b1E, b2E, rcE,
            hmodRefl, prep.hext, hfresh, houts, h3, hdom, hfit, hpack, hwp, hrc]
        pure (#[], obsE, hRet)
      | some (outLen, w) =>
        let outBufE := match prep.numIns with | 0 => b0OutE | 1 => b1OutE | _ => b2OutE
        let (outBA, pfx?) ← decodeOutBuf env outBufE outLen w
        let outNat := encodeByteArray outBA
        let outs := #[outBA]
        let obsE ← mkObsExpr rc outs
        let houts ← mkEqRefl (mkOutsSpec1 outLen)
        let hscr0 ← mkEqRefl (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat)
          (mkRawNatLit w))
        let hle ← mkDecideLeProof (mkRawNatLit outLen) (mkRawNatLit w)
        let hRet ← match pfx? with
          | none =>
            let hbuf ← mkEqRefl (mkApp (mkConst ``zeroByteArray) (mkRawNatLit w))
            let hrem ← mkEqRefl (mkRawNatLit 0)
            let retC := if prep.useDetFloat then
                ``nativeProc_returns_of_detFloatMod_wrapped_out1_zero_canon
              else ``nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero_canon
            pure <| mkAppN (mkConst retC)
              #[prep.proc, prep.callModConst, wrapLit, bsE, b0E, b1E, b2E,
                mkRawNatLit outLen, mkRawNatLit w, rcE, mkRawNatLit outNat,
                hmodRefl, prep.hext, hfresh, houts, hscr0, h3, hdom, hfit, hle,
                hpack, hwp, hrc, hbuf, hrem]
          | some (pfxLen, pfxNat) =>
            let hbuf ← mkEqRefl (mkApp3 (mkConst ``paddedByteArray)
              (mkRawNatLit pfxLen) (mkRawNatLit pfxNat) (mkRawNatLit w))
            let remVal := outNat % (Nat.shiftLeft 1 (8 * outLen))
            let hrem ← mkEqRefl (mkRawNatLit remVal)
            let retC := if prep.useDetFloat then
                ``nativeProc_returns_of_detFloatMod_wrapped_out1_canon
              else ``nativeProc_returns_of_evalQbe3Wp_wrapped_out1_canon
            pure <| mkAppN (mkConst retC)
              #[prep.proc, prep.callModConst, wrapLit, bsE, b0E, b1E, b2E,
                mkRawNatLit outLen, mkRawNatLit w, rcE,
                mkRawNatLit pfxLen, mkRawNatLit pfxNat, mkRawNatLit outNat,
                hmodRefl, prep.hext, hfresh, houts, hscr0, h3, hdom, hfit, hle,
                hpack, hwp, hrc, hbuf, hrem]
        pure (outs, obsE, hRet)
  let prf := mkApp4 (mkConst ``NativeProc.post_of_returns) prep.proc insE obsE hRet
  return ({ rc, outputs := outs, mechanism := mech }, prf)

private def decodeProbeSlice (env : Environment) (bufE : Lean.Expr) (off len : Nat) :
    MetaM ByteArray := do
  match bufE.consumeMData.getAppFnArgs with
  | (``zeroByteArray, #[_]) =>
    return ByteArray.mk (Array.replicate len 0)
  | (``paddedByteArray, #[pfxLenE, pfxNatE, wE]) =>
    let pfxLen ← kNatLit env pfxLenE
    let pfxNat ← kNatLit env pfxNatE
    let w ← kNatLit env wE
    return (paddedByteArray pfxLen pfxNat w).extract off (off + len)
  | _ =>
    let ba ← kDecodeByteArrayExpr env bufE
    return ba.extract off (off + len)

/-- Unattested `0`-axiom `probeExec` via in-kernel `evalQbe3Wp`: executes natively and slices
arbitrary `(scratchIdx, byteOff, byteLen)` ranges directly from the returned 3-buffer tuple. -/
def runQbe3Probe (prep : Qbe3BatchPrep) (inputs : Array ByteArray)
    (bsE hdom : Lean.Expr) (rs : ProbeSlices) (mech : ExecMechanism) : MetaM ExecResult := do
  let env := (← getEnv).setExporting false
  let maxE := mkConst ``qbe3MaxBytes
  let fnLit := mkStrLit prep.fn
  let sbEs := inputs.map mkSbExpr
  let hmodRefl ← mkEqRefl prep.callModConst
  let hfnRefl ← mkEqRefl fnLit
  let (callFnE, b0E, b1E, b2E, hwp) ← match prep.shape with
    | .directIn2Scr1 w outLen? =>
      let (sb0E, sb1E) := (sbEs[0]!, sbEs[1]!)
      let (b0E, b1E, b2E) := (mkApp (mkConst ``SizedBytes.toByteArray) sb0E,
        mkApp (mkConst ``SizedBytes.toByteArray) sb1E,
        mkApp (mkConst ``zeroByteArray) (mkRawNatLit w))
      let outsSpecE := match outLen? with | none => mkOutsSpec0 | some ol => mkOutsSpec1 ol
      let layAbi := mkApp (mkConst ``Qbe3Layout.abi)
        (mkApp2 (mkConst ``Qbe3Layout.in2Scr1) (mkRawNatLit w) outsSpecE)
      let habi ← mkEqRefl layAbi
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E)
        (mkApp (mkConst ``SizedBytes.len) sb1E)) (mkRawNatLit w)
      let hfit ← mkDecideLeProof sumE maxE
      let hwpC := if prep.useDetFloat then ``qbe3WpSingleton_detFloatMod_in2Scr1_canon
        else ``qbe3WpSingleton_of_in2Scr1_canon
      let hwp := mkAppN (mkConst hwpC)
        #[prep.proc, prep.callModConst, fnLit, mkRawNatLit w, outsSpecE, sb0E, sb1E,
          hmodRefl, hfnRefl, prep.hext, prep.hdet, habi, hdom, hfit]
      pure (fnLit, b0E, b1E, b2E, hwp)
    | .directIn1Scr2 w0 w1 =>
      let sb0E := sbEs[0]!
      let (b0E, b1E, b2E) := (mkApp (mkConst ``SizedBytes.toByteArray) sb0E,
        mkApp (mkConst ``zeroByteArray) (mkRawNatLit w0),
        mkApp (mkConst ``zeroByteArray) (mkRawNatLit w1))
      let layAbi := mkApp (mkConst ``Qbe3Layout.abi)
        (mkApp2 (mkConst ``Qbe3Layout.in1Scr2) (mkRawNatLit w0) (mkRawNatLit w1))
      let habi ← mkEqRefl layAbi
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E) (mkRawNatLit w0))
        (mkRawNatLit w1)
      let hfit ← mkDecideLeProof sumE maxE
      let hwpC := if prep.useDetFloat then ``qbe3WpSingleton_detFloatMod_in1Scr2_canon
        else ``qbe3WpSingleton_of_in1Scr2_canon
      let hwp := mkAppN (mkConst hwpC)
        #[prep.proc, prep.callModConst, fnLit, mkRawNatLit w0, mkRawNatLit w1, sb0E,
          hmodRefl, hfnRefl, prep.hext, prep.hdet, habi, hdom, hfit]
      pure (fnLit, b0E, b1E, b2E, hwp)
    | .directIn3Scr0 =>
      let (sb0E, sb1E, sb2E) := (sbEs[0]!, sbEs[1]!, sbEs[2]!)
      let (b0E, b1E, b2E) := (mkApp (mkConst ``SizedBytes.toByteArray) sb0E,
        mkApp (mkConst ``SizedBytes.toByteArray) sb1E,
        mkApp (mkConst ``SizedBytes.toByteArray) sb2E)
      let habi ← mkEqRefl (mkApp (mkConst ``Qbe3Layout.abi) (mkConst ``Qbe3Layout.in3Scr0))
      let sumE := mkNatAdd (mkNatAdd (mkApp (mkConst ``SizedBytes.len) sb0E)
        (mkApp (mkConst ``SizedBytes.len) sb1E)) (mkApp (mkConst ``SizedBytes.len) sb2E)
      let hfit ← mkDecideLeProof sumE maxE
      let hwpC := if prep.useDetFloat then ``qbe3WpSingleton_detFloatMod_in3Scr0_canon
        else ``qbe3WpSingleton_of_in3Scr0_canon
      let hwp := mkAppN (mkConst hwpC)
        #[prep.proc, prep.callModConst, fnLit, sb0E, sb1E, sb2E,
          hmodRefl, hfnRefl, prep.hext, prep.hdet, habi, hdom, hfit]
      pure (fnLit, b0E, b1E, b2E, hwp)
    | .wrapped _ =>
      let some hfresh := prep.hfresh? | throwError "attest: missing hfresh"
      let wrapLit := mkStrLit prep.wrapNm
      let (b0E, b1E, b2E) := (mkPackedSlotExpr inputs prep.abi.scratch 0,
        mkPackedSlotExpr inputs prep.abi.scratch 1, mkPackedSlotExpr inputs prep.abi.scratch 2)
      let scratchE := mkApp (mkConst ``NativeAbi.scratch)
        (mkApp (mkConst ``NativeProc.abi) prep.proc)
      let h3 ← mkDecideLeProof (mkNatAdd (mkApp2 (mkConst ``Array.size [Level.zero])
        (mkConst ``SizedBytes) bsE) (mkApp2 (mkConst ``Array.size [Level.zero]) (mkConst ``Nat)
        scratchE)) (mkRawNatLit 3)
      let hfit ← mkDecideLeProof (mkSlotLenSum bsE scratchE) maxE
      let hpack ← mkPackBufsProof sbEs prep.abi.scratch
      let hwpC := if prep.useDetFloat then ``qbe3WpSingleton_detFloatMod_wrapped_canon
        else ``qbe3WpSingleton_of_wrapped_canon
      let hwp := mkAppN (mkConst hwpC)
        #[prep.proc, prep.callModConst, wrapLit, bsE, b0E, b1E, b2E,
          hmodRefl, prep.hext, prep.hdet, hfresh, h3, hdom, hfit, hpack]
      pure (wrapLit, b0E, b1E, b2E, hwp)
  let evalE := mkApp6 (mkConst ``evalQbe3Wp) prep.callModConst callFnE b0E b1E b2E hwp
  let (rcRawE, b0OutE, b1OutE, b2OutE) ← extractProd4 env evalE
  let rcNat ← kNatLit env (mkApp (mkConst ``UInt64.toNat) rcRawE)
  let outs ← rs.mapM fun (j, off, len) =>
    let bufE := match inputs.size + j with | 0 => b0OutE | 1 => b1OutE | _ => b2OutE
    decodeProbeSlice env bufE off len
  return { rc := rcNat.toUInt64, outputs := outs, mechanism := mech }

/-- Kernel-check that `prf` has type definitionally equal to `expTy` in the current environment. -/
def kCheckOfType (prf expTy : Lean.Expr) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  match Kernel.check env {} prf >>= fun ty => Kernel.isDefEq env {} ty expTy with
  | .ok true => pure ()
  | .ok false => throwError "attest: proof type mismatch"
  | .error ex => throwError "attest: {ex.toMessageData (← getOptions)}"

/-- Execute a full attested batch through `evalQbe3Wp` (`0` minted axioms, `Std3Guard`-checked). -/
def runQbe3Batch (chkS : Lean.Expr → Lean.Expr → MetaM Unit) (proc unit modE : Lean.Expr)
    (uc : Name) (fn : String) (abi : NativeAbi)
    (encs : Array (Array ByteArray × Lean.Expr × Lean.Expr × Lean.Expr)) (mech : ExecMechanism) :
    MetaM (Array (ExecResult × Lean.Expr)) := do
  let prep0 ← prepareQbe3Batch chkS proc unit modE uc fn abi encs[0]!.1.size
  encs.mapM fun (ins, bsE, insE, hdom) => do
    let prep ← if ins.size == prep0.numIns then pure prep0
      else prepareQbe3Batch chkS proc unit modE uc fn abi ins.size
    let (res, prf) ← runQbe3Item prep ins bsE insE hdom mech
    let obsE ← mkObsExpr res.rc res.outputs
    chkS prf (mkApp3 (mkConst ``NativeProc.post) proc insE obsE)
    pure (res, prf)

/-- Execute a full unattested `probeExec` batch through `evalQbe3Wp` with dynamic slice reads. -/
def runQbe3ProbeBatch (chkS : Lean.Expr → Lean.Expr → MetaM Unit) (proc unit modE : Lean.Expr)
    (uc : Name) (fn : String) (abi : NativeAbi)
    (encs : Array (Array ByteArray × Lean.Expr × Lean.Expr × Lean.Expr)) (rs : ProbeSlices)
    (mech : ExecMechanism) : MetaM (Array ExecResult) := do
  let prep0 ← prepareQbe3Batch chkS proc unit modE uc fn abi encs[0]!.1.size
  encs.mapM fun (ins, bsE, _, hdom) => do
    let prep ← if ins.size == prep0.numIns then pure prep0
      else prepareQbe3Batch chkS proc unit modE uc fn abi ins.size
    runQbe3Probe prep ins bsE hdom rs mech

/-- Verified-kernel attested dispatch helper (`0` minted axioms, `<= std3`, fail-closed). -/
def runQbe3VerifiedExec (env : Environment) (chkS : Lean.Expr → Lean.Expr → MetaM Unit)
    (proc unit modE : Lean.Expr) (uc : Name) (fn : String) (abi : NativeAbi)
    (encs : Array (Array ByteArray × Lean.Expr × Lean.Expr × Lean.Expr))
    (cfg : ExecConfig) (real? : Option Lean.Expr) (pol : ExecPolicy)
    (natArch? : Option NativeArch) : MetaM (Array (ExecResult × Lean.Expr)) := do
  let mech ← match natArch? with
    | some a => pure (.native a)
    | none =>
      if real?.isSome || pol == .nativeOnly then throwError "attest: no Realization for `{uc}`"
      if let some irC := findInterpRealization? env uc cfg.interpRealizations then
        chkS (mkConst irC) (mkApp (mkConst `LeanQbe.T.Native.InterpRealization) unit)
      pure .interp
  runQbe3Batch chkS proc unit modE uc fn abi encs mech

/-- Verified-kernel unattested probe dispatch helper (`0` minted axioms, dynamic scratch reads). -/
def runQbe3VerifiedProbe (env : Environment) (chkS : Lean.Expr → Lean.Expr → MetaM Unit)
    (proc unit modE : Lean.Expr) (uc : Name) (fn : String) (abi : NativeAbi)
    (encs : Array (Array ByteArray × Lean.Expr × Lean.Expr × Lean.Expr))
    (rs : ProbeSlices) (cfg : ExecConfig) : MetaM (Array (ExecResult × Lean.Expr)) := do
  if let some irC := findInterpRealization? env uc cfg.interpRealizations then
    chkS (mkConst irC) (mkApp (mkConst `LeanQbe.T.Native.InterpRealization) unit)
  (·.map (·, mkConst ``True.intro)) <$>
    runQbe3ProbeBatch chkS proc unit modE uc fn abi encs rs .interp

end

end LeanQbe.T.Native
