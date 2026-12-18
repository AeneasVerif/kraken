/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# PHOAS 6-Arg Adapters & Zero-Buffer Readback Bridges (`LeanQbe.T.Native.Qbe3WpWrap`)

Companion module to frozen `LeanQbe.T.Native.Qbe3Wp` (`0` ISA imports, `0` `@[extern]`, `0`
`unsafe`, `<= std3`) providing:

1. **`nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero`:** all-zero `zeroByteArray w` sibling
   of `nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1`.
2. **`qbe3WrapFunc` / `qbe3WrapMod`:** 1-instruction pure-PHOAS 6-argument `(p0, l0, p1, l1, p2,
   l2)` adapter appending `wrapNm` to any closed `Module` so `≤ 3`-buffer `NativeProc`s with
   `< 6` args, reordered args (`1E`, `1F`: `elabAig`, `mulCut`, `maskCover`, `Curve25519Limbs`,
   `sha256`), or constant `.imm` args (`Collatz`, `AttestToy`) run directly through the hardcoded
   3-`ByteArray` `evalQbe3Wp` trigger with `0` minted axioms (`<= std3`).
3. **`qbe3WpSingleton_of_wrapped`**, **`nativeProc_returns_of_evalQbe3Wp_wrapped_noOut`**,
   **`nativeProc_returns_of_evalQbe3Wp_wrapped_out1`**, and
   **`nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero`** (supporting readback at any scratch
   slot `0`, `1`, or `2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. All-Zero `zeroByteArray` Readback Sibling for `in2Scr1` -/

private theorem zeroByteArray_eq_paddedByteArray_zero (w : Nat) :
    zeroByteArray w = paddedByteArray 0 1 w := by
  apply ByteArray.ext
  apply Array.ext'
  rw [zeroByteArray_data_toList, paddedByteArray_data_toList]
  by_cases h0 : 0 ≥ w
  · have hw : w = 0 := by omega
    subst hw; rfl
  · simp only [h0, ↓reduceIte, decodeBytesAux, List.nil_append, Nat.sub_zero]

private theorem mod_one_shift_zero_eq_zero (outLen outNat : Nat)
    (hmod : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    1 % (Nat.shiftLeft 1 (8 * min outLen 0)) = outNat % (Nat.shiftLeft 1 (8 * outLen)) := by
  rw [Nat.min_eq_right (Nat.zero_le outLen), hmod]
  rfl

/-- Zero-axiom `NativeProc.Returns` bridge for `in2Scr1` with 1 scratch slice `#[(0, outLen)]`
when the returned buffer `b2'` is all zeros (`zeroByteArray w`). -/
public theorem nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero {P : NativeProc} {w outLen : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64} {outNat : Nat}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : Qbe3WpSingleton P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 =
      rc)
    (hb2 : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray
        (zeroByteArray w) hwp).2.2.2 = zeroByteArray w)
    (hmod : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1 hext habi hdom hfit hle hwp hrc
    (hb2.trans (zeroByteArray_eq_paddedByteArray_zero w))
    (mod_one_shift_zero_eq_zero outLen outNat hmod)

/-! ## 2. 1-Instruction PHOAS 6-Arg Adapter (`qbe3WrapFunc` / `qbe3WrapMod`) -/

/-- Select the `NativeArg` tuple from the 6 canonical PHOAS arguments `(p0, l0, p1, l1, p2, l2)`
plus any `.imm v` constants. Buffer slots `0, 1, 2` hold the `numIns` inputs followed by scratch. -/
@[expose] public def qbe3SelectArgs {V : Ty → Type} (numIns : Nat)
    (p0 l0 p1 l1 p2 l2 : V i64) : (args : List NativeArg) → Tup (Arg V) (nativeSig args)
  | [] => ()
  | .imm v :: rest => (.imm v.toBitVec, qbe3SelectArgs numIns p0 l0 p1 l1 p2 l2 rest)
  | .ptr i :: rest =>
    let x := match i with | 0 => p0 | 1 => p1 | _ => p2
    (.var x, qbe3SelectArgs numIns p0 l0 p1 l1 p2 l2 rest)
  | .len i :: rest =>
    let x := match i with | 0 => l0 | 1 => l1 | _ => l2
    (.var x, qbe3SelectArgs numIns p0 l0 p1 l1 p2 l2 rest)
  | .scratchPtr j :: rest =>
    let x := match numIns + j with | 0 => p0 | 1 => p1 | _ => p2
    (.var x, qbe3SelectArgs numIns p0 l0 p1 l1 p2 l2 rest)
  | .scratchLen j :: rest =>
    let x := match numIns + j with | 0 => l0 | 1 => l1 | _ => l2
    (.var x, qbe3SelectArgs numIns p0 l0 p1 l1 p2 l2 rest)

/-- 1-instruction PHOAS wrapper `wrapNm(p0, l0, p1, l1, p2, l2) := call fn(...)`. -/
@[expose] public def qbe3WrapFunc (fn : Sym) (numIns : Nat) (args : List NativeArg) :
    Func qbe3Sig [i64] :=
  fun _ _ ⟨p0, l0, p1, l1, p2, l2, ()⟩ =>
    .call fn (bs := [i64]) (qbe3SelectArgs numIns p0 l0 p1 l1 p2 l2 args)
      (fun ⟨r, ()⟩ => .ret (.var r, ()))

/-- Append `qbe3WrapFunc fn numIns args` under name `wrapNm` at the end of `mod.fns`. -/
@[expose] public def qbe3WrapMod (mod : Module) (wrapNm fn : Sym) (numIns : Nat)
    (args : List NativeArg) : Module :=
  { mod with fns := mod.fns ++ [⟨wrapNm, qbe3Sig, [i64], qbe3WrapFunc fn numIns args⟩] }

/-- Extract buffer `slot ∈ {0, 1, 2}` from `Qbe3Out`. -/
@[expose] public def qbe3OutBuf (out : Qbe3Out) : Nat → ByteArray
  | 0 => out.2.1
  | 1 => out.2.2.1
  | _ => out.2.2.2

/-- Slot-indexed `ByteArray` packer for `≤ 3` combined input + scratch buffers. -/
@[expose] public def qbe3PackSlot (bs : Array SizedBytes) (scratch : ScratchSpec) (k : Nat) :
    ByteArray :=
  if h : k < bs.size then bs[k].toByteArray
  else match scratch[k - bs.size]? with
    | some sz => zeroByteArray sz
    | none => ByteArray.empty

/-- Build the 3 `ByteArray`s `(b0, b1, b2)` from `bs` (`Array SizedBytes`) and `scratch`,
padding unused slots up to `3` with `ByteArray.empty`. -/
@[expose] public def qbe3PackBufs (bs : Array SizedBytes) (scratch : ScratchSpec) :
    ByteArray × ByteArray × ByteArray :=
  (qbe3PackSlot bs scratch 0, qbe3PackSlot bs scratch 1, qbe3PackSlot bs scratch 2)

private theorem qbe3SelectArgs_wf {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (numIns : Nat)
    {p0₁ l0₁ p1₁ l1₁ p2₁ l2₁ : V₁ i64} {p0₂ l0₂ p1₂ l1₂ p2₂ l2₂ : V₂ i64}
    (hp0 : ⟨i64, p0₁, p0₂⟩ ∈ G) (hl0 : ⟨i64, l0₁, l0₂⟩ ∈ G)
    (hp1 : ⟨i64, p1₁, p1₂⟩ ∈ G) (hl1 : ⟨i64, l1₁, l1₂⟩ ∈ G)
    (hp2 : ⟨i64, p2₁, p2₂⟩ ∈ G) (hl2 : ⟨i64, l2₁, l2₂⟩ ∈ G) :
    (args : List NativeArg) →
    TRel (ArgRel G) (qbe3SelectArgs numIns p0₁ l0₁ p1₁ l1₁ p2₁ l2₁ args)
                    (qbe3SelectArgs numIns p0₂ l0₂ p1₂ l1₂ p2₂ l2₂ args)
  | [] => .nil
  | .imm _ :: rest =>
    .cons (.imm _) (qbe3SelectArgs_wf numIns hp0 hl0 hp1 hl1 hp2 hl2 rest)
  | .ptr i :: rest => by
    refine .cons ?_ (qbe3SelectArgs_wf numIns hp0 hl0 hp1 hl1 hp2 hl2 rest)
    cases i with
    | zero => exact .var hp0
    | succ i' => cases i' with | zero => exact .var hp1 | succ _ => exact .var hp2
  | .len i :: rest => by
    refine .cons ?_ (qbe3SelectArgs_wf numIns hp0 hl0 hp1 hl1 hp2 hl2 rest)
    cases i with
    | zero => exact .var hl0
    | succ i' => cases i' with | zero => exact .var hl1 | succ _ => exact .var hl2
  | .scratchPtr j :: rest => by
    refine .cons ?_ (qbe3SelectArgs_wf numIns hp0 hl0 hp1 hl1 hp2 hl2 rest)
    cases numIns + j with
    | zero => exact .var hp0
    | succ k' => cases k' with | zero => exact .var hp1 | succ _ => exact .var hp2
  | .scratchLen j :: rest => by
    refine .cons ?_ (qbe3SelectArgs_wf numIns hp0 hl0 hp1 hl1 hp2 hl2 rest)
    cases numIns + j with
    | zero => exact .var hl0
    | succ k' => cases k' with | zero => exact .var hl1 | succ _ => exact .var hl2

private theorem qbe3WrapFunc_wf (fn : Sym) (numIns : Nat) (args : List NativeArg) :
    (qbe3WrapFunc fn numIns args).Wf := by
  intro V₁ V₂ L₁ L₂ ⟨p0₁, l0₁, p1₁, l1₁, p2₁, l2₁, ()⟩ ⟨p0₂, l0₂, p1₂, l1₂, p2₂, l2₂, ()⟩
  dsimp only [qbe3WrapFunc, qbe3Sig]
  refine .call fn (qbe3SelectArgs_wf numIns
    (by simp [Tup.zip]) (by simp [Tup.zip]) (by simp [Tup.zip])
    (by simp [Tup.zip]) (by simp [Tup.zip]) (by simp [Tup.zip]) args)
    (fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ => .ret (.cons (.var (by simp [Tup.zip])) .nil))

private theorem qbe3WrapFunc_opsDet (wrapNm fn : Sym) (numIns : Nat) (args : List NativeArg) :
    (⟨wrapNm, qbe3Sig, [i64], qbe3WrapFunc fn numIns args⟩ : Fn).opsDet = true :=
  Fn.opsDet_of_exprOpsDet (qbe3WrapFunc_wf fn numIns args) rfl

public theorem qbe3WrapMod_opsDet {mod : Module} {wrapNm fn : Sym} {numIns : Nat}
    {args : List NativeArg} (hdet : mod.opsDet = true) :
    (qbe3WrapMod mod wrapNm fn numIns args).opsDet = true := by
  unfold Module.opsDet qbe3WrapMod
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hdet, qbe3WrapFunc_opsDet wrapNm fn numIns args⟩

public theorem qbe3WrapMod_noStackAlloc {mod : Module} {wrapNm fn : Sym} {numIns : Nat}
    {args : List NativeArg} (hno : mod.noStackAlloc = true) :
    (qbe3WrapMod mod wrapNm fn numIns args).noStackAlloc = true := by
  unfold Module.noStackAlloc qbe3WrapMod
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hno, TFlat.noStackAlloc_of_opsDet _ (qbe3WrapFunc_opsDet wrapNm fn numIns args)⟩

private def pick3 {α : Type _} (x0 x1 x2 : α) : Nat → α
  | 0 => x0 | 1 => x1 | _ => x2

private theorem list3_getElem_fst {α β : Type _} (x0 x1 x2 : α × β) (k : Nat) (hk : k < 3) :
    ([x0, x1, x2][k]'hk).1 = pick3 x0.1 x1.1 x2.1 k := by
  rcases k with _ | _ | _ | _ <;> first | rfl | omega

private theorem list3_getElem_snd {α β : Type _} (x0 x1 x2 : α × β) (k : Nat) (hk : k < 3) :
    ([x0, x1, x2][k]'hk).2 = pick3 x0.2 x1.2 x2.2 k := by
  rcases k with _ | _ | _ | _ <;> first | rfl | omega

private theorem qbe3SelectArgs_vals_any {b0 b1 b2 : List UInt8}
    {p0 p1 p2 : BitVec 64}
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (hbufs : inBufs ++ scrBufs =
      [(p0, b0), (p1, b1), (p2, b2)].take (inBufs.length + scrBufs.length))
    (h3 : inBufs.length + scrBufs.length ≤ 3) :
    ∀ (args : List NativeArg),
      (∀ a ∈ args, match a with
        | .imm _ => True
        | .ptr i | .len i => i < inBufs.length
        | .scratchPtr j | .scratchLen j => j < scrBufs.length) →
      vals (qbe3SelectArgs inBufs.length
        p0 (BitVec.ofNat 64 b0.length)
        p1 (BitVec.ofNat 64 b1.length)
        p2 (BitVec.ofNat 64 b2.length) args) =
      nativeArgs inBufs scrBufs args
  | [], _ => rfl
  | a :: rest, hall => by
    have ha := hall a List.mem_cons_self
    have hrest := qbe3SelectArgs_vals_any inBufs scrBufs hbufs h3 rest
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hslot : ∀ k (hk : k < inBufs.length + scrBufs.length),
        (inBufs ++ scrBufs)[k]'(by rw [List.length_append]; exact hk) =
        [(p0, b0), (p1, b1), (p2, b2)][k]'(by simp; omega) := fun k hk => by
      have h1 : (inBufs ++ scrBufs)[k]'(by rw [List.length_append]; exact hk) =
          ([(p0, b0), (p1, b1), (p2, b2)].take (inBufs.length + scrBufs.length))[k]'(by
            rw [List.length_take]; simp; omega) := by congr 1
      rw [h1, List.getElem_take]
    cases a with
    | imm v =>
      exact Prod.ext rfl hrest
    | ptr i =>
      dsimp only at ha
      refine Prod.ext ?_ hrest
      change pick3 p0 p1 p2 i = (inBufs.getD i (0#64, [])).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      have hget := hslot i (by omega)
      rw [List.getElem_append_left ha] at hget
      rw [hget, list3_getElem_fst]
    | len i =>
      dsimp only at ha
      refine Prod.ext ?_ hrest
      change pick3 (BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length)
          (BitVec.ofNat 64 b2.length) i =
        BitVec.ofNat 64 (inBufs.getD i (0#64, [])).2.length
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      have hget := hslot i (by omega)
      rw [List.getElem_append_left ha] at hget
      rw [hget, list3_getElem_snd]
      rcases i with _ | _ | _ | k <;> first | rfl | omega
    | scratchPtr j =>
      dsimp only at ha
      refine Prod.ext ?_ hrest
      change pick3 p0 p1 p2 (inBufs.length + j) = (scrBufs.getD j (0#64, [])).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      have hget := hslot (inBufs.length + j) (by omega)
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at hget
      have hsub : inBufs.length + j - inBufs.length = j := Nat.add_sub_cancel_left _ _
      simp only [hsub] at hget
      rw [hget, list3_getElem_fst]
    | scratchLen j =>
      dsimp only at ha
      refine Prod.ext ?_ hrest
      change pick3 (BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length)
          (BitVec.ofNat 64 b2.length) (inBufs.length + j) =
        BitVec.ofNat 64 (scrBufs.getD j (0#64, [])).2.length
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      have hget := hslot (inBufs.length + j) (by omega)
      rw [List.getElem_append_right (Nat.le_add_right _ _)] at hget
      have hsub : inBufs.length + j - inBufs.length = j := Nat.add_sub_cancel_left _ _
      simp only [hsub] at hget
      rw [hget, list3_getElem_snd]
      have hlt3 : inBufs.length + j < 3 := by omega
      rcases hnj : inBufs.length + j with _ | _ | _ | k <;> first | rfl | omega

/-- Environment for `qbe3WrapMod` guarding `U.bodyEnv` on `g ≠ wrapNm`. -/
private def qbe3WrapEnv (U : QbeUnit) (wrapNm fn : Sym) (numIns : Nat)
    (args : List NativeArg) : Env :=
  fun g as rs xs m Q X =>
    (g ≠ wrapNm ∧ U.bodyEnv g as rs xs m Q X) ∨
    (g = wrapNm ∧ ∃ (has : as = qbe3Sig) (hrs : rs = [i64]),
      Func.wp (fun h' cs ds ys m' P E => h' ≠ wrapNm ∧ U.bodyEnv h' cs ds ys m' P E)
        (qbe3WrapFunc fn numIns args) (has ▸ xs) m (hrs ▸ Q) X)

private theorem list_eq_dropLast_append_getLast {α : Type _} :
    ∀ (l : List α) (h : l ≠ []), l = l.dropLast ++ [l.getLast h]
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: t, _ => by
    have ih := list_eq_dropLast_append_getLast (b :: t) (List.cons_ne_nil _ _)
    simpa [List.dropLast, List.getLast] using congrArg (a :: ·) ih

private theorem qbe3WrapMod_moduleOk (U : QbeUnit) {wrapNm fn : Sym} {numIns : Nat}
    {args : List NativeArg} {body : Func (nativeSig args) [i64]}
    (hext : U.mod.externs = [])
    (hfresh : wrapNm ∉ U.mod.fns.map Fn.name)
    (hmem : (⟨fn, nativeSig args, [i64], body⟩ : Fn) ∈ U.mod.fns) :
    ModuleOk (qbe3WrapEnv U wrapNm fn numIns args)
      (qbe3WrapMod U.mod wrapNm fn numIns args) := by
  have hM := U.bodyEnv_ok
  have hnd : (qbe3WrapMod U.mod wrapNm fn numIns args).namesNodup := by
    have hnd0 := hM.nodup
    dsimp only [Module.namesNodup, Module.names, qbe3WrapMod] at hnd0 ⊢
    rw [hext] at hnd0 ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil] at hnd0 ⊢
    rw [List.nodup_append]
    exact ⟨hnd0, by simp, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      intro heq; subst heq; exact hfresh ha⟩
  refine ⟨hnd, fun pre f post hsplit => ?_⟩
  have hlen : pre.length < U.mod.fns.length ∨ pre.length = U.mod.fns.length := by
    have h1 := congrArg List.length hsplit
    simp only [qbe3WrapMod, List.length_append, List.length_cons, List.length_nil] at h1
    omega
  rcases hlen with hlt | heq_len
  · have hpost_ne : post ≠ [] := by
      intro hnil; subst hnil
      have h1 := congrArg List.length hsplit
      simp only [qbe3WrapMod, List.length_append, List.length_cons, List.length_nil] at h1
      omega
    have hpost_eq : post = post.dropLast ++ [post.getLast hpost_ne] :=
      list_eq_dropLast_append_getLast post hpost_ne
    have hsplit_orig : U.mod.fns = pre ++ f :: post.dropLast := by
      dsimp only [qbe3WrapMod] at hsplit
      rw [hpost_eq] at hsplit
      have h2 : U.mod.fns ++ [⟨wrapNm, qbe3Sig, [i64], qbe3WrapFunc fn numIns args⟩] =
          (pre ++ f :: post.dropLast) ++ [post.getLast hpost_ne] := by
        simpa [List.append_assoc] using hsplit
      exact List.append_inj_left' h2 rfl
    have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre f post.dropLast hsplit_orig
    have hmem_orig : f ∈ U.mod.fns := hsplit_orig ▸ List.mem_append_right _ List.mem_cons_self
    refine ⟨hwf, hcalls, fun xs m Q X hG => ?_⟩
    rcases hG with ⟨_, hB⟩ | ⟨hnm, _⟩
    · refine wp_env_agree_of_callsOk
        (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units _))
        hcalls (fun g as bs hmem_g ys m' P E hg => Or.inl ⟨?_, hg⟩) m (hwp xs m Q X hB)
      rcases List.mem_append.mp hmem_g with hp | he
      · obtain ⟨gfn, hgfn, hsig⟩ := List.mem_map.mp hp
        have hgn : gfn.name = g := congrArg Prod.fst hsig
        intro heq; subst heq; rw [← hgn] at hfresh
        exact hfresh (List.mem_map_of_mem (hsplit_orig ▸ List.mem_append_left _ hgfn))
      · simp [hext] at he
    · exact absurd (hnm ▸ List.mem_map_of_mem hmem_orig) hfresh
  · have hpre_eq : pre = U.mod.fns := by
      have htake := congrArg (List.take U.mod.fns.length) hsplit
      dsimp only [qbe3WrapMod] at htake
      rw [List.take_left, ← heq_len, List.take_left] at htake
      exact htake.symm
    subst hpre_eq
    have htail := List.append_cancel_left hsplit
    cases htail
    refine ⟨qbe3WrapFunc_wf fn numIns args, ?_, fun xs m Q X hG => ?_⟩
    · dsimp only [Fn.callsOk, qbe3WrapFunc, Expr.callsOk]
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨⟨fn, nativeSig args, [i64], body⟩, hmem,
        rfl⟩), trivial⟩
    · rcases hG with ⟨hne, _⟩ | ⟨_, has, hrs, hwp_w⟩
      · exact False.elim (hne rfl)
      · cases has; cases hrs
        exact wp_env_mono (fun _ _ _ _ _ _ _ h => Or.inl h) _ m hwp_w

private theorem packBufs_empty_tail (bs : Array SizedBytes) (scratch : ScratchSpec)
    (k : Nat) (hk1 : bs.size + scratch.size ≤ k) :
    (qbe3PackSlot bs scratch k).data.toList = [] := by
  have hnot : ¬ k < bs.size := by omega
  have hnone : scratch[k - bs.size]? = none := Array.getElem?_eq_none (by omega)
  unfold qbe3PackSlot
  rw [dite_eq_right hnot, hnone]
  rfl

private theorem arenaMem_empty_tail :
    ∀ (xs : List (BitVec 64 × List UInt8)), (∀ p ∈ xs, p.2 = []) → arenaMem xs = emp
  | [], _ => rfl
  | (p, bs) :: rest, hall => by
    have hbs : bs = [] := hall (p, bs) List.mem_cons_self
    subst hbs
    have hrest := arenaMem_empty_tail rest (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    dsimp only [arenaMem]
    rw [hrest, sep_emp]
    funext m
    apply propext
    have hnil : (([] : List UInt8).At p) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [mem_At_iff] at hk
      rcases hk with ⟨_, hi, _⟩
      cases hi
    rw [hnil, emp_iff]
    exact ⟨Eq.symm, Eq.symm⟩

private theorem packBufs_any_split (bs : Array SizedBytes) (scratch : ScratchSpec)
    (h3 : bs.size + scratch.size ≤ 3) (p0 p1 p2 : BitVec 64) :
    let p := qbe3PackBufs bs scratch
    let raw := [(p0, p.1.data.toList), (p1, p.2.1.data.toList), (p2, p.2.2.data.toList)]
    let all := raw.take (bs.size + scratch.size)
    let inBufs := all.take bs.size
    let scrBufs := all.drop bs.size
    inBufs ++ scrBufs = all ∧
    ArenaMatchesInputs inBufs (sizedInputs bs) ∧
    ArenaMatchesScratch scrBufs scratch ∧
    (∀ m, arenaMem raw m → (arenaMem inBufs ⋆ arenaMem scrBufs) m) := by
  dsimp only
  refine ⟨List.take_append_drop _ _, ?_, ?_, ?_⟩
  · refine ⟨by simp [sizedInputs]; omega, fun i hi => ?_⟩
    have hi_bs : i < bs.size := by simpa [sizedInputs] using hi
    simp only [List.getElem_take, sizedInputs, Array.getElem_map]
    rcases i with _ | _ | _ | k
    · change (qbe3PackSlot bs scratch 0).data.toList = bs[0].toList
      unfold qbe3PackSlot; rw [dite_eq_left hi_bs]; exact SizedBytes.toByteArray_data_toList _
    · change (qbe3PackSlot bs scratch 1).data.toList = bs[1].toList
      unfold qbe3PackSlot; rw [dite_eq_left hi_bs]; exact SizedBytes.toByteArray_data_toList _
    · change (qbe3PackSlot bs scratch 2).data.toList = bs[2].toList
      unfold qbe3PackSlot; rw [dite_eq_left hi_bs]; exact SizedBytes.toByteArray_data_toList _
    · omega
  · refine ⟨by simp; omega, fun j hj => ?_⟩
    have hnot : ¬ bs.size + j < bs.size := by omega
    have hsub : bs.size + j - bs.size = j := Nat.add_sub_cancel_left _ _
    simp only [List.getElem_drop, List.getElem_take]
    have hslot_eq : (qbe3PackSlot bs scratch (bs.size + j)).data.toList =
        List.replicate scratch[j] 0 := by
      unfold qbe3PackSlot
      rw [dite_eq_right hnot, hsub, Array.getElem?_eq_getElem hj]
      exact zeroByteArray_data_toList _
    rw [list3_getElem_snd]
    have hbj_lt : bs.size + j < 3 := by omega
    rcases hbj : bs.size + j with _ | _ | _ | k
    · rw [hbj] at hslot_eq; exact hslot_eq
    · rw [hbj] at hslot_eq; exact hslot_eq
    · rw [hbj] at hslot_eq; exact hslot_eq
    · omega
  · intro m hm
    let p := qbe3PackBufs bs scratch
    let raw := [(p0, p.1.data.toList), (p1, p.2.1.data.toList), (p2, p.2.2.data.toList)]
    have hsplit : raw = raw.take (bs.size + scratch.size) ++ raw.drop (bs.size + scratch.size) :=
      (List.take_append_drop _ _).symm
    change arenaMem raw m at hm
    rw [hsplit, arenaMem_append] at hm
    have hdrop_emp : arenaMem (raw.drop (bs.size + scratch.size)) = emp := by
      apply arenaMem_empty_tail
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      rw [List.length_drop] at hj
      have hlen3 : raw.length = 3 := rfl
      rw [List.getElem_drop]
      have hht := packBufs_empty_tail bs scratch (bs.size + scratch.size + j) (by omega)
      change ([(p0, p.1.data.toList), (p1, p.2.1.data.toList),
        (p2, p.2.2.data.toList)][bs.size + scratch.size + j]'(by simp; omega)).2 = []
      rw [list3_getElem_snd]
      rcases hk : bs.size + scratch.size + j with _ | _ | _ | k'
      · rw [hk] at hht; exact hht
      · rw [hk] at hht; exact hht
      · rw [hk] at hht; exact hht
      · omega
    rw [hdrop_emp, sep_emp] at hm
    rw [← List.take_append_drop bs.size (raw.take (bs.size + scratch.size)),
      arenaMem_append] at hm
    exact hm

private theorem nativeAbi_args_in_bounds {abi : NativeAbi} {n : Nat}
    (hwf : abi.wellFormed n = true) :
    ∀ a ∈ abi.args.toList, match a with
      | .imm _ => True
      | .ptr i | .len i => i < n
      | .scratchPtr j | .scratchLen j => j < abi.scratch.size := by
  unfold NativeAbi.wellFormed at hwf
  simp only [Bool.and_eq_true, List.all_eq_true] at hwf
  intro a ha
  have h := hwf.2.1 a ha
  cases a with
  | imm _ => trivial
  | ptr i => exact of_decide_eq_true h
  | len i => exact of_decide_eq_true h
  | scratchPtr j => exact of_decide_eq_true h
  | scratchLen j => exact of_decide_eq_true h

/-- Construct the `in3Scr0` wrapped `NativeProc` witness for any closed `≤ 3`-buffer `NativeProc`
(shared by both `opsDet` and `detFloatMod` singleton bridges). -/
public theorem qbe3Wrap_in3Scr0_exists {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes}
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes) :
    let p := qbe3PackBufs bs P.abi.scratch
    ∃ wProc : NativeProc,
      wProc.unit.mod = qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList ∧
      wProc.fn = wrapNm ∧
      wProc.abi = Qbe3Layout.in3Scr0.abi ∧
      wProc.dom #[p.1.data.toList, p.2.1.data.toList, p.2.2.data.toList] = true := by
  dsimp only
  let b0 := (qbe3PackBufs bs P.abi.scratch).1
  let b1 := (qbe3PackBufs bs P.abi.scratch).2.1
  let b2 := (qbe3PackBufs bs P.abi.scratch).2.2
  have hwf_abi : P.abi.wellFormed (sizedInputs bs).size = true :=
    P.spec.abi_wellFormed_of_dom hdom
  rw [sizedInputs, Array.size_map] at hwf_abi
  rcases P.spec with ⟨body, hmem, _, _, hwp_call⟩
  have hfn_ne : P.fn ≠ wrapNm := fun heq => hfresh (heq ▸ List.mem_map_of_mem hmem)
  let wMod := qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList
  let wEnv := qbe3WrapEnv P.unit wrapNm P.fn bs.size P.abi.args.toList
  have hM_w : ModuleOk wEnv wMod := qbe3WrapMod_moduleOk P.unit hext hfresh hmem
  let wUnit : QbeUnit := ⟨wMod, wEnv, hM_w⟩
  let ins3 : NativeInputs := #[b0.data.toList, b1.data.toList, b2.data.toList]
  let wDom : NativeDom := fun ins' =>
    nativeArenaDom Qbe3Layout.in3Scr0.abi maxNativeArenaBytes ins' && decide (ins' = ins3)
  have hwDom : wDom ins3 = true := by
    have hwf3 : Qbe3Layout.in3Scr0.abi.wellFormed ins3.size = true := by
      have hsz : ins3.size = 3 := rfl
      rw [hsz]; decide
    have hsum : (ins3.toList.map List.length).sum + Qbe3Layout.in3Scr0.abi.scratch.toList.sum ≤
        maxNativeArenaBytes := by
      have hl0 : b0.data.toList.length = b0.size := Array.length_toList
      have hl1 : b1.data.toList.length = b1.size := Array.length_toList
      have hl2 : b2.data.toList.length = b2.size := Array.length_toList
      change b0.data.toList.length + (b1.data.toList.length + (b2.data.toList.length + 0)) + 0 ≤
        maxNativeArenaBytes
      change b0.size + b1.size + b2.size ≤ qbe3MaxBytes at hfit
      dsimp only [maxNativeArenaBytes, qbe3MaxBytes] at hfit ⊢
      omega
    dsimp only [wDom, nativeArenaDom, NativeAbi.guardDom]
    rw [hwf3, Bool.true_and, decide_eq_true hsum, Bool.true_and, decide_eq_true rfl]
  have hmem_w : (⟨wrapNm, qbe3Sig, [i64], qbe3WrapFunc P.fn bs.size P.abi.args.toList⟩ : Fn) ∈
      wMod.fns := List.mem_append_right _ List.mem_cons_self
  have hwSpec : QbeCallSpec wUnit wrapNm Qbe3Layout.in3Scr0.abi wDom (fun _ _ => True) := by
    refine ⟨qbe3WrapFunc P.fn bs.size P.abi.args.toList, hmem_w, by decide,
      fun ins' h => (Bool.and_eq_true_iff.mp h).1, ?_⟩
    intro ins' hd' inBufs3 scrBufs3 hin3 hscr3 hnwi3 _ m hm3
    have hins_eq : ins' = ins3 := of_decide_eq_true (Bool.and_eq_true_iff.mp hd').2
    subst hins_eq
    rcases hin3 with ⟨hinLen3, hinGet3⟩
    rcases hscr3 with ⟨hscrLen3, _⟩
    have hscrNil : scrBufs3 = [] := List.eq_nil_of_length_eq_zero hscrLen3
    subst hscrNil
    rcases inBufs3 with _ | ⟨⟨p0, s0⟩, _ | ⟨⟨p1, s1⟩, _ | ⟨⟨p2, s2⟩, rest⟩⟩⟩
    · simp [ins3] at hinLen3
    · simp [ins3] at hinLen3
    · simp [ins3] at hinLen3
    · rcases rest with _ | ⟨_, _⟩
      · have hs0 : s0 = b0.data.toList := hinGet3 0 (by show 0 < 3; decide)
        have hs1 : s1 = b1.data.toList := hinGet3 1 (by show 1 < 3; decide)
        have hs2 : s2 = b2.data.toList := hinGet3 2 (by show 2 < 3; decide)
        subst hs0; subst hs1; subst hs2
        have hm_raw : arenaMem [(p0, b0.data.toList), (p1, b1.data.toList),
            (p2, b2.data.toList)] m := by simpa [arenaMem, sep_emp] using hm3
        obtain ⟨happ, hin, hscr, hsplit_mem⟩ :=
          packBufs_any_split bs P.abi.scratch h3 p0 p1 p2
        let raw := [(p0, b0.data.toList), (p1, b1.data.toList), (p2, b2.data.toList)]
        let all := raw.take (bs.size + P.abi.scratch.size)
        let inBufs := all.take bs.size
        let scrBufs := all.drop bs.size
        have hin_len : inBufs.length = bs.size := hin.1.trans (by simp [sizedInputs])
        have hscr_len : scrBufs.length = P.abi.scratch.size := hscr.1
        have hnw_in : ArenaNoWrap inBufs := fun q hq =>
          hnwi3 q (List.mem_of_mem_take (List.mem_of_mem_take hq))
        have hnw_scr : ArenaNoWrap scrBufs := fun q hq =>
          hnwi3 q (List.mem_of_mem_take (List.mem_of_mem_drop hq))
        have hwp0 := hwp_call (sizedInputs bs) hdom inBufs scrBufs hin hscr hnw_in hnw_scr
          m (hsplit_mem m hm_raw)
        have hargs3 : nativeArgs raw [] Qbe3Layout.in3Scr0.abi.args.toList =
            (p0, BitVec.ofNat 64 b0.data.toList.length,
             p1, BitVec.ofNat 64 b1.data.toList.length,
             p2, BitVec.ofNat 64 b2.data.toList.length, ()) := rfl
        rw [hargs3]
        dsimp only [Func.wp, qbe3WrapFunc, wp]
        refine ⟨fun rets m' => ∃ outs', ArenaReadsOuts m' scrBufs P.abi.outs outs' ∧
            P.post (sizedInputs bs) ⟨rets.1, outs'⟩,
          fun _ _ _ _ => False, Or.inl ⟨hfn_ne, Or.inr ⟨body, hmem, ?_⟩⟩,
          fun ⟨_, ()⟩ _ _ => ⟨#[], ArenaReadsOuts.empty, trivial⟩,
          fun _ _ _ _ hx => hx⟩
        have hsel := qbe3SelectArgs_vals_any inBufs scrBufs
          (by rw [hin_len, hscr_len]; exact happ) (by omega) P.abi.args.toList
          (by rw [hin_len, hscr_len]; exact nativeAbi_args_in_bounds hwf_abi)
        rw [hin_len] at hsel
        rw [hsel]
        exact hwp0
      · simp [ins3] at hinLen3
  exact ⟨⟨wUnit, wrapNm, Qbe3Layout.in3Scr0.abi, wDom, fun _ _ => True, hwSpec⟩,
    rfl, rfl, rfl, hwDom⟩

/-- Direct zero-axiom `Qbe3WpSingleton` constructor for ANY `opsDet`, `≤ 3`-buffer `NativeProc`
wrapped via `qbe3WrapMod` (covers 1E, 1F, Collatz, and AttestToy with zero caller changes!). -/
public theorem qbe3WpSingleton_of_wrapped {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes}
    (hext : P.unit.mod.externs = [])
    (hdet : P.unit.mod.opsDet = true)
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes) :
    let p := qbe3PackBufs bs P.abi.scratch
    Qbe3WpSingleton (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
      wrapNm p.1 p.2.1 p.2.2 := by
  dsimp only
  obtain ⟨wProc, hmod, hfn, habi, hwDom⟩ := qbe3Wrap_in3Scr0_exists hext hfresh h3 hdom hfit
  have h := qbe3WpSingleton_of_in3Scr0 (P := wProc) (hmod ▸ hext)
    (hmod ▸ qbe3WrapMod_opsDet hdet) habi _ _ _ hwDom hfit
  rwa [hmod, hfn] at h

private theorem nativeProc_returns_of_evalQbe3Wp_wrapped_core {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes} {outs : NativeOutputs}
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes)
    (hwp : let p := qbe3PackBufs bs P.abi.scratch
           Qbe3WpSingleton (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2)
    (hread_outs : let p := qbe3PackBufs bs P.abi.scratch
      let scrBufs := ((qbe3Bufs p.1 p.2.1 p.2.2).take (bs.size + P.abi.scratch.size)).drop bs.size
      ∀ rets m', qbe3ReadOut p.1 p.2.1 p.2.2 rets m' =
        some (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
          wrapNm p.1 p.2.1 p.2.2 hwp) →
        ArenaReadsOuts m' scrBufs P.abi.outs outs) :
    let p := qbe3PackBufs bs P.abi.scratch
    P.Returns (sizedInputs bs)
      ⟨(evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
          wrapNm p.1 p.2.1 p.2.2 hwp).1.toBitVec, outs⟩ := by
  dsimp only
  let b0 := (qbe3PackBufs bs P.abi.scratch).1
  let b1 := (qbe3PackBufs bs P.abi.scratch).2.1
  let b2 := (qbe3PackBufs bs P.abi.scratch).2.2
  let wMod := qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList
  obtain ⟨e, hrun⟩ := evalQbe3Wp_witness wMod wrapNm b0 b1 b2 hwp
  refine ⟨hdom, fun post' hspec' => ?_⟩
  have hwf_abi : P.abi.wellFormed (sizedInputs bs).size = true :=
    hspec'.abi_wellFormed_of_dom hdom
  rw [sizedInputs, Array.size_map] at hwf_abi
  rcases hspec' with ⟨body, hmem, _, _, hwp_call⟩
  have hfn_ne : P.fn ≠ wrapNm := fun heq => hfresh (heq ▸ List.mem_map_of_mem hmem)
  obtain ⟨happ, hin, hscr, hsplit_mem⟩ :=
    packBufs_any_split bs P.abi.scratch h3 qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1)
  have hm := hsplit_mem (qbe3InitMem b0 b1 b2) (qbe3InitMem_arenaMem hfit)
  have hnw_all := qbe3Bufs_noWrap hfit
  let all := (qbe3Bufs b0 b1 b2).take (bs.size + P.abi.scratch.size)
  let inBufs := all.take bs.size
  let scrBufs := all.drop bs.size
  have hnw_in : ArenaNoWrap inBufs := fun q hq =>
    hnw_all q (List.mem_of_mem_take (List.mem_of_mem_take hq))
  have hnw_scr : ArenaNoWrap scrBufs := fun q hq =>
    hnw_all q (List.mem_of_mem_take (List.mem_of_mem_drop hq))
  have hin_len : inBufs.length = bs.size := hin.1.trans (by simp [sizedInputs])
  have hscr_len : scrBufs.length = P.abi.scratch.size := hscr.1
  have hwp0 := hwp_call (sizedInputs bs) hdom inBufs scrBufs hin hscr hnw_in hnw_scr
    (qbe3InitMem b0 b1 b2) hm
  let wEnv := qbe3WrapEnv P.unit wrapNm P.fn bs.size P.abi.args.toList
  have hM_w : ModuleOk wEnv wMod := qbe3WrapMod_moduleOk P.unit hext hfresh hmem
  have hmem_w : (⟨wrapNm, qbe3Sig, [i64], qbe3WrapFunc P.fn bs.size P.abi.args.toList⟩ : Fn) ∈
      wMod.fns := List.mem_append_right _ List.mem_cons_self
  have hargs_vals : vals (qbe3SelectArgs bs.size
      qbe3P0 (BitVec.ofNat 64 b0.size)
      (qbe3P1 b0) (BitVec.ofNat 64 b1.size)
      (qbe3P2 b0 b1) (BitVec.ofNat 64 b2.size) P.abi.args.toList) =
      nativeArgs inBufs scrBufs P.abi.args.toList := by
    have hl0 : b0.data.toList.length = b0.size := Array.length_toList
    have hl1 : b1.data.toList.length = b1.size := Array.length_toList
    have hl2 : b2.data.toList.length = b2.size := Array.length_toList
    rw [← hl0, ← hl1, ← hl2, ← hin_len]
    exact qbe3SelectArgs_vals_any inBufs scrBufs
      (by rw [hin_len, hscr_len]; exact happ) (by omega) P.abi.args.toList
      (by rw [hin_len, hscr_len]; exact nativeAbi_args_in_bounds hwf_abi)
  have hwp_wrap : Func.wp (Env.ofModule wMod wEnv) (qbe3WrapFunc P.fn bs.size P.abi.args.toList)
      (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun rets m' => ∃ outs' : NativeOutputs,
        ArenaReadsOuts m' scrBufs P.abi.outs outs' ∧ post' (sizedInputs bs) ⟨rets.1, outs'⟩)
      (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, qbe3WrapFunc, qbe3Args, wp]
    refine ⟨fun rets m' => ∃ outs', ArenaReadsOuts m' scrBufs P.abi.outs outs' ∧
        post' (sizedInputs bs) ⟨rets.1, outs'⟩,
      fun _ _ _ _ => False,
      ⟨List.mem_append_left _ (List.mem_map.mpr
        ⟨⟨P.fn, nativeSig P.abi.args.toList, [i64], body⟩, List.mem_append_left _ hmem, rfl⟩),
        Or.inl ⟨hfn_ne, Or.inr ⟨body, hmem, ?_⟩⟩⟩,
      fun ⟨_, ()⟩ _ hq => hq,
      fun _ _ _ _ hx => hx⟩
    rw [hargs_vals]
    exact hwp0
  let fm := FlatModule.ofModule wMod
  have hlook := lookupFnLinear_of_mem (FlatModule.ofModule_refines wMod) hM_w.nodup hmem_w
  unfold interpQbe3Call at hrun
  rw [hlook] at hrun
  dsimp only at hrun
  have hrenorm := Func.renorm_spec (qbe3WrapFunc_wf P.fn bs.size P.abi.args.toList) hwp_wrap
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  have hEnv := flatEnv_sound_of_moduleOk hM_w hext (FlatModule.ofModule_refines wMod)
  have hok := specInterpFlat_sound fm (Env.ofModule wMod wEnv) hEnv (2 ^ e) _ _ [] []
    (pushTup (qbe3Args b0 b1 b2) []) (reifyFunc (qbe3WrapFunc P.fn bs.size P.abi.args.toList))
    (qbe3InitMem b0 b1 b2) .nil hrenorm
  cases hs : specInterpFlat fm (2 ^ e) [] (pushTup (qbe3Args b0 b1 b2) [])
      (reifyFunc (qbe3WrapFunc P.fn bs.size P.abi.args.toList)) (qbe3InitMem b0 b1 b2) with
  | outOfFuel | ub | exit _ _ _ => rw [hs] at hrun; cases hrun
  | ok rets m' =>
    rw [hs] at hrun hok
    dsimp only [SpecOk] at hok
    dsimp only at hrun
    obtain ⟨outs', hreads', hpost'⟩ := hok
    have hreads_ours := hread_outs rets m' hrun
    have houts_eq := ArenaReadsOuts.unique hreads_ours hreads'
    subst houts_eq
    have hrc_eq : (evalQbe3Wp wMod wrapNm b0 b1 b2 hwp).1.toBitVec = rets.1 := by
      unfold qbe3ReadOut at hrun
      cases h0 : m'.loadBytes qbe3P0 b0.size <;>
        cases h1 : m'.loadBytes (qbe3P1 b0) b1.size <;>
        cases h2 : m'.loadBytes (qbe3P2 b0 b1) b2.size <;>
        simp only [h0, h1, h2] at hrun
      · cases hrun
      · cases hrun
      · cases hrun
      · cases hrun
      · cases hrun
      · cases hrun
      · cases hrun
      · exact congrArg (fun x : Qbe3Out => x.1.toBitVec) (Option.some.inj hrun).symm
    rw [hrc_eq]
    exact hpost'

/-- Zero-axiom `NativeProc.Returns` bridge for ANY wrapped `≤ 3`-buffer `NativeProc` with
`P.abi.outs = #[]` (1E: `elabAig`, `mulCut`, `maskCover`; Collatz; AttestToy). -/
public theorem nativeProc_returns_of_evalQbe3Wp_wrapped_noOut {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (houts : P.abi.outs = #[])
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes)
    (hwp : let p := qbe3PackBufs bs P.abi.scratch
           Qbe3WpSingleton (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2)
    (hrc : let p := qbe3PackBufs bs P.abi.scratch
           (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2 hwp).1 = rc) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  have hret := nativeProc_returns_of_evalQbe3Wp_wrapped_core (outs := sizedOutputs #[])
    hext hfresh h3 hdom hfit hwp (fun _ _ _ => by
      have h0 : sizedOutputs #[] = #[] := by simp [sizedOutputs]
      rw [houts, h0]
      exact ArenaReadsOuts.empty)
  dsimp only at hrc hret
  rwa [hrc] at hret

private theorem loadBytes_prefix_wrap {m : Mem 64} {a : BitVec 64} {n len : Nat}
    {bs : List UInt8} (hle : len ≤ n) (h : m.loadBytes a n = some bs) :
    m.loadBytes a len = some (bs.take len) := by
  have haux : ∀ (xs ys : List (Option UInt8)) (r : List UInt8),
      (xs ++ ys).mapM id = some r →
      ∃ r1, xs.mapM id = some r1 ∧ r.take xs.length = r1 := by
    intro xs
    induction xs with
    | nil => intro _ _ _; exact ⟨[], rfl, rfl⟩
    | cons ox rest ih =>
      intro ys r h1
      simp only [List.cons_append, List.mapM_cons, id_eq, Option.bind_eq_bind] at h1
      cases ox with
      | none => simp at h1
      | some x =>
        simp only [Option.bind_some] at h1
        cases htl : List.mapM id (rest ++ ys) with
        | none => rw [htl] at h1; simp at h1
        | some tl =>
          rw [htl] at h1; cases h1
          obtain ⟨r1, hr1, htk⟩ := ih ys tl htl
          refine ⟨x :: r1, ?_, ?_⟩
          · simp only [List.mapM_cons, id_eq, hr1]; rfl
          · simp [htk]
  rw [mem_loadBytes_def] at h ⊢
  have hrng : List.range n = List.range len ++ (List.range n).drop len := by
    have ht : (List.range n).take len = List.range len := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hle]
      · intro i hi1 _; simp
    rw [← ht, List.take_append_drop]
  rw [hrng, List.map_append] at h
  obtain ⟨r1, hr1, htk⟩ := haux _ _ bs h
  have hlen : ((List.range len).map (fun i => m.get? (a + BitVec.ofNat 64 i))).length = len := by
    simp
  rw [hlen] at htk
  rw [hr1, htk]

/-- Zero-axiom `NativeProc.Returns` bridge for ANY wrapped `≤ 3`-buffer `NativeProc` with 1 scratch
output slice `#[(0, outLen)]` at scratch buffer `0` (covering `toyWriteProc` at slot 0,
`sha256HashProc` at slot 1, and `Curve25519Limbs.{mul4x4,addMod25519,subMod25519}Proc` at slot 2!).
-/
public theorem nativeProc_returns_of_evalQbe3Wp_wrapped_out1 {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes} {outLen w : Nat} {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (houts : P.abi.outs = #[(0, outLen)])
    (hscr0 : P.abi.scratch[0]? = some w)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : let p := qbe3PackBufs bs P.abi.scratch
           Qbe3WpSingleton (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2)
    (hrc : let p := qbe3PackBufs bs P.abi.scratch
           (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2 hwp).1 = rc)
    (hbuf : let p := qbe3PackBufs bs P.abi.scratch
            qbe3OutBuf (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
              wrapNm p.1 p.2.1 p.2.2 hwp) bs.size = paddedByteArray pfxLen pfxNat w)
    (hmod : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  have hscr_pos : 0 < P.abi.scratch.size := by
    cases hs : P.abi.scratch[0]? with
    | none => rw [hs] at hscr0; cases hscr0
    | some _ => exact (Array.getElem?_eq_some_iff.mp hs).1
  have hbs_lt : bs.size < 3 := by omega
  have hslot_sz : (qbe3PackSlot bs P.abi.scratch bs.size).size = w := by
    unfold qbe3PackSlot
    have hnot : ¬ bs.size < bs.size := Nat.lt_irrefl _
    simp only [hnot, ↓reduceDIte, Nat.sub_self, hscr0, zeroByteArray_size]
  have hret := nativeProc_returns_of_evalQbe3Wp_wrapped_core
    (outs := sizedOutputs #[⟨outLen, outNat⟩]) hext hfresh h3 hdom hfit hwp fun rets m' hread => by
      let b0 := (qbe3PackBufs bs P.abi.scratch).1
      let b1 := (qbe3PackBufs bs P.abi.scratch).2.1
      let b2 := (qbe3PackBufs bs P.abi.scratch).2.2
      rw [houts]
      have h1_out : sizedOutputs #[⟨outLen, outNat⟩] = #[(SizedBytes.mk outLen outNat).toList] := by
        simp [sizedOutputs]
      rw [h1_out]
      apply ArenaReadsOuts.singleton
      change qbe3ReadOut b0 b1 b2 rets m' = _ at hread
      unfold qbe3ReadOut at hread
      cases h0 : m'.loadBytes qbe3P0 b0.size <;>
        cases h1 : m'.loadBytes (qbe3P1 b0) b1.size <;>
        cases h2 : m'.loadBytes (qbe3P2 b0 b1) b2.size <;>
        simp only [h0, h1, h2] at hread
      · cases hread
      · cases hread
      · cases hread
      · cases hread
      · cases hread
      · cases hread
      · cases hread
      · rename_i r0 r1 r2
        have hres_eq := Option.some.inj hread
        have hscr_ptr :
            (((qbe3Bufs b0 b1 b2).take (bs.size + P.abi.scratch.size)).drop bs.size).getD 0
              (0#64, []) = (qbe3Bufs b0 b1 b2)[bs.size]'(by simp [qbe3Bufs]; omega) := by
          have hlen_drop :
              (((qbe3Bufs b0 b1 b2).take (bs.size + P.abi.scratch.size)).drop bs.size).length =
              P.abi.scratch.size := by
            rw [List.length_drop, List.length_take]
            have h3b : (qbe3Bufs b0 b1 b2).length = 3 := rfl
            omega
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 0 < _), Option.getD_some,
            List.getElem_drop, List.getElem_take]
          simp
        rw [hscr_ptr]
        unfold qbe3Bufs
        rw [list3_getElem_fst]
        rcases hbs_val : bs.size with _ | _ | _ | k
        · have hb0_sz : b0.size = w := by simpa [b0, qbe3PackBufs, hbs_val] using hslot_sz
          have hb0_eq : (⟨r0.toArray⟩ : ByteArray) = paddedByteArray pfxLen pfxNat w := by
            have := congrArg (fun x : Qbe3Out => qbe3OutBuf x 0) hres_eq
            simpa [qbe3OutBuf, hbs_val] using this.trans (by simpa [hbs_val] using hbuf)
          have hr0_eq : r0 = (paddedByteArray pfxLen pfxNat w).data.toList := by
            simpa using congrArg (fun ba : ByteArray => ba.data.toList) hb0_eq
          rw [hb0_sz] at h0
          have hpref := loadBytes_prefix_wrap hle h0
          rw [hr0_eq, paddedByteArray_take_eq_sizedBytes pfxLen pfxNat w outLen outNat hle hmod]
            at hpref
          exact hpref
        · have hb1_sz : b1.size = w := by simpa [b1, qbe3PackBufs, hbs_val] using hslot_sz
          have hb1_eq : (⟨r1.toArray⟩ : ByteArray) = paddedByteArray pfxLen pfxNat w := by
            have := congrArg (fun x : Qbe3Out => qbe3OutBuf x 1) hres_eq
            simpa [qbe3OutBuf, hbs_val] using this.trans (by simpa [hbs_val] using hbuf)
          have hr1_eq : r1 = (paddedByteArray pfxLen pfxNat w).data.toList := by
            simpa using congrArg (fun ba : ByteArray => ba.data.toList) hb1_eq
          rw [hb1_sz] at h1
          have hpref := loadBytes_prefix_wrap hle h1
          rw [hr1_eq, paddedByteArray_take_eq_sizedBytes pfxLen pfxNat w outLen outNat hle hmod]
            at hpref
          exact hpref
        · have hb2_sz : b2.size = w := by simpa [b2, qbe3PackBufs, hbs_val] using hslot_sz
          have hb2_eq : (⟨r2.toArray⟩ : ByteArray) = paddedByteArray pfxLen pfxNat w := by
            have := congrArg (fun x : Qbe3Out => qbe3OutBuf x 2) hres_eq
            simpa [qbe3OutBuf, hbs_val] using this.trans (by simpa [hbs_val] using hbuf)
          have hr2_eq : r2 = (paddedByteArray pfxLen pfxNat w).data.toList := by
            simpa using congrArg (fun ba : ByteArray => ba.data.toList) hb2_eq
          rw [hb2_sz] at h2
          have hpref := loadBytes_prefix_wrap hle h2
          rw [hr2_eq, paddedByteArray_take_eq_sizedBytes pfxLen pfxNat w outLen outNat hle hmod]
            at hpref
          exact hpref
        · omega
  dsimp only at hrc hret
  rwa [hrc] at hret

/-- All-zero `zeroByteArray w` sibling of `nativeProc_returns_of_evalQbe3Wp_wrapped_out1`. -/
public theorem nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero {P : NativeProc} {wrapNm : Sym}
    {bs : Array SizedBytes} {outLen w : Nat} {rc : UInt64} {outNat : Nat}
    (hext : P.unit.mod.externs = [])
    (hfresh : wrapNm ∉ P.unit.mod.fns.map Fn.name)
    (houts : P.abi.outs = #[(0, outLen)])
    (hscr0 : P.abi.scratch[0]? = some w)
    (h3 : bs.size + P.abi.scratch.size ≤ 3)
    (hdom : P.dom (sizedInputs bs) = true)
    (hfit : let p := qbe3PackBufs bs P.abi.scratch
            p.1.size + p.2.1.size + p.2.2.size ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : let p := qbe3PackBufs bs P.abi.scratch
           Qbe3WpSingleton (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2)
    (hrc : let p := qbe3PackBufs bs P.abi.scratch
           (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
             wrapNm p.1 p.2.1 p.2.2 hwp).1 = rc)
    (hbuf : let p := qbe3PackBufs bs P.abi.scratch
            qbe3OutBuf (evalQbe3Wp (qbe3WrapMod P.unit.mod wrapNm P.fn bs.size P.abi.args.toList)
              wrapNm p.1 p.2.1 p.2.2 hwp) bs.size = zeroByteArray w)
    (hmod : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    P.Returns (sizedInputs bs) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ :=
  nativeProc_returns_of_evalQbe3Wp_wrapped_out1 hext hfresh houts hscr0 h3 hdom hfit hle
    hwp hrc (hbuf.trans (zeroByteArray_eq_paddedByteArray_zero w))
    (mod_one_shift_zero_eq_zero outLen outNat hmod)

/-! ## 3. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1_zero
#assert_std3 qbe3SelectArgs
#assert_std3 qbe3WrapFunc
#assert_std3 qbe3WrapMod
#assert_std3 qbe3OutBuf
#assert_std3 qbe3PackSlot
#assert_std3 qbe3PackBufs
#assert_std3 qbe3WrapMod_opsDet
#assert_std3 qbe3WrapMod_noStackAlloc
#assert_std3 qbe3Wrap_in3Scr0_exists
#assert_std3 qbe3WpSingleton_of_wrapped
#assert_std3 nativeProc_returns_of_evalQbe3Wp_wrapped_noOut
#assert_std3 nativeProc_returns_of_evalQbe3Wp_wrapped_out1
#assert_std3 nativeProc_returns_of_evalQbe3Wp_wrapped_out1_zero

end LeanQbe.T.Native
