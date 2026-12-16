/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `chp_find_ks` (`Proofs.Ssl.Tls13Server.chp_find_ks`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private def ksOptAt (ptr : BitVec 64) : Option (List UInt8) → Mem 64 → Prop
  | some bs => Eq (bs.At ptr)
  | none => emp

private def ksSlot (ptr : BitVec 64) (sz : Nat) (isOk : Bool)
    (fin opt : Option (List UInt8)) : Mem 64 → Prop :=
  if ptr = 0#64 then emp
  else if isOk then
    if !fin.isSome then emp
    else match opt with | some bs => Eq (bs.At ptr) | none => region ptr sz
  else region ptr sz

private theorem sep_eq_frame {P F : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ F) m) :
    ∃ mF, F mF ∧ (P ⋆ Eq mF) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨m2, h2, sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩⟩

private theorem sep_of_eq_frame {P F : Mem 64 → Prop} {m mF : Mem 64}
    (hF : F mF) (h : (P ⋆ Eq mF) m) : (P ⋆ F) m := by
  obtain ⟨m1, _, hu, hd, h1, rfl⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, mF, hu, hd, h1, hF⟩

private theorem inter_ro_empty_of_region_upd {a : BitVec 64} {n : Nat} {m0 m1 mF r : Mem 64}
    (h0 : (region a n ⋆ Eq mF) m0) (h1 : (region a n ⋆ Eq mF) m1)
    (hd : m0.inter r = ∅) : m1.inter r = ∅ := by
  obtain ⟨m0a, _, hu0, _, ⟨b0, hb0, rfl⟩, rfl⟩ := sep_iff.mp h0
  obtain ⟨m1a, _, hu1, _, ⟨b1, hb1, rfl⟩, rfl⟩ := sep_iff.mp h1
  rw [← hu1]
  exact inter_union_empty
    (at_inter_empty_of_len_eq (hb0.trans hb1.symm) (inter_of_union_left (hu0 ▸ hd)))
    (inter_of_union_right (hu0 ▸ hd))

private theorem array_i16_of_region32 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 32 ⋆ F) m) :
    ∃ arr : List (BitVec 16), arr.length = 16 ∧ (array (t := i16) p arr ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  obtain ⟨arr, hl, harr⟩ := region_to_array_bits (b := 2) p 16 (by decide) hm1
  exact ⟨arr, hl, sep_iff.mpr ⟨m1, m2, hu, hd, harr, hm2⟩⟩

private theorem array_i16_to_region32 {p : BitVec 64} {arr : List (BitVec 16)}
    {F : Mem 64 → Prop} {m : Mem 64} (hl : arr.length = 16)
    (hm : (array (t := i16) p arr ⋆ F) m) : (region p 32 ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  have hr := array_to_region (t := i16) (a := p) (xs := arr) (by simp [hl, Ty.bytes, Ty.size]) hm1
  simp only [hl, Ty.bytes, Ty.size] at hr
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, hm2⟩

private theorem list_contains_drop_step {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (j : Nat) (x : α) (hj : j < xs.length) :
    (xs.drop j).contains x = (xs[j] == x || (xs.drop (j + 1)).contains x) := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [List.contains_cons]
  have hcomm : (x == xs[j]) = (xs[j] == x) := by
    by_cases h : xs[j] = x
    · subst h; simp
    · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  rw [hcomm]

private theorem list_take_set_append {α : Type} (xs : List α) (n : Nat) (v : α)
    (hn : n < xs.length) :
    (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_set]
    by_cases hi : i < n
    · have hne : n ≠ i := by omega
      have hlenT : (xs.take n).length = n := List.length_take_of_le (by omega)
      rw [ite_eq_right hne, List.getElem_append_left (by omega : i < (xs.take n).length),
        List.getElem_take]
    · have heq : i = n := by simp only [List.length_take, List.length_set] at h1; omega
      subst heq
      have hlenT : (xs.take i).length = i := List.length_take_of_le (by omega)
      rw [ite_eq_left rfl, List.getElem_append_right (by omega : (xs.take i).length ≤ i)]
      simp [hlenT]

private theorem join_group_ks {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {as : List Ty} {Q : Post rs} {X : XPost}
    {body : Tup Cont [as] → Tup Val as → Expr Val Cont rs}
    {entry : Tup Cont [as] → Expr Val Cont rs} {m : Mem 64}
    (P : Tup Val as → Mem 64 → Prop)
    (hbody : ∀ (Js : Tup Cont [as]) xs m', P xs m' → wpRoInd ro Γ Ψ Q X (body Js xs) m')
    (hentry : ∀ (Js : Tup Cont [as]), (∀ xs m', P xs m' → Js.fst xs m') →
      wpRoInd ro Γ Ψ Q X (entry Js) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m := by
  dsimp only [wpRoInd]; intro Js hc
  exact hentry Js fun xs m' hP => hc.1 xs m' (hbody Js xs m' hP)

private theorem ks_slot_to_region {ptr : BitVec 64} {sz : Nat} {isOk : Bool}
    {fin opt : Option (List UInt8)} {F : Mem 64 → Prop} {m : Mem 64}
    (hnn : ptr ≠ 0#64) (hFin : isOk = true → fin.isSome = true)
    (hoptL : ∀ x, opt = some x → x.length = sz)
    (hm : (ksSlot ptr sz isOk fin opt ⋆ F) m) : (region ptr sz ⋆ F) m := by
  dsimp only [ksSlot] at hm; rw [ite_eq_right hnn] at hm
  by_cases hok : isOk = true
  · simp only [hok, hFin hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
    cases opt with
    | none => exact hm
    | some x => dsimp only at hm; have := hoptL x rfl; framecalc using hm
  · rw [ite_eq_right hok] at hm; exact hm

private theorem ks_bytes_to_slot {ptr : BitVec 64} {sz : Nat} {isOk : Bool}
    {fin : Option (List UInt8)} {val : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hnn : ptr ≠ 0#64) (hFin : isOk = true → fin.isSome = true) (hvalL : val.length = sz)
    (hm : (Eq (val.At ptr) ⋆ F) m) : (ksSlot ptr sz isOk fin (some val) ⋆ F) m := by
  dsimp only [ksSlot]; rw [ite_eq_right hnn]
  by_cases hok : isOk = true
  · simp only [hok, hFin hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hm
  · rw [ite_eq_right hok]; framecalc using hm

private theorem ks_br_slice {ro : RoState} {P R : Mem 64 → Prop} {m0 m mRest : Mem 64}
    {p kp : BitVec 64} {bs : List UInt8} {n : Nat}
    (hfit : kp.toNat + 4 + n ≤ bs.length) (hbsMax : bs.length < 2 ^ 64)
    (hkp4NoOv : (kp + 4#64).toNat = kp.toNat + 4)
    (hRest : (P ⋆ R) mRest) (hDm : m0.inter ro.mem = ∅ → m.inter ro.mem = ∅)
    (hBr : BytesReadableDisj ro R m0 p bs) :
    BytesReadableDisj ro (Eq mRest) m (p + (kp + 4#64)) ((bs.drop (kp.toNat + 4)).take n) := by
  have hSl := bytesReadableDisj_slice (off := kp.toNat + 4) (n := n) hfit hbsMax hBr
  rw [show p + BitVec.ofNat 64 (kp.toNat + 4) = p + (kp + 4#64) by
    rw [← hkp4NoOv, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hSl
  rcases hSl with hL | ⟨hd0, R_ro, hro⟩
  · left; intro mr hmr; subst hmr
    obtain ⟨mP, mR, hu, hd, _, hR⟩ := sep_iff.mp hRest
    obtain ⟨R', hR'⟩ := hL mR hR
    exact ⟨Eq mP ⋆ R', by have h1 := sep_iff.mpr ⟨mP, mR, hu, hd, rfl, hR'⟩; fperm h1⟩
  · exact Or.inr ⟨hDm hd0, R_ro, hro⟩

private theorem ks_pre_unpack (ro : RoState) (p kl outX outP ksFlags : BitVec 64)
    (bs : List UInt8) (f0 f1 : BitVec 8) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32])
    (hBody : match chpFindKsPure bs with
      | .err code =>
        ((if outX = 0#64 then emp else region outX 32) ⋆
         (if outP = 0#64 then emp else region outP 65) ⋆
         cell (t := i8) ksFlags f0 ⋆ cell (t := i8) (ksFlags + 1#64) f1 ⋆ R) m ∧
        (kl ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
        ∀ (f0' f1' : BitVec 8) m',
          ((if outX = 0#64 then emp else region outX 32) ⋆
           (if outP = 0#64 then emp else region outP 65) ⋆
           cell (t := i8) ksFlags f0' ⋆ cell (t := i8) (ksFlags + 1#64) f1' ⋆ R) m' →
          Q (code, ()) m'
      | .ok ox op =>
        ((if outX = 0#64 ∨ !ox.isSome then emp else region outX 32) ⋆
         (if outP = 0#64 ∨ !op.isSome then emp else region outP 65) ⋆
         cell (t := i8) ksFlags f0 ⋆ cell (t := i8) (ksFlags + 1#64) f1 ⋆ R) m ∧
        (kl ≠ 0#64 → BytesReadableDisj ro R m p bs) ∧
        ∀ m',
          ((if outX = 0#64 then emp else match ox with | some x => Eq (x.At outX) | none => emp) ⋆
           (if outP = 0#64 then emp else match op with | some p2 => Eq (p2.At outP) | none => emp) ⋆
           cell (t := i8) ksFlags (if ox.isSome then 1#8 else f0) ⋆
           cell (t := i8) (ksFlags + 1#64) (if op.isSome then 1#8 else f1) ⋆ R) m' →
          Q (1#32, ()) m') :
    let isOk : Bool := match chpFindKsPure bs with | .ok _ _ => true | .err _ => false
    let oxFin := match chpFindKsPure bs with | .ok ox _ => ox | .err _ => none
    let opFin := match chpFindKsPure bs with | .ok _ op => op | .err _ => none
    (ksSlot outX 32 isOk oxFin none ⋆ ksSlot outP 65 isOk opFin none ⋆
      cell (t := i8) ksFlags f0 ⋆ cell (t := i8) (ksFlags + 1#64) f1 ⋆ R) m ∧
    (kl ≠ 0#64 → BytesReadableDisj ro R m p bs) := by
  dsimp only
  cases hres : chpFindKsPure bs with
  | err code =>
    rw [hres] at hBody
    simp only [ksSlot, Bool.false_eq_true, ↓reduceIte]; exact ⟨hBody.1, hBody.2.1⟩
  | ok ox op =>
    rw [hres] at hBody
    have hx : ksSlot outX 32 true ox none =
        (if outX = 0#64 ∨ !ox.isSome then emp else region outX 32) := by
      dsimp only [ksSlot]; by_cases h0 : outX = 0#64 <;> cases ox <;> simp [h0]
    have hp : ksSlot outP 65 true op none =
        (if outP = 0#64 ∨ !op.isSome then emp else region outP 65) := by
      dsimp only [ksSlot]; by_cases h0 : outP = 0#64 <;> cases op <;> simp [h0]
    rw [hx, hp]; exact ⟨hBody.1, hBody.2.1⟩

private theorem ks_exit_err_aux (outX outP ksFlags pSeen : BitVec 64)
    (f0c f1c : BitVec 8) (seenArr : List (BitVec 16))
    (ox op oxFin opFin : Option (List UInt8)) (R : Mem 64 → Prop) (ml : Mem 64)
    (Q : Post [i32]) (code : BitVec 32) (hArrL : seenArr.length = 16)
    (hml : (ksSlot outX 32 false oxFin ox ⋆ ksSlot outP 65 false opFin op ⋆
      cell (t := i8) ksFlags f0c ⋆ cell (t := i8) (ksFlags + 1#64) f1c ⋆
      array (t := i16) pSeen seenArr ⋆ R) ml)
    (hQ : ∀ m', ((if outX = 0#64 then emp else region outX 32) ⋆
      (if outP = 0#64 then emp else region outP 65) ⋆
      cell (t := i8) ksFlags f0c ⋆ cell (t := i8) (ksFlags + 1#64) f1c ⋆ R) m' →
      Q (code, ()) m') :
    ∃ m', (Eq m' ⋆ region pSeen 32) ml ∧ Q (code, ()) m' := by
  simp only [ksSlot, Bool.false_eq_true, ↓reduceIte] at hml
  have hreg32 := array_i16_to_region32 hArrL (m := ml) (by fperm hml)
  exact stackalloc_exit
    (H := (if outX = 0#64 then emp else region outX 32) ⋆
      (if outP = 0#64 then emp else region outP 65) ⋆
      cell (t := i8) ksFlags f0c ⋆ cell (t := i8) (ksFlags + 1#64) f1c ⋆ R)
    (by framecalc using hreg32) hQ

private theorem ks_exit_ok_aux (outX outP ksFlags pSeen : BitVec 64)
    (f0 f1 f0c f1c : BitVec 8) (seenArr : List (BitVec 16))
    (ox op : Option (List UInt8)) (R : Mem 64 → Prop) (ml : Mem 64) (Q : Post [i32])
    (hArrL : seenArr.length = 16)
    (hf0c : f0c = if ox.isSome then 1#8 else f0) (hf1c : f1c = if op.isSome then 1#8 else f1)
    (hml : (ksSlot outX 32 true ox ox ⋆ ksSlot outP 65 true op op ⋆
      cell (t := i8) ksFlags f0c ⋆ cell (t := i8) (ksFlags + 1#64) f1c ⋆
      array (t := i16) pSeen seenArr ⋆ R) ml)
    (hQ : ∀ m', ((if outX = 0#64 then emp else ksOptAt outX ox) ⋆
      (if outP = 0#64 then emp else ksOptAt outP op) ⋆
      cell (t := i8) ksFlags (if ox.isSome then 1#8 else f0) ⋆
      cell (t := i8) (ksFlags + 1#64) (if op.isSome then 1#8 else f1) ⋆ R) m' →
      Q (1#32, ()) m') :
    ∃ m', (Eq m' ⋆ region pSeen 32) ml ∧ Q (1#32, ()) m' := by
  have hx : ksSlot outX 32 true ox ox = (if outX = 0#64 then emp else ksOptAt outX ox) := by
    dsimp only [ksSlot]; by_cases h0 : outX = 0#64 <;> cases ox <;> simp [h0, ksOptAt]
  have hp : ksSlot outP 65 true op op = (if outP = 0#64 then emp else ksOptAt outP op) := by
    dsimp only [ksSlot]; by_cases h0 : outP = 0#64 <;> cases op <;> simp [h0, ksOptAt]
  rw [hx, hp, hf0c, hf1c] at hml
  have hreg32 := array_i16_to_region32 hArrL (m := ml) (by fperm hml)
  exact stackalloc_exit
    (H := (if outX = 0#64 then emp else ksOptAt outX ox) ⋆
      (if outP = 0#64 then emp else ksOptAt outP op) ⋆
      cell (t := i8) ksFlags (if ox.isSome then 1#8 else f0) ⋆
      cell (t := i8) (ksFlags + 1#64) (if op.isSome then 1#8 else f1) ⋆ R)
    (by fperm hreg32) hQ

private theorem ks_upd_flag_goal {a : BitVec 64} {v : BitVec 8} {F G : Mem 64 → Prop}
    {mF mx : Mem 64} (hRest : F mF) (hImp : ∀ m', (cell (t := i8) a v ⋆ F) m' → G m')
    (hmx : (cell (t := i8) a v ⋆ Eq mF) mx) : G mx :=
  hImp mx (sep_of_eq_frame hRest hmx)

private theorem ks_step_memcpy_opt {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p kp outPtr : BitVec 64} {sz : Nat} {isOk : Bool}
    {fin opt : Option (List UInt8)} {bs : List UInt8}
    {dArg sArg nArg : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    {Rest R : Mem 64 → Prop} {m0 m4 : Mem 64}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hnn : outPtr ≠ 0#64) (hdst : dArg.val = outPtr) (hsrc : sArg.val = p + (kp + 4#64))
    (hlen : nArg.val.toNat = sz) (hfit : kp.toNat + 4 + sz ≤ bs.length)
    (hbsMax : bs.length < 2 ^ 64) (hkp4NoOv : (kp + 4#64).toNat = kp.toNat + 4)
    (hFin : isOk = true → fin.isSome = true) (hoptL : ∀ x, opt = some x → x.length = sz)
    (hm4 : (ksSlot outPtr sz isOk fin opt ⋆ Rest ⋆ R) m4)
    (hDm4 : m0.inter ro.mem = ∅ → m4.inter ro.mem = ∅)
    (hBr0 : BytesReadableDisj ro R m0 p bs)
    (hk : ∀ m5, (m0.inter ro.mem = ∅ → m5.inter ro.mem = ∅) →
      (ksSlot outPtr sz isOk fin (some ((bs.drop (kp.toNat + 4)).take sz)) ⋆ Rest ⋆ R) m5 →
      wpRoInd ro Γ Ψ Q X (k ()) m5) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
      (dArg, sArg, nArg, ()) k) m4 := by
  have hBsL : ((bs.drop (kp.toNat + 4)).take sz).length = sz := by
    rw [List.length_take, List.length_drop]; omega
  have hReg := ks_slot_to_region hnn hFin hoptL (by fperm hm4 : (ksSlot outPtr sz isOk fin opt ⋆
    (Rest ⋆ R)) m4)
  obtain ⟨mRest, hRest, hm0', hstep⟩ := sep_preserve_ro_disj (roMem := ro.mem) hReg
  have hBrSl := ks_br_slice hfit hbsMax hkp4NoOv hRest hDm4 hBr0
  refine ⟨fun _ m' => (Eq (((bs.drop (kp.toNat + 4)).take sz).At outPtr) ⋆ Eq mRest) m', X,
    hMemcpy _ m4 _ X (Or.inr (Or.inr ⟨_, Eq mRest, by rw [hlen, hBsL],
      by rw [hdst, hlen]; exact hm0', by rw [hsrc]; exact hBrSl,
      fun _ hm' => by rw [hdst] at hm'; exact hm'⟩)),
    fun ⟨⟩ m5 hm5 => ?_, fun _ _ _ _ h => h⟩
  dsimp only at hm5
  obtain ⟨hm5', hDm5⟩ := hstep _ m5 hBsL hm5
  exact hk m5 (fun hd => hDm5 (hDm4 hd)) (by
    have h1 := ks_bytes_to_slot hnn hFin hBsL (by fperm hm5' :
      (Eq (((bs.drop (kp.toNat + 4)).take sz).At outPtr) ⋆ (Rest ⋆ R)) m5)
    fperm h1)

private theorem ks_step_unfold (bs : List UInt8) (kl kp : BitVec 64) (seen : List (BitVec 16))
    (ox op : Option (List UInt8)) (hLt : kp.toNat < bs.length) (hLe : kl.toNat = bs.length)
    (h4 : ¬ kp.toNat + 4 > bs.length) :
    chpFindKsGo bs (kl.toNat - kp.toNat) kp.toNat seen ox op =
      let grp := beU16 bs kp.toNat; let klen := (beU16 bs (kp.toNat + 2)).toNat
      let kp' := kp.toNat + 4
      if klen == 0 || kp' + klen > bs.length then .err (-50#32)
      else if seen.contains grp then .err (-47#32)
      else
        let seen' := if seen.length < 16 then seen ++ [grp] else seen
        if grp == 0x001d#16 then
          if klen != 32 then .err (-47#32)
          else chpFindKsGo bs (kl.toNat - kp.toNat - 1) (kp' + klen) seen'
            (some ((bs.drop kp').take 32)) op
        else if grp == 0x0017#16 then
          if klen != 65 then .err (-47#32)
          else chpFindKsGo bs (kl.toNat - kp.toNat - 1) (kp' + klen) seen'
            ox (some ((bs.drop kp').take 65))
        else chpFindKsGo bs (kl.toNat - kp.toNat - 1) (kp' + klen) seen' ox op := by
  conv => lhs; rw [show kl.toNat - kp.toNat = (kl.toNat - kp.toNat - 1) + 1 by omega]
  conv => lhs; unfold chpFindKsGo
  simp only [hLt, h4, ↓reduceIte]

set_option maxHeartbeats 400000 in
public theorem chp_find_ks_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, chpFindKsSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ chp_find_ks_body xs m Q X := by
  rintro ⟨p, kl, outX, outP, ksFlags, ⟨⟩⟩ m Q X ⟨bs, f0, f1, R, hbsL, hklMax, hBody⟩
  have hbsMax : bs.length < 2 ^ 64 := by rw [hbsL]; exact kl.isLt
  let isOk : Bool := match chpFindKsPure bs with | .ok _ _ => true | .err _ => false
  let oxFin := match chpFindKsPure bs with | .ok ox _ => ox | .err _ => none
  let opFin := match chpFindKsPure bs with | .ok _ op => op | .err _ => none
  obtain ⟨hm0, hBr0⟩ := ks_pre_unpack ro p kl outX outP ksFlags bs f0 f1 R m Q hBody
  dsimp only [Func.wpRoInd, chp_find_ks_body]
  refine ⟨⟨by decide, by decide, by decide⟩,
    fun pSeen bsSeen _ hlSeen hSeenRo m1 hm1Eq done hd => ?_⟩
  have hm1 : (ksSlot outX 32 isOk oxFin none ⋆ ksSlot outP 65 isOk opFin none ⋆
      cell (t := i8) ksFlags f0 ⋆ cell (t := i8) (ksFlags + 1#64) f1 ⋆ R ⋆ region pSeen 32) m1 := by
    have h := sep_of_eq_m hm0 hm1Eq; framecalc using h
  have hExitErr : ∀ code f0c f1c (seenArr : List (BitVec 16)) (ox op : Option (List UInt8)) ml,
      chpFindKsPure bs = .err code → seenArr.length = 16 →
      (ksSlot outX 32 isOk oxFin ox ⋆ ksSlot outP 65 isOk opFin op ⋆
        cell (t := i8) ksFlags f0c ⋆ cell (t := i8) (ksFlags + 1#64) f1c ⋆
        array (t := i16) pSeen seenArr ⋆ R) ml →
      ∃ m', (Eq m' ⋆ region pSeen 32) ml ∧ Q (code, ()) m' := by
    intro code f0c f1c seenArr ox op ml hres hArrL hml
    rw [hres] at hBody; have hF : isOk = false := by simp [isOk, hres]
    rw [hF] at hml
    exact ks_exit_err_aux outX outP ksFlags pSeen f0c f1c seenArr ox op oxFin opFin R ml Q code
      hArrL hml (hBody.2.2 f0c f1c)
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun n (kp, nGrps, ()) ml =>
    kp.toNat ≤ kl.toNat ∧ n = kl.toNat - kp.toNat ∧ nGrps.toNat ≤ 16 ∧
    (m.inter ro.mem = ∅ → ml.inter ro.mem = ∅) ∧
    ∃ (seenArr : List (BitVec 16)) (ox op : Option (List UInt8)) (f0c f1c : BitVec 8),
      seenArr.length = 16 ∧ (∀ x, ox = some x → x.length = 32) ∧
      (∀ p2, op = some p2 → p2.length = 65) ∧
      f0c = (if ox.isSome then 1#8 else f0) ∧ f1c = (if op.isSome then 1#8 else f1) ∧
      chpFindKsGo bs n kp.toNat (seenArr.take nGrps.toNat) ox op = chpFindKsPure bs ∧
      (ksSlot outX 32 isOk oxFin ox ⋆ ksSlot outP 65 isOk opFin op ⋆
        cell (t := i8) ksFlags f0c ⋆ cell (t := i8) (ksFlags + 1#64) f1c ⋆
        array (t := i16) pSeen seenArr ⋆ R) ml
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wpRoInd_loop_group _ _ Inv ?_ (fun Js hJ => by
        rename_i mZero pkRo _ hpkRoL hmRoZero pk0 _ hpk0L hmZero
        have hRegZero : (region pSeen 32 ⋆ (ksSlot outX 32 isOk oxFin none ⋆
            ksSlot outP 65 isOk opFin none ⋆ cell (t := i8) ksFlags f0 ⋆
            cell (t := i8) (ksFlags + 1#64) f1 ⋆ R)) mZero := by
          obtain ⟨a, b, hu, hd, ha, hb⟩ :=
            sep_iff.mp (by fperm hmZero : (bytes pSeen pk0 ⋆ _) mZero)
          exact sep_iff.mpr ⟨a, b, hu, hd, ⟨pk0, by omega, ha.symm⟩, by fperm hb⟩
        obtain ⟨seenArr0, hSeenLen0, hmArr0⟩ := array_i16_of_region32 (m := mZero) hRegZero
        have hRoZero : (pkRo.At pSeen).inter ro.mem = ∅ :=
          at_inter_empty_of_len_eq (by omega) hSeenRo
        sym => fsteps_nogrp; tactic =>
          exact hJ kl.toNat (0#64, 0#64, ()) mZero
            ⟨by simp, by simp, by decide,
             fun hd => inter_ro_empty_of_sep_bytes hd hmRoZero hRoZero,
             seenArr0, none, none, f0, f1, hSeenLen0, (fun _ h => nomatch h),
             (fun _ h => nomatch h), rfl, rfl, by simp [chpFindKsPure, hbsL], by fperm hmArr0⟩)
      rintro Js n ⟨kp, nGrps, ⟨⟩⟩ ml hRec
        ⟨hkpLe, rfl, hngLe, hDm, seenArr, ox, op, f0c, f1c, hArrL, hoxL, hopL,
         hf0c, hf1c, hGoEq, hml⟩
      sym =>
        fsteps_nogrp
        · tactic =>
            have h4nat : (4 : BitVec 64).toNat = 4 := rfl
            have hkp4NoOv : (kp + 4#64).toNat = kp.toNat + 4 := by
              rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have h4 : kp.toNat + 4 > bs.length := by omega
            have hErr : chpFindKsPure bs = .err (-50#32) := by
              rw [← hGoEq, show kl.toNat - kp.toNat = (kl.toNat - kp.toNat - 1) + 1 by omega]
              unfold chpFindKsGo; simp only [show kp.toNat < bs.length by omega, h4, ↓reduceIte]
            exact hExitErr (-50#32) f0c f1c seenArr ox op ml hErr hArrL hml
        · ftactic =>
            have hklNz : kl ≠ 0#64 := fun h => by
              have : kl.toNat = 0 := by rw [h]; rfl
              omega
            have h4nat : (4 : BitVec 64).toNat = 4 := rfl
            have hkp4NoOv : (kp + 4#64).toNat = kp.toNat + 4 := by
              rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have h4 : ¬ kp.toNat + 4 > bs.length := by omega
            have hStepUnf := ks_step_unfold bs kl kp (seenArr.take nGrps.toNat) ox op
              (by omega) hbsL.symm h4
            have hBrCur : BytesReadable ro ml p bs := by
              rcases hBr0 hklNz with hR | ⟨hd0, R_ro, hro⟩
              · exact bytesReadable_of_disj (by fperm hml : (_ ⋆ R) ml) (Or.inl hR)
              · exact Or.inr ⟨hDm hd0, R_ro, hro⟩
            have hbrGrp := bytesReadable_of_two (off := kp.toNat) (by omega) hbsMax hBrCur
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hbrGrp
            have hbrKlen := bytesReadable_of_two (off := kp.toNat + 2) (by omega) hbsMax hBrCur
            rw [show p + BitVec.ofNat 64 (kp.toNat + 2) = p + kp + 2#64 by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
              at hbrKlen
            let grp := beU16 bs kp.toNat; let klen := (beU16 bs (kp.toNat + 2)).toNat
            refine ⟨fun r m2 => r = (grp, ()) ∧ m2 = ml, _,
              hU16 _ ml _ _ ⟨_, _, hbrGrp, ⟨by simp [grp, beU16], rfl⟩⟩, ?_, fun _ _ _ _ h => h⟩
            rintro ⟨v1, ⟨⟩⟩ m2 ⟨hv1, hm2Eq⟩; cases hv1; subst m2
            sym =>
              fsteps_nogrp
              ftactic =>
                refine ⟨fun r m3 => r = (beU16 bs (kp.toNat + 2), ()) ∧ m3 = ml, _,
                  hU16 _ ml _ _ ⟨_, _, hbrKlen, ⟨by simp [beU16], rfl⟩⟩, ?_, fun _ _ _ _ h => h⟩
                rintro ⟨v2, ⟨⟩⟩ m3 ⟨hv2, hm3Eq⟩; cases hv2; subst m3
                have hklen64 : (BitVec.setWidth 64 (beU16 bs (kp.toNat + 2))).toNat = klen :=
                  bv_zext_toNat (by decide) _
                have hklenLt : klen < 65536 := (beU16 bs (kp.toNat + 2)).isLt
                have hkp'Add : ((kp + 4#64) + BitVec.setWidth 64 (beU16 bs (kp.toNat + 2))).toNat =
                    kp.toNat + 4 + klen := by
                  rw [BitVec.toNat_add, hkp4NoOv, hklen64, Nat.mod_eq_of_lt (by omega)]
                by_cases hkBad : klen = 0 ∨ kp.toNat + 4 + klen > bs.length
                · have hkCond : (klen == 0 || decide (kp.toNat + 4 + klen > bs.length)) = true := by
                    rcases hkBad with h0 | hgt
                    · simp [h0]
                    · simp [hgt]
                  rw [ite_eq_left hkCond] at hStepUnf
                  have hErr : chpFindKsPure bs = .err (-50#32) := hGoEq.symm.trans hStepUnf
                  rcases hkBad with h0 | hgt
                  · have hz : BitVec.setWidth 64 (beU16 bs (kp.toNat + 2)) = 0#64 :=
                      BitVec.eq_of_toNat_eq (by rw [hklen64, h0]; rfl)
                    sym => fsteps_nogrp; tactic =>
                      exact hExitErr (-50#32) f0c f1c seenArr ox op ml hErr hArrL hml
                  · have hnz : BitVec.setWidth 64 (beU16 bs (kp.toNat + 2)) ≠ 0#64 :=
                      fun h => (by omega : klen ≠ 0) (by rw [← hklen64, h]; rfl)
                    have hult : BitVec.ult kl ((kp + 4#64) +
                        BitVec.setWidth 64 (beU16 bs (kp.toNat + 2))) = true := by
                      rw [BitVec.ult, decide_eq_true_eq, hkp'Add]; omega
                    sym => fsteps_nogrp; tactic =>
                      exact hExitErr (-50#32) f0c f1c seenArr ox op ml hErr hArrL hml
                · have hkNz : klen ≠ 0 := fun h => hkBad (Or.inl h)
                  have hkFit : kp.toNat + 4 + klen ≤ bs.length :=
                    Nat.le_of_not_lt fun h => hkBad (Or.inr h)
                  dsimp only at hStepUnf
                  have hkCondF :
                      (klen == 0 || decide (kp.toNat + 4 + klen > bs.length)) = false := by
                    rw [beq_false_of_ne hkNz, decide_eq_false (by omega)]; rfl
                  rw [hkCondF, ite_eq_right (by decide)] at hStepUnf
                  have hnz64 : BitVec.setWidth 64 (beU16 bs (kp.toNat + 2)) ≠ 0#64 :=
                    fun h => hkNz (by rw [← hklen64, h]; rfl)
                  have hultF : BitVec.ult kl ((kp + 4#64) +
                      BitVec.setWidth 64 (beU16 bs (kp.toNat + 2))) = false := by
                    rw [BitVec.ult, decide_eq_false_iff_not, hkp'Add]; omega
                  refine join_group_ks (as := []) (fun () _ => False) (fun _ _ _ h => h.elim)
                    (fun _ _ => ?_)
                  have hNe0 : liftCmp (fun {n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64
                      (BitVec.setWidth 64 (beU16 bs (kp.toNat + 2))) 0#64 = false :=
                    beq_false_of_ne hnz64
                  refine ⟨fun h => False.elim (Bool.false_ne_true (hNe0.symm.trans h)), fun _ => ?_⟩
                  have hNotGt : liftCmp (fun {n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
                      ((kp + 4#64) + BitVec.setWidth 64 (beU16 bs (kp.toNat + 2))) kl = false :=
                    hultF
                  refine ⟨fun h => False.elim (Bool.false_ne_true (hNotGt.symm.trans h)),
                    fun _ => ?_⟩
                  let seen := seenArr.take nGrps.toNat
                  have hSeenL : seen.length = nGrps.toNat := List.length_take_of_le (by omega)
                  let JInv : Nat → Tup Val [i64] → Mem 64 → Prop := fun nj (j, ()) mj =>
                    mj = ml ∧ j.toNat ≤ nGrps.toNat ∧ nj = nGrps.toNat - j.toNat ∧
                    seen.contains grp = (seen.drop j.toNat).contains grp
                  refine wpRoInd_loop_group _ _ JInv ?_ (fun Js2 hJ2 => by
                    sym => fsteps_nogrp; tactic =>
                      exact hJ2 nGrps.toNat (0#64, ()) ml ⟨rfl, by simp, by simp, rfl⟩)
                  rintro Js2 nj ⟨j, ⟨⟩⟩ mj hRec2 ⟨hmjEq, hjLe, rfl, hjCont⟩; subst hmjEq
                  by_cases hjLt : j.toNat < nGrps.toNat
                  · have hultJ : BitVec.ult j nGrps = true := by
                      rw [BitVec.ult, decide_eq_true_eq]; exact hjLt
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hIdx : j.toNat * (2 % 2 ^ 64) % 2 ^ 64 / 2 = j.toNat := by omega
                          have hHit : seen[j.toNat]'(by omega) = grp := by
                            have hE : seenArr[j.toNat * (2 % 2 ^ 64) % 2 ^ 64 / 2]'(by omega) =
                                seen[j.toNat]'(by omega) := by
                              simp only [hIdx, seen, List.getElem_take]
                            have hZ : BitVec.setWidth 32 (seen[j.toNat]'(by omega)) =
                                BitVec.setWidth 32 grp := by rw [← hE]; assumption
                            exact BitVec.eq_of_toNat_eq (by
                              have h1 := congrArg BitVec.toNat hZ
                              simp only [BitVec.toNat_setWidth] at h1
                              have := (seen[j.toNat]'(by omega)).isLt; have := grp.isLt; omega)
                          have hStepC := list_contains_drop_step seen j.toNat grp (by omega)
                          rw [hHit, beq_self_eq_true, Bool.true_or] at hStepC
                          change seen.contains grp = (seen.drop j.toNat).contains grp at hjCont
                          rw [hStepC] at hjCont; rw [ite_eq_left hjCont] at hStepUnf
                          exact hExitErr (-47#32) f0c f1c seenArr ox op mj
                            (hGoEq.symm.trans hStepUnf) hArrL hml
                      · tactic =>
                          have hIdx : j.toNat * (2 % 2 ^ 64) % 2 ^ 64 / 2 = j.toNat := by omega
                          have hNe : seen[j.toNat]'(by omega) ≠ grp := fun hEq => by
                            have hE : seenArr[j.toNat * (2 % 2 ^ 64) % 2 ^ 64 / 2]'(by omega) =
                                seen[j.toNat]'(by omega) := by
                              simp only [hIdx, seen, List.getElem_take]
                            have hZ : BitVec.setWidth 32
                                (seenArr[j.toNat * (2 % 2 ^ 64) % 2 ^ 64 / 2]'(by omega)) =
                                BitVec.setWidth 32 grp := by rw [hE, hEq]
                            contradiction
                          have hStepC := list_contains_drop_step seen j.toNat grp (by omega)
                          rw [beq_false_of_ne hNe, Bool.false_or] at hStepC
                          have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          change seen.contains grp = (seen.drop j.toNat).contains grp at hjCont
                          exact hRec2 (nGrps.toNat - (j + 1#64).toNat) (j + 1#64, ()) mj (by omega)
                            ⟨rfl, by omega, rfl, by
                              change seen.contains grp = (seen.drop (j + 1#64).toNat).contains grp
                              rw [hj1, hjCont, hStepC]⟩
                  · have hultJ : BitVec.ult j nGrps = false := by
                      rw [BitVec.ult, decide_eq_false_iff_not]; exact hjLt
                    have hNotElem : ¬ (List.elem (beU16 bs kp.toNat)
                        (seenArr.take nGrps.toNat) = true) := by
                      change seen.contains grp = (seen.drop j.toNat).contains grp at hjCont
                      rw [List.drop_eq_nil_of_le (by omega)] at hjCont
                      change ¬ (seen.contains grp = true); rw [hjCont]; simp
                    rw [ite_eq_right hNotElem] at hStepUnf
                    have hultJ' : liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool
                        (Ty.bits 64) j nGrps = false := hultJ
                    refine ⟨fun h => False.elim (Bool.false_ne_true (hultJ'.symm.trans h)),
                      fun _ => ?_⟩
                    refine join_group_ks (as := [i64]) (fun (nGrps', ()) m4 =>
                      nGrps'.toNat ≤ 16 ∧ (m.inter ro.mem = ∅ → m4.inter ro.mem = ∅) ∧
                      ∃ seenArr', seenArr'.length = 16 ∧
                        seenArr'.take nGrps'.toNat =
                          (if seen.length < 16 then seen ++ [grp] else seen) ∧
                        (ksSlot outX 32 isOk oxFin ox ⋆ ksSlot outP 65 isOk opFin op ⋆
                          cell (t := i8) ksFlags f0c ⋆ cell (t := i8) (ksFlags + 1#64) f1c ⋆
                          array (t := i16) pSeen seenArr' ⋆ R) m4) ?_ (fun Js3 hJ3 => by
                      have h16nat : (16 : BitVec 64).toNat = 16 := rfl
                      obtain ⟨mF, hRest, hMlF⟩ := sep_eq_frame (show
                        (array (t := i16) pSeen seenArr ⋆ (ksSlot outX 32 isOk oxFin ox ⋆
                          ksSlot outP 65 isOk opFin op ⋆ cell (t := i8) ksFlags f0c ⋆
                          cell (t := i8) (ksFlags + 1#64) f1c ⋆ R)) mj by fperm hml)
                      clear hml
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hng1 : (nGrps + 1#64).toNat = nGrps.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hIdx2 : (nGrps * 2#64).toNat / 2 = nGrps.toNat := by
                              rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl]
                              omega
                            have hArrLNew : (seenArr.set ((nGrps * 2#64).toNat / 2) grp).length =
                                16 := by simp [hArrL]
                            refine hJ3 (nGrps + 1#64, ()) _ ⟨by omega,
                              fun hd => inter_ro_empty_of_region_upd (a := pSeen) (n := 32)
                                (mF := mF) (array_i16_to_region32 hArrL hMlF)
                                (array_i16_to_region32 hArrLNew (by framecalc)) (hDm hd),
                              seenArr.set ((nGrps * 2#64).toNat / 2) grp, hArrLNew,
                              by rw [hng1, hIdx2, list_take_set_append seenArr nGrps.toNat grp
                                  (by omega), ite_eq_left (by omega)], ?_⟩
                            have hPerm : ∀ mx, (array (t := i16) pSeen
                                (seenArr.set ((nGrps * 2#64).toNat / 2) grp) ⋆ Eq mF) mx →
                                (ksSlot outX 32 isOk oxFin ox ⋆ ksSlot outP 65 isOk opFin op ⋆
                                  cell (t := i8) ksFlags f0c ⋆
                                  cell (t := i8) (ksFlags + 1#64) f1c ⋆
                                  array (t := i16) pSeen
                                    (seenArr.set ((nGrps * 2#64).toNat / 2) grp) ⋆ R) mx :=
                              fun mx hmx => by
                                have h1 := sep_of_eq_frame hRest hmx; framecalc using h1
                            exact hPerm _ (by framecalc)
                        · tactic =>
                            exact hJ3 (nGrps, ()) mj ⟨hngLe, hDm, seenArr, hArrL,
                              by rw [ite_eq_right (by omega)],
                              by have h1 := sep_of_eq_frame hRest hMlF; framecalc using h1⟩)
                    rintro Js3 ⟨nGrps', ⟨⟩⟩ m4 ⟨hngLe', hDm4, seenArr', hArrL', hTake', hm4⟩
                    have hkp'Add' : (kp + 4 + BitVec.setWidth 64 (beU16 bs (kp.toNat + 2))).toNat =
                        kp.toNat + 4 + klen := hkp'Add
                    by_cases hgX : grp = 0x001d#16
                    · have hgX' : beU16 bs kp.toNat = 0x001d#16 := hgX
                      rw [hgX', beq_self_eq_true, ite_eq_left rfl] at hStepUnf
                      by_cases hk32 : klen = 32
                      · rw [show (klen != 32) = false by simp [hk32],
                          ite_eq_right (by decide)] at hStepUnf
                        have hxBsL : ((bs.drop (kp.toNat + 4)).take 32).length = 32 := by
                          rw [List.length_take, List.length_drop]; omega
                        have hNextGo : chpFindKsGo bs (kl.toNat - (kp + 4 + BitVec.setWidth 64
                            (beU16 bs (kp.toNat + 2))).toNat) (kp + 4 + BitVec.setWidth 64
                            (beU16 bs (kp.toNat + 2))).toNat (seenArr'.take nGrps'.toNat)
                            (some ((bs.drop (kp.toNat + 4)).take 32)) op = chpFindKsPure bs := by
                          rw [hkp'Add', hTake', ← hGoEq, hStepUnf, hgX]
                          exact chpFindKsGo_fuel_mono bs _ _ _ _ _ _ (by omega) (by omega)
                        have hOxFinTrue : isOk = true → oxFin.isSome = true := fun hok => by
                          have hpr := chpFindKsGo_props bs (kl.toNat - (kp + 4 + BitVec.setWidth 64
                              (beU16 bs (kp.toNat + 2))).toNat) (kp + 4 + BitVec.setWidth 64
                              (beU16 bs (kp.toNat + 2))).toNat (seenArr'.take nGrps'.toNat)
                            (some ((bs.drop (kp.toNat + 4)).take 32)) op
                            (fun _ hx => by cases hx; exact hxBsL) hopL
                          rw [hNextGo] at hpr
                          cases hfin : chpFindKsPure bs with
                          | err _ => simp [isOk, hfin] at hok
                          | ok oxF _ =>
                            rw [hfin] at hpr; dsimp only [oxFin] at hpr ⊢; rw [hfin]
                            exact hpr.2.2.1 rfl
                        have hk32bv : BitVec.setWidth 64 (beU16 bs (kp.toNat + 2)) = 32#64 :=
                          BitVec.eq_of_toNat_eq (by rw [hklen64, hk32]; rfl)
                        by_cases hx0 : outX = 0#64
                        · obtain ⟨mF, hRest, hM4F⟩ := sep_eq_frame (show
                            (cell (t := i8) ksFlags f0c ⋆ (ksSlot outX 32 isOk oxFin ox ⋆
                              ksSlot outP 65 isOk opFin op ⋆ cell (t := i8) (ksFlags + 1#64) f1c ⋆
                              array (t := i16) pSeen seenArr' ⋆ R)) m4 by fperm hm4)
                          clear hm4
                          sym => fsteps_nogrp; tactic =>
                            refine hRec _ (_, nGrps', ()) _ (by omega)
                              ⟨by omega, rfl, hngLe', fun hd => inter_ro_empty_of_region_upd
                                (a := ksFlags) (n := 1) (mF := mF) (by framecalc using hM4F)
                                (by framecalc) (hDm4 hd), seenArr',
                               some ((bs.drop (kp.toNat + 4)).take 32), op, 1#8, f1c, hArrL',
                               fun _ h => by cases h; exact hxBsL, hopL, rfl, hf1c, hNextGo, ?_⟩
                            rw [show ksSlot outX 32 isOk oxFin
                              (some ((bs.drop (kp.toNat + 4)).take 32)) =
                              ksSlot outX 32 isOk oxFin ox by simp [ksSlot, hx0]]
                            exact ks_upd_flag_goal hRest (fun _ h => by fperm h) (by framecalc)
                        · sym => fsteps_nogrp; ftactic =>
                            refine ks_step_memcpy_opt (sz := 32) hMemcpy hx0 rfl rfl rfl (by omega)
                              hbsMax hkp4NoOv hOxFinTrue hoxL (by fperm hm4) hDm4 (hBr0 hklNz)
                              fun m5 hDm5 hm5 => ?_
                            obtain ⟨mF, hRest, hM5F⟩ := sep_eq_frame (show
                              (cell (t := i8) ksFlags f0c ⋆
                                (ksSlot outX 32 isOk oxFin
                                   (some ((bs.drop (kp.toNat + 4)).take 32)) ⋆
                                 ksSlot outP 65 isOk opFin op ⋆
                                 cell (t := i8) (ksFlags + 1#64) f1c ⋆
                                 array (t := i16) pSeen seenArr' ⋆ R)) m5 by fperm hm5)
                            clear hm5
                            sym => fsteps_nogrp; tactic =>
                              refine hRec _ (_, nGrps', ()) _ (by omega)
                                ⟨by omega, rfl, hngLe', fun hd => inter_ro_empty_of_region_upd
                                  (a := ksFlags) (n := 1) (mF := mF) (by framecalc using hM5F)
                                  (by framecalc) (hDm5 hd), seenArr',
                                 some ((bs.drop (kp.toNat + 4)).take 32), op, 1#8, f1c, hArrL',
                                 fun _ h => by cases h; exact hxBsL, hopL, rfl, hf1c, hNextGo, ?_⟩
                              exact ks_upd_flag_goal hRest (fun _ h => by fperm h) (by framecalc)
                      · rw [show (klen != 32) = true by simp [hk32], ite_eq_left rfl] at hStepUnf
                        have hne32 : BitVec.setWidth 64 (beU16 bs (kp.toNat + 2)) ≠ 32#64 :=
                          fun h => hk32 (by rw [← hklen64, h]; rfl)
                        sym => fsteps_nogrp; tactic =>
                          exact hExitErr (-47#32) f0c f1c seenArr' ox op m4
                            (hGoEq.symm.trans hStepUnf) hArrL' hm4
                    · have hgX' : beU16 bs kp.toNat ≠ 0x001d#16 := hgX
                      rw [beq_false_of_ne hgX', ite_eq_right (by decide)] at hStepUnf
                      by_cases hgP : grp = 0x0017#16
                      · have hgP' : beU16 bs kp.toNat = 0x0017#16 := hgP
                        rw [hgP', beq_self_eq_true, ite_eq_left rfl] at hStepUnf
                        by_cases hk65 : klen = 65
                        · rw [show (klen != 65) = false by simp [hk65],
                            ite_eq_right (by decide)] at hStepUnf
                          have hpBsL : ((bs.drop (kp.toNat + 4)).take 65).length = 65 := by
                            rw [List.length_take, List.length_drop]; omega
                          have hNextGo : chpFindKsGo bs (kl.toNat - (kp + 4 + BitVec.setWidth 64
                              (beU16 bs (kp.toNat + 2))).toNat) (kp + 4 + BitVec.setWidth 64
                              (beU16 bs (kp.toNat + 2))).toNat (seenArr'.take nGrps'.toNat)
                              ox (some ((bs.drop (kp.toNat + 4)).take 65)) = chpFindKsPure bs := by
                            rw [hkp'Add', hTake', ← hGoEq, hStepUnf, hgP]
                            exact chpFindKsGo_fuel_mono bs _ _ _ _ _ _ (by omega) (by omega)
                          have hOpFinTrue : isOk = true → opFin.isSome = true := fun hok => by
                            have hpr := chpFindKsGo_props bs
                              (kl.toNat - (kp + 4 + BitVec.setWidth 64
                                (beU16 bs (kp.toNat + 2))).toNat)
                              (kp + 4 + BitVec.setWidth 64
                                (beU16 bs (kp.toNat + 2))).toNat (seenArr'.take nGrps'.toNat) ox
                              (some ((bs.drop (kp.toNat + 4)).take 65)) hoxL
                              (fun _ hp => by cases hp; exact hpBsL)
                            rw [hNextGo] at hpr
                            cases hfin : chpFindKsPure bs with
                            | err _ => simp [isOk, hfin] at hok
                            | ok _ opF =>
                              rw [hfin] at hpr; dsimp only [opFin] at hpr ⊢; rw [hfin]
                              exact hpr.2.2.2 rfl
                          have hk65bv : BitVec.setWidth 64 (beU16 bs (kp.toNat + 2)) = 65#64 :=
                            BitVec.eq_of_toNat_eq (by rw [hklen64, hk65]; rfl)
                          by_cases hp0 : outP = 0#64
                          · obtain ⟨mF, hRest, hM4F⟩ := sep_eq_frame (show
                              (cell (t := i8) (ksFlags + 1#64) f1c ⋆ (ksSlot outX 32 isOk oxFin ox ⋆
                                ksSlot outP 65 isOk opFin op ⋆ cell (t := i8) ksFlags f0c ⋆
                                array (t := i16) pSeen seenArr' ⋆ R)) m4 by fperm hm4)
                            clear hm4
                            sym => fsteps_nogrp; tactic =>
                              refine hRec _ (_, nGrps', ()) _ (by omega)
                                ⟨by omega, rfl, hngLe', fun hd => inter_ro_empty_of_region_upd
                                  (a := ksFlags + 1#64) (n := 1) (mF := mF)
                                  (by framecalc using hM4F)
                                  (by framecalc) (hDm4 hd), seenArr', ox,
                                 some ((bs.drop (kp.toNat + 4)).take 65), f0c, 1#8, hArrL', hoxL,
                                 fun _ h => by cases h; exact hpBsL, hf0c, rfl, hNextGo, ?_⟩
                              rw [show ksSlot outP 65 isOk opFin
                                (some ((bs.drop (kp.toNat + 4)).take 65)) =
                                ksSlot outP 65 isOk opFin op by simp [ksSlot, hp0]]
                              exact ks_upd_flag_goal hRest (fun _ h => by fperm h) (by framecalc)
                          · sym => fsteps_nogrp; ftactic =>
                              refine ks_step_memcpy_opt (sz := 65) hMemcpy hp0 rfl rfl rfl
                                (by omega)
                                hbsMax hkp4NoOv hOpFinTrue hopL (by fperm hm4) hDm4 (hBr0 hklNz)
                                fun m5 hDm5 hm5 => ?_
                              obtain ⟨mF, hRest, hM5F⟩ := sep_eq_frame (show
                                (cell (t := i8) (ksFlags + 1#64) f1c ⋆
                                  (ksSlot outX 32 isOk oxFin ox ⋆
                                   ksSlot outP 65 isOk opFin
                                     (some ((bs.drop (kp.toNat + 4)).take 65)) ⋆
                                   cell (t := i8) ksFlags f0c ⋆
                                   array (t := i16) pSeen seenArr' ⋆ R)) m5 by fperm hm5)
                              clear hm5
                              sym => fsteps_nogrp; tactic =>
                                refine hRec _ (_, nGrps', ()) _ (by omega)
                                  ⟨by omega, rfl, hngLe', fun hd => inter_ro_empty_of_region_upd
                                    (a := ksFlags + 1#64) (n := 1) (mF := mF)
                                    (by framecalc using hM5F) (by framecalc) (hDm5 hd), seenArr',
                                   ox, some ((bs.drop (kp.toNat + 4)).take 65), f0c, 1#8, hArrL',
                                   hoxL, fun _ h => by cases h; exact hpBsL, hf0c, rfl, hNextGo, ?_⟩
                                exact ks_upd_flag_goal hRest (fun _ h => by fperm h) (by framecalc)
                        · rw [show (klen != 65) = true by simp [hk65], ite_eq_left rfl] at hStepUnf
                          have hne65 : BitVec.setWidth 64 (beU16 bs (kp.toNat + 2)) ≠ 65#64 :=
                            fun h => hk65 (by rw [← hklen64, h]; rfl)
                          sym => fsteps_nogrp; tactic =>
                            exact hExitErr (-47#32) f0c f1c seenArr' ox op m4
                              (hGoEq.symm.trans hStepUnf) hArrL' hm4
                      · have hgP' : beU16 bs kp.toNat ≠ 0x0017#16 := hgP
                        rw [beq_false_of_ne hgP', ite_eq_right (by decide)] at hStepUnf
                        have hNextGo : chpFindKsGo bs (kl.toNat - (kp + 4 + BitVec.setWidth 64
                            (beU16 bs (kp.toNat + 2))).toNat) (kp + 4 + BitVec.setWidth 64
                            (beU16 bs (kp.toNat + 2))).toNat (seenArr'.take nGrps'.toNat) ox op =
                            chpFindKsPure bs := by
                          rw [hkp'Add', hTake', ← hGoEq, hStepUnf]
                          exact chpFindKsGo_fuel_mono bs _ _ _ _ _ _ (by omega) (by omega)
                        sym => fsteps_nogrp; tactic =>
                          exact hRec _ (_, nGrps', ()) m4 (by omega)
                            ⟨by omega, rfl, hngLe', hDm4, seenArr', ox, op, f0c, f1c,
                             hArrL', hoxL, hopL, hf0c, hf1c, hNextGo, hm4⟩
        · tactic =>
            rw [show kl.toNat - kp.toNat = 0 by omega] at hGoEq
            simp only [chpFindKsGo] at hGoEq
            have hOkRes : chpFindKsPure bs = .ok ox op := hGoEq.symm
            rw [hOkRes] at hBody
            have hT : isOk = true := by simp [isOk, hOkRes]
            have hOxE : oxFin = ox := by simp [oxFin, hOkRes]
            have hOpE : opFin = op := by simp [opFin, hOkRes]
            rw [hT, hOxE, hOpE] at hml
            exact ks_exit_ok_aux outX outP ksFlags pSeen f0 f1 f0c f1c seenArr ox op R ml Q
              hArrL hf0c hf1c hml (fun m' hm' => hBody.2.2 m' (by
                cases ox <;> cases op <;> simp only [ksOptAt] at hm' <;> fperm hm'))

#assert_std3 chp_find_ks_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
