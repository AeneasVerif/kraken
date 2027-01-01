/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.DriverKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StripKit

/-!
# Fast Branch-Free `stripPureOps` Reduction Lemmas (`Ecdh4Bio.StripOpsKit`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem stripPureOps_nil : stripPureOps [] = [] := rfl

theorem stripPureOps_cons_pure (pc : BitVec 32) (acc : Option (Bool × BitVec 32 × Nat))
    (rest : List CoreStepSpec) :
    stripPureOps ((pc, acc, .pure) :: rest) = stripPureOps rest := rfl

theorem stripPureOps_cons_push (pc : BitVec 32) (acc : Option (Bool × BitVec 32 × Nat))
    (f : FifoId) (v : BitVec 32) (rest : List CoreStepSpec) :
    stripPureOps ((pc, acc, .fifoPush f v) :: rest) = .fifoPush f v :: stripPureOps rest := rfl

theorem stripPureOps_cons_pushAny (pc : BitVec 32) (acc : Option (Bool × BitVec 32 × Nat))
    (f : FifoId) (rest : List CoreStepSpec) :
    stripPureOps ((pc, acc, .fifoPushAny f) :: rest) = .fifoPushAny f :: stripPureOps rest := rfl

theorem stripPureOps_cons_pop (pc : BitVec 32) (acc : Option (Bool × BitVec 32 × Nat))
    (f : FifoId) (v : BitVec 32) (rest : List CoreStepSpec) :
    stripPureOps ((pc, acc, .fifoPop f v) :: rest) = .fifoPop f v :: stripPureOps rest := rfl

theorem stripPureOps_cons_evSet (pc : BitVec 32) (acc : Option (Bool × BitVec 32 × Nat))
    (m : BitVec 24) (rest : List CoreStepSpec) :
    stripPureOps ((pc, acc, .evSet m) :: rest) = .evSet m :: stripPureOps rest := rfl

theorem stripPureOps_cons_evWait (pc : BitVec 32) (acc : Option (Bool × BitVec 32 × Nat))
    (m : BitVec 32) (rest : List CoreStepSpec) :
    stripPureOps ((pc, acc, .evWait m) :: rest) = .evWait m :: stripPureOps rest := rfl

theorem stripPureOps_cons_halt (pc : BitVec 32) (acc : Option (Bool × BitVec 32 × Nat))
    (rest : List CoreStepSpec) :
    stripPureOps ((pc, acc, .halt) :: rest) = .halt :: stripPureOps rest := rfl

theorem stripPureOps_flatten_nil : stripPureOps ([] : List (List CoreStepSpec)).flatten = [] := rfl

theorem stripPureOps_flatten_cons (t : List CoreStepSpec) (ts : List (List CoreStepSpec)) :
    stripPureOps (t :: ts).flatten = stripPureOps t ++ stripPureOps ts.flatten := by
  simp only [List.flatten_cons, stripPureOps_append]

theorem getD_skip_l {a b : List (BitVec 32)} {n k : Nat}
    (ha : a.length = n) (hge : n ≤ k) :
    (a ++ b).getD k 0#32 = b.getD (k - n) 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (ha ▸ hge), ha]

theorem getD_skip_1 {x : BitVec 32} {b : List (BitVec 32)} {k : Nat} (hge : 1 ≤ k) :
    ([x] ++ b).getD k 0#32 = b.getD (k - 1) 0#32 :=
  getD_skip_l rfl hge

theorem chainIoOps_nil (c : CoreId) : chainIoOps [] c = [] := rfl

theorem chainIoOps_cons (e : ChainEntry) (es : List ChainEntry) (c : CoreId) :
    chainIoOps (e :: es) c = (e.1.ops c).map (·.toBioIoOp e.2) ++ chainIoOps es c := rfl

theorem chainIoOps_append (a b : List ChainEntry) (c : CoreId) :
    chainIoOps (a ++ b) c = chainIoOps a c ++ chainIoOps b c := by
  simp only [chainIoOps, List.map_append, List.flatten_append]

theorem fid0_val : (0 : FifoId).val = 0 := rfl
theorem fid1_val : (1 : FifoId).val = 1 := rfl
theorem fid2_val : (2 : FifoId).val = 2 := rfl
theorem fid3_val : (3 : FifoId).val = 3 := rfl

theorem list_append_cons_step {α : Type} (pre : List α) (x : α) (a b : List α) :
    (pre ++ [x]) ++ (a ++ b) = pre ++ ((x :: a) ++ b) := by simp

theorem list_append_cons_step1 {α : Type} (pre : List α) (x : α) (a : List α) :
    (pre ++ [x]) ++ a = pre ++ (x :: a) := by simp

theorem strip_chain_cons {x x' : BioIoOp} {a b c d : List BioIoOp}
    (h1 : x :: a = c ++ [x']) (h2 : x' :: b = d) :
    x :: (a ++ b) = c ++ d := by
  rw [← List.cons_append, h1, List.append_assoc, List.singleton_append, h2]

theorem strip_chain_start {x : BioIoOp} {a b c d : List BioIoOp}
    (h1 : a = c ++ [x]) (h2 : x :: b = d) :
    a ++ b = c ++ d := by
  rw [h1, List.append_assoc, List.singleton_append, h2]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
