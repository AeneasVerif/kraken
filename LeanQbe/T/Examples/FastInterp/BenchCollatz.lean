/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Notation

/-!
# Verified `FiHdr` Base-0 Collatz Wrapper (`Examples.FastInterp.BenchCollatz`)

Base-0 FastInterp wrapper `collatzFiMod` + `collatzFi_verified6` extracted from `BenchMain.lean`
so `fastinterp_bench` stays modular (`<= 1,500` LOC).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Native.Collatz

/-! ## 1. Verified `FiHdr` Base-0 Collatz Wrapper (`collatzFiMod`) -/

@[expose] public def collatzFiFn : Fn :=
  tqbe $collatz_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %x =l load %p1
      %p1_8 =l add %p1, 8
      %fuel =l load %p1_8
      %r =l call $collatz_check(%x, %fuel)
      ret %r
    }
  }

@[expose] public def collatzFiExtern : Extern :=
  ⟨"collatz_check", [i64, i64], [i64]⟩

@[expose] public def collatzFiMod : Module :=
  linkEntry collatzMod collatzFiFn collatzFiExtern

@[expose] public def CollatzFiPost (bs1 : List UInt8) (rc : BitVec 64) : Prop :=
  (16 ≤ bs1.length → rc = 1#64 →
    collatzReachesOne (readU64LE bs1 8).toNat (readU64LE bs1 0).toNat) ∧
  (bs1.length < 16 → rc = 0#64)

@[expose] public def collatzFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, _po, _n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ R) m ∧
      ∀ rc : BitVec 64, CollatzFiPost bs1 rc → Q (rc, ()) m

@[expose] public def collatzFiEnv : Env :=
  linkEntryEnv collatzMod collatzEnv collatzFiFn collatzFiExtern collatzFiSpec

private theorem collatzFi_wf : collatzFiFn.Wf := by
  t_wf_reify

private theorem collatzFi_callsOk : collatzFiFn.callsOk [collatzFiExtern.sig] [] := by
  simp [Fn.callsOk, collatzFiFn, Expr.callsOk, collatzFiExtern, Extern.sig]

private theorem collatzFi_wp (Γ : Env)
    (hExt : ∀ xs m Q X,
      collatzEnv "collatz_check" [i64, i64] [i64] xs m Q X →
      Γ "collatz_check" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, collatzFiSpec xs m Q X → Func.wp Γ collatzFiFn.body xs m Q X := by
  rintro ⟨p1, len1, _p2, _len2, _po, _n, ⟨⟩⟩ m Q X ⟨bs1, R, rfl, rfl, hbs_lt, hm, hQ⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  unfold Func.wp collatzFiFn
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = true at hlt
    rw [BitVec.ult, decide_eq_true_eq, hlen1, show (16#64 : BitVec 64).toNat = 16 from rfl] at hlt
    exact hQ 0#64 ⟨fun h16 _ => by omega, fun _ => rfl⟩
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = false at hge
    rw [BitVec.ult, decide_eq_false_iff_not, hlen1,
      show (16#64 : BitVec 64).toNat = 16 from rfl] at hge
    have h16 : 16 ≤ bs1.length := by omega
    have hld0 := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm
    refine ⟨readU64LE bs1 0, hld0, ?_⟩
    have hld8 := loadVal_bytes_u64_readU64LE (off := 8) (by omega) (by omega) hm
    refine ⟨readU64LE bs1 8, hld8, ?_⟩
    refine ⟨fun rs m' =>
        m' = m ∧ (rs.1 = 1#64 → collatzReachesOne (readU64LE bs1 8).toNat (readU64LE bs1 0).toNat),
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · change Γ "collatz_check" [i64, i64] [i64] (readU64LE bs1 0, readU64LE bs1 8, ()) m _ X
      exact hExt (readU64LE bs1 0, readU64LE bs1 8, ()) m _ X (fun rc h => ⟨rfl, h⟩)
    · rintro ⟨rc, ⟨⟩⟩ m' ⟨rfl, h⟩
      exact hQ rc ⟨fun _ h1 => h h1, fun hlt => by omega⟩

public theorem collatzFiMod_ok : ModuleOk collatzFiEnv collatzFiMod := by
  refine moduleOk_linkEntry collatzMod_ok rfl
    (by simp [collatzFiFn, collatzMod, collatzCheckFn, Module.names])
    (by simp [collatzMod, collatzCheckFn, collatzFiExtern, Module.sigs, Fn.sig, Extern.sig])
    collatzFi_wf collatzFi_callsOk ?_
  refine collatzFi_wp _ fun xs m Q X hsp => ?_
  exact fiEntryWrapEnv_has_ext collatzFiFn collatzFiExtern collatzFiSpec _ xs m Q X hsp

public theorem collatzFi_spec6At :
    Spec6At collatzFiEnv collatzFiMod collatzFiFn (fun _ _ _ => True)
      (fun bs1 _ _ rc _ => CollatzFiPost bs1 rc) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : collatzFiFn ∈ collatzFiMod.fns :=
    entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  exact collatzFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem),
      linkEntryEnv_entry ⟨bs1, bytes (fiPtr2 bs1.length) bs2 ⋆
        region (fiPtrOut bs1.length bs2.length) n, rfl, rfl, by omega,
        sep_cast hm (by ac_rfl), fun _ h => h⟩⟩

@[expose] public def collatzFi_verified6 {P : Prog}
    (hc : FastInterp.compile collatzFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec collatzFiMod_ok rfl
    (entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern) collatzFi_spec6At hc


end LeanQbe.T.Examples.FastInterp
