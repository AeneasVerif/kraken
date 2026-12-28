/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrHelpers

/-!
# Fast `EcdhPureLeakOk` Safety Certificates (`Ecdh1Bio.PureLeakCerts`)

O(1)-`decide +kernel` `EcdhPureLeakOk` safety certificates for all pure `P256.Subr` kernels,
memory/field wrappers, and pure helpers (`is_zero_frozen`, `ct_scan_tbl`, `cneg_lazy`),
separating ground PC purity (`fetchPcsOfLeak L`, checked once via `decide +kernel`) from
symbolic stack-bound store checks (`[0x0d30, 0x1000)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 0. O(1) Bitmask Certificates for `isValidEcdhPc` & `isPureEcdhPc` -/

/-- Precomputed 24 × 64-bit validity bitmask for all 1,527 halfwords of `p256_ecdh_1core`,
certified once against `ecdhValidMaskChunks` so downstream PC checks run in O(1) kernel time. -/
noncomputable def ecdhValidBitmask : List (BitVec 64) :=
  [0xdebeef56f7ffffeb#64, 0xaffbd77fd77ff5bb#64, 0x7aad6aab7d75dffb#64, 0xffdffafbfff5effd#64,
   0x5dffffefff5ffddf#64, 0x6d6ef5fdfdfffbbd#64, 0xeffffffffbfffedb#64, 0x5557d57ebfffffff#64,
   0x55575d75d75d7aaf#64, 0xdbff5d75d75d7aaf#64, 0x55d755555555fef7#64, 0x55ddd555ddd555dd#64,
   0x55dd555dd555ddd5#64, 0xf5f75d555d555dd5#64, 0x755fffffaafddd5d#64, 0xbbd5bbebbaafffd5#64,
   0xd6bf5ffeefefb6da#64, 0x5dd755d555555dff#64, 0x5575575dd5755555#64, 0x5557557557557557#64,
   0x5d55d55d55d55d7f#64, 0x5555dd7f555d55d5#64, 0xd7755fdfefff5575#64, 0x0055dd5d55f5dd55#64]

/-- O(1) valid-PC check via `ecdhValidBitmask`. -/
noncomputable def fastValidEcdhPc (pc : BitVec 32) : Bool :=
  let idx := pc.toNat / 2
  pc.toNat % 2 == 0 && idx < 1527 && (ecdhValidBitmask.getD (idx / 64) 0#64).getLsbD (idx % 64)

/-- O(1) pure-PC check via `ecdhValidBitmask` and `isEcdhIoOrHaltOff`. -/
noncomputable def fastPureEcdhPc (pc : BitVec 32) : Bool :=
  fastValidEcdhPc pc && !isEcdhIoOrHaltOff pc.toNat

private theorem ecdhValidBitmask_cert :
    (List.range 24).all (fun c =>
      let ms := ecdhValidMaskChunks.getD c []
      let w := ecdhValidBitmask.getD c 0#64
      (List.range 64).all fun j =>
        !(w.getLsbD j) || ms.getD j false) = true := by
  decide +kernel

theorem isValidEcdhPc_of_fast {pc : BitVec 32} (h : fastValidEcdhPc pc = true) :
    isValidEcdhPc pc = true := by
  unfold fastValidEcdhPc at h
  unfold isValidEcdhPc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨heven, hlt⟩, hbit⟩ := h
  refine ⟨⟨heven, hlt⟩, ?_⟩
  have hc := List.all_eq_true.mp ecdhValidBitmask_cert (pc.toNat / 2 / 64)
    (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hc (pc.toNat / 2 % 64) (List.mem_range.mpr (by omega))
  rw [hbit] at hj
  simpa using hj

theorem isPureEcdhPc_of_fast {pc : BitVec 32} (h : fastPureEcdhPc pc = true) :
    isPureEcdhPc pc = true := by
  unfold fastPureEcdhPc at h
  unfold isPureEcdhPc
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨isValidEcdhPc_of_fast h.1, h.2⟩

/-- Separate ground PC purity (`(fetchPcsOfLeak L).all fastPureEcdhPc = true`, O(1) per PC via
`ecdhValidBitmask`) from symbolic stack-range store bounds `[0x0d30, 0x1000)`. -/
theorem ecdhPureLeakOk_of_fetch_store {L : LeakTrace 32}
    (hf : (fetchPcsOfLeak L).all fastPureEcdhPc = true)
    (hs : ∀ a w, .store a w ∈ L → 0x0d30 ≤ a.toNat ∧ a.toNat < 0x1000) :
    EcdhPureLeakOk L := by
  induction L with
  | nil => trivial
  | cons e rest ih =>
    cases e with
    | fetch pc sz =>
      simp only [fetchPcsOfLeak, List.all_cons, Bool.and_eq_true] at hf
      exact ⟨isPureEcdhPc_of_fast hf.1, ih hf.2 fun a w h => hs a w (List.mem_cons_of_mem _ h)⟩
    | store a w =>
      exact ⟨hs a w List.mem_cons_self,
        ih hf fun a' w' h => hs a' w' (List.mem_cons_of_mem _ h)⟩
    | _ =>
      exact ih hf fun a w h => hs a w (List.mem_cons_of_mem _ h)

/-- Convenience for store-free `LeakTrace`s whose fetch PCs are ground. -/
theorem ecdhPureLeakOk_of_noStore {L : LeakTrace 32}
    (hf : (fetchPcsOfLeak L).all fastPureEcdhPc = true)
    (hs : ∀ a w, .store a w ∉ L) :
    EcdhPureLeakOk L :=
  ecdhPureLeakOk_of_fetch_store hf fun a w h => absurd h (hs a w)

/-- Every pure-ALU block (`aluBlockLeak`) has zero stores and ground fetch PCs. -/
theorem ecdhPureLeakOk_aluBlock {off : Nat} {ops : List (Nat × Operation)}
    (hf : (fetchPcsOfLeak (aluBlockLeak 0#32 off ops)).all fastPureEcdhPc = true) :
    EcdhPureLeakOk (aluBlockLeak 0#32 off ops) := by
  refine ecdhPureLeakOk_of_noStore hf fun a w h => ?_
  have hno : ∀ (k : Nat) (l : List (Nat × Operation)),
      LeakEvent.store a w ∉ aluBlockLeak 0#32 k l := by
    intro k l
    induction l generalizing k with
    | nil => simp [aluBlockLeak]
    | cons hd tl ih =>
      rcases hd with ⟨sz, op⟩
      simp only [aluBlockLeak, List.mem_cons, not_or]
      exact ⟨(fun h => nomatch h), ih (k + sz)⟩
  exact hno off ops h

theorem stackOff_in_range {base : BitVec 32} {lim k : Nat}
    (hb : 0x0d30 ≤ base.toNat ∧ base.toNat + lim ≤ 0x1000) (hk : k < lim) :
    0x0d30 ≤ (base + BitVec.ofNat 32 k).toNat ∧ (base + BitVec.ofNat 32 k).toNat < 0x1000 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem stackRange_of_off {base : BitVec 32} {lim k sz : Nat}
    (hb : 0x0d30 ≤ base.toNat ∧ base.toNat + lim ≤ 0x1000) (hk : k + sz ≤ lim) :
    0x0d30 ≤ (base + BitVec.ofNat 32 k).toNat ∧
      (base + BitVec.ofNat 32 k).toNat + sz ≤ 0x1000 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem ecdhPureLeakOk_copyWLoop {srcPtr dstPtr : BitVec 32} {n : Nat}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 4 * n ≤ 0x1000) :
    EcdhPureLeakOk (copyWLoopLeak 0xb20#32 srcPtr dstPtr n) := by
  have hpc : (fetchPcsOfLeak [.fetch 0xb20#32 2, .fetch (0xb20#32 + 2#32) 2,
      .fetch (0xb20#32 + 4#32) 2, .fetch (0xb20#32 + 6#32) 2,
      .fetch (0xb20#32 + 8#32) 2, .fetch (0xb20#32 + 10#32) 2]).all fastPureEcdhPc = true := by
    decide +kernel
  induction n generalizing srcPtr dstPtr with
  | zero => trivial
  | succ k ih =>
    dsimp only [copyWLoopLeak]
    refine EcdhPureLeakOk.append ?_ (ih (stackRange_of_off (lim := 4 * (k + 1)) hd (by omega)))
    refine ecdhPureLeakOk_of_fetch_store (by simpa [fetchPcsOfLeak] using hpc) fun a w h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hd.1, by omega⟩

theorem ecdhPureLeakOk_zeroWLoop {dstPtr : BitVec 32} {n : Nat}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 4 * n ≤ 0x1000) :
    EcdhPureLeakOk (zeroWLoopLeak 0xb48#32 dstPtr n) := by
  have hpc : (fetchPcsOfLeak [.fetch 0xb48#32 4, .fetch (0xb48#32 + 4#32) 2,
      .fetch (0xb48#32 + 6#32) 2, .fetch (0xb48#32 + 8#32) 2]).all fastPureEcdhPc = true := by
    decide +kernel
  induction n generalizing dstPtr with
  | zero => trivial
  | succ k ih =>
    dsimp only [zeroWLoopLeak]
    refine EcdhPureLeakOk.append ?_ (ih (stackRange_of_off (lim := 4 * (k + 1)) hd (by omega)))
    refine ecdhPureLeakOk_of_fetch_store (by simpa [fetchPcsOfLeak] using hpc) fun a w h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hd.1, by omega⟩

theorem ecdhPureLeakOk_cmovWLoop {dstPtr srcPtr : BitVec 32} {n : Nat}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 4 * n ≤ 0x1000) :
    EcdhPureLeakOk (cmovWLoopLeak 0xb30#32 dstPtr srcPtr n) := by
  have hpc : (fetchPcsOfLeak [.fetch 0xb30#32 2, .fetch (0xb30#32 + 2#32) 2,
      .fetch (0xb30#32 + 4#32) 2, .fetch (0xb30#32 + 6#32) 4,
      .fetch (0xb30#32 + 10#32) 2, .fetch (0xb30#32 + 12#32) 2,
      .fetch (0xb30#32 + 14#32) 2, .fetch (0xb30#32 + 16#32) 2,
      .fetch (0xb30#32 + 18#32) 2, .fetch (0xb30#32 + 20#32) 2]).all fastPureEcdhPc = true := by
    decide +kernel
  induction n generalizing dstPtr srcPtr with
  | zero => trivial
  | succ k ih =>
    dsimp only [cmovWLoopLeak]
    refine EcdhPureLeakOk.append ?_ (ih (stackRange_of_off (lim := 4 * (k + 1)) hd (by omega)))
    refine ecdhPureLeakOk_of_fetch_store (by simpa [fetchPcsOfLeak] using hpc) fun a w h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hd.1, by omega⟩

theorem ecdhPureLeakOk_lazyFoldAdd {outPtr ra : BitVec 32}
    (ho : 0x0d30 ≤ outPtr.toNat ∧ outPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (lazyFoldAddLeak 0x88c#32 outPtr ra) := by
  refine ecdhPureLeakOk_of_fetch_store
    (by dsimp only [lazyFoldAddLeak, fetchPcsOfLeak]; decide +kernel) fun a w h => ?_
  dsimp only [lazyFoldAddLeak] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    LeakEvent.store.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨ho.1, by omega⟩
  · exact stackOff_in_range ho (k := 4) (by decide)
  · exact stackOff_in_range ho (k := 8) (by decide)
  · exact stackOff_in_range ho (k := 12) (by decide)
  · exact stackOff_in_range ho (k := 16) (by decide)
  · exact stackOff_in_range ho (k := 20) (by decide)
  · exact stackOff_in_range ho (k := 24) (by decide)
  · exact stackOff_in_range ho (k := 28) (by decide)

theorem ecdhPureLeakOk_lazyFoldSub {outPtr ra : BitVec 32}
    (ho : 0x0d30 ≤ outPtr.toNat ∧ outPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (lazyFoldSubLeak 0x8e8#32 outPtr ra) := by
  refine ecdhPureLeakOk_of_fetch_store
    (by dsimp only [lazyFoldSubLeak, fetchPcsOfLeak]; decide +kernel) fun a w h => ?_
  dsimp only [lazyFoldSubLeak] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    LeakEvent.store.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨ho.1, by omega⟩
  · exact stackOff_in_range ho (k := 4) (by decide)
  · exact stackOff_in_range ho (k := 8) (by decide)
  · exact stackOff_in_range ho (k := 12) (by decide)
  · exact stackOff_in_range ho (k := 16) (by decide)
  · exact stackOff_in_range ho (k := 20) (by decide)
  · exact stackOff_in_range ho (k := 24) (by decide)
  · exact stackOff_in_range ho (k := 28) (by decide)

theorem ecdhPureLeakOk_feAddBody (aPtr bPtr : BitVec 32) :
    EcdhPureLeakOk (feAddBodyLeak 0x944#32 aPtr bPtr) :=
  ecdhPureLeakOk_of_noStore
    (by
      dsimp only [feAddBodyLeak, lazyAddSubLimbLeak]
      simp only [List.cons_append, List.nil_append, fetchPcsOfLeak]
      decide +kernel)
    (fun a w h => by simp [feAddBodyLeak, lazyAddSubLimbLeak] at h)

theorem ecdhPureLeakOk_feSubBody (aPtr bPtr : BitVec 32) :
    EcdhPureLeakOk (feSubBodyLeak 0xa08#32 aPtr bPtr) :=
  ecdhPureLeakOk_of_noStore
    (by
      dsimp only [feSubBodyLeak, lazyAddSubLimbLeak]
      simp only [List.cons_append, List.nil_append, fetchPcsOfLeak]
      decide +kernel)
    (fun a w h => by simp [feSubBodyLeak, lazyAddSubLimbLeak] at h)

theorem ecdhPureLeakOk_feFreezeBody (xPtr : BitVec 32) :
    EcdhPureLeakOk (feFreezeBodyLeak 0xac8#32 xPtr) :=
  ecdhPureLeakOk_of_noStore
    (by dsimp only [feFreezeBodyLeak, fetchPcsOfLeak]; decide +kernel)
    (fun a w h => by simp [feFreezeBodyLeak] at h)

theorem ecdhPureLeakOk_zero8 {dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (zero8Leak dstPtr ra) :=
  EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_zeroWLoop hd))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_copy8 {srcPtr dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (copy8Leak srcPtr dstPtr ra) :=
  EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_copyWLoop hd))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_copy16 {srcPtr dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 64 ≤ 0x1000) :
    EcdhPureLeakOk (copy16Leak srcPtr dstPtr ra) :=
  EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_copyWLoop hd))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_copy8R {dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (copy8RLeak dstPtr ra) :=
  EcdhPureLeakOk.append
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))
    (ecdhPureLeakOk_copy8 hd)

theorem ecdhPureLeakOk_cmov8 {dstPtr srcPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (cmov8Leak dstPtr srcPtr ra) :=
  EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_cmovWLoop hd))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_cmov8R {dstPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (cmov8RLeak dstPtr ra) :=
  EcdhPureLeakOk.append
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))
    (ecdhPureLeakOk_cmov8 hd)

theorem ecdhPureLeakOk_cmov16 {dstPtr srcPtr ra : BitVec 32}
    (hd : 0x0d30 ≤ dstPtr.toNat ∧ dstPtr.toNat + 64 ≤ 0x1000) :
    EcdhPureLeakOk (cmov16Leak dstPtr srcPtr ra) :=
  EcdhPureLeakOk.append
    (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))
      (ecdhPureLeakOk_cmovWLoop hd))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_isZeroOrLoop (ptr : BitVec 32) (n : Nat) :
    EcdhPureLeakOk (isZeroOrLoopLeak ptr n) := by
  have hstep : (fetchPcsOfLeak [.fetch 0x84e#32 2, .fetch 0x850#32 2,
      .fetch 0x852#32 2, .fetch 0x854#32 2, .fetch 0x856#32 2]).all fastPureEcdhPc = true := by
    decide +kernel
  induction n generalizing ptr with
  | zero => trivial
  | succ k ih =>
    dsimp only [isZeroOrLoopLeak]
    exact EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_noStore (by simpa [fetchPcsOfLeak] using hstep)
        (fun _ _ h => by simp at h))
      (ih _)

theorem ecdhPureLeakOk_isZeroFrozen {sp0 ptr ra : BitVec 32}
    (hsp : 0x0d30 ≤ sp0.toNat ∧ sp0.toNat + 8 ≤ 0x1000)
    (hp : 0x0d30 ≤ ptr.toNat ∧ ptr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (isZeroFrozenLeak sp0 ptr ra) := by
  have h4 := stackOff_in_range hsp (k := 4) (by decide)
  unfold isZeroFrozenLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact h4)
      (ecdhPureLeakOk_feFreezeBody ptr))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_lazyFoldAdd hp))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h)))
    (ecdhPureLeakOk_isZeroOrLoop ptr 8))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_ctScanTbl {sp0 ra : BitVec 32}
    (hsp : 0x0d30 ≤ sp0.toNat ∧ sp0.toNat + 0x240 ≤ 0x1000) :
    EcdhPureLeakOk (ctScanTblLeak sp0 ra) := by
  have hit : ∀ i, EcdhPureLeakOk (ctScanIterLeak sp0 i) := fun i =>
    EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_aluBlock (by decide +kernel))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_cmov16 (stackRange_of_off hsp (k := 0x80) (sz := 64) (by decide))))
      (ecdhPureLeakOk_aluBlock (by decide +kernel)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))
  have h4 := stackOff_in_range hsp (k := 4) (by decide)
  unfold ctScanTblLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact h4)
      (ecdhPureLeakOk_aluBlock (by decide +kernel)))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_zeroWLoop (stackRange_of_off hsp (k := 0x80) (sz := 64) (by decide))))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_aluBlock (by decide +kernel)))
      (hit 0)) (hit 1)) (hit 2)) (hit 3))
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                   decide +kernel) (fun _ _ h => by simp at h))

theorem ecdhPureLeakOk_cnegLazy {sp0 ptr ra : BitVec 32}
    (hsp : 0x0d30 ≤ sp0.toNat ∧ sp0.toNat + 0x140 ≤ 0x1000)
    (hp : 0x0d30 ≤ ptr.toNat ∧ ptr.toNat + 32 ≤ 0x1000) :
    EcdhPureLeakOk (cnegLazyLeak sp0 ptr ra) := by
  have h4 := stackOff_in_range hsp (k := 4) (by decide)
  have h24 := stackOff_in_range hsp (k := 0x18) (by decide)
  unfold cnegLazyLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]
                                         decide +kernel) fun a w h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          LeakEvent.store.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h4
        · exact ⟨hsp.1, by omega⟩
        · exact h24)
      (ecdhPureLeakOk_zero8 (stackRange_of_off hsp (k := 0x120) (sz := 32) (by decide))))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_feSubBody (sp0 + 0x120#32) ptr))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_lazyFoldSub (stackRange_of_off hsp (k := 0x120) (sz := 32) (by decide))))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h)))
      (ecdhPureLeakOk_cmov8 hp))
      (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]
                                     decide +kernel) (fun _ _ h => by simp at h))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
