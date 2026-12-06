/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.LimbKernel
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas

import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Bounds, Concrete Refinement & Single-Step Proofs (`LeanQbe.T.FastInterp.LimbKernelBodyLemmas`)

Establishes:
1. `stepCarry_eq_evalAddc` / `stepCarry_eq_evalSubb`: exact equivalence with `Descr` arithmetic.
2. `checkLimbBounds_iff_safe`: `O(1)` unboxed bounds check soundness and completeness.
3. `carryLoopCore_refines_mem64`: zero-check `ByteArray` loop refines `carryLoopMem64`.
4. `checkLimbKernelAt_sound` & `limbKernel_n_iter_equiv`: exact `n`-iteration equivalence
   between the recognized bytecode loop (`AVM.run`) and `execLimbKernelAVM`, preserving
   `FrameAgree` on live exit slots and matching traps.
5. `limbKernel_concrete_equiv`: end-to-end concrete `execLimbKernelFrame` ↔ `AVM.run` theorem.

All theorems are `<= std3` (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved axioms.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native
set_option autoImplicit false

/-! ## 1. Arithmetic & Bounds-Check Equivalence -/

public theorem stepCarry_eq_evalAddc (a b c : UInt64) :
    stepCarry .add a b c = evalAddc 64 0xffffffffffffffff a b c := by
  unfold stepCarry evalAddc
  simp

public theorem u64_and_allOnes (x : UInt64) : x &&& 0xffffffffffffffff = x := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 := by decide
  rw [UInt64.toBitVec_and, h1, BitVec.and_allOnes]

public theorem stepCarry_eq_evalSubb (a b c : UInt64) :
    stepCarry .sub a b c = evalSubb 0xffffffffffffffff a b c := by
  unfold stepCarry evalSubb
  simp [u64_and_allOnes]

private theorem rangeOkU64_iff_safe {lo hi base : UInt64} {memSize : Nat}
    (hsz : memSize < USize.size) :
    rangeOkU64 memSize.toUInt64 lo hi base = true ↔ ptrRangeSafe lo hi base memSize := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : memSize.toUInt64.toNat = memSize := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hok hlt
    have hltD : decide (lo < hi) = true := decide_eq_true hlt
    unfold rangeOkU64 at hok
    simp only [hltD, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hb, hhi⟩
    have hbNat : base.toNat ≤ memSize.toUInt64.toNat := hb
    have hsub : (memSize.toUInt64 - base).toNat = memSize - base.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
    have hshr : ((memSize.toUInt64 - base) >>> 3).toNat = (memSize - base.toNat) / 8 := by
      have hm : UInt64.toNat 3 % 64 = 3 := by decide
      rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
    have hhiNat : hi.toNat ≤ ((memSize.toUInt64 - base) >>> 3).toNat := hhi
    omega
  · intro hp
    unfold rangeOkU64
    by_cases hlt : lo < hi
    · have hfit := hp hlt
      have hbNat : base.toNat ≤ memSize.toUInt64.toNat := by omega
      have hb : base ≤ memSize.toUInt64 := hbNat
      have hsub : (memSize.toUInt64 - base).toNat = memSize - base.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
      have hshr : ((memSize.toUInt64 - base) >>> 3).toNat = (memSize - base.toNat) / 8 := by
        have hm : UInt64.toNat 3 % 64 = 3 := by decide
        rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
      have hhi : hi ≤ (memSize.toUInt64 - base) >>> 3 := by
        show hi.toNat ≤ ((memSize.toUInt64 - base) >>> 3).toNat; omega
      simp [hb, hhi]
    · simp [hlt]

public theorem checkLimbBounds_iff_safe (kA kB : LimbSrcKind)
    (i lim pA na pB nb pOut : UInt64) (mem : ByteArray) :
    checkLimbBounds kA kB i lim pA na pB nb pOut mem = true ↔
      LimbLoopSafe kA kB i lim pA na pB nb pOut mem.size := by
  constructor
  · intro hchk
    by_cases hsz : mem.size < USize.size
    · refine ⟨hsz, fun hlt => ?_⟩
      have hltD : decide (i < lim) = true := decide_eq_true hlt
      simp only [checkLimbBounds, hsz, ↓reduceDIte, hltD, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hA, hB⟩, hO⟩
      have srcOf : ∀ {k : LimbSrcKind} {base len : UInt64},
          srcOkU64 k mem.size.toUInt64 i lim base len = true →
          srcRangeSafe k i lim base len mem.size := by
        intro k base len hs
        cases k with
        | zero => trivial
        | uncond => exact (rangeOkU64_iff_safe hsz).mp hs
        | cond => exact (rangeOkU64_iff_safe hsz).mp hs
      exact ⟨srcOf hA, srcOf hB, (rangeOkU64_iff_safe hsz).mp hO⟩
    · simp [checkLimbBounds, hsz] at hchk
  · rintro ⟨hsz, hrest⟩
    simp only [checkLimbBounds, hsz, ↓reduceDIte]
    by_cases hlt : i < lim
    · obtain ⟨hA, hB, hO⟩ := hrest hlt
      have srcTo : ∀ {k : LimbSrcKind} {base len : UInt64},
          srcRangeSafe k i lim base len mem.size →
          srcOkU64 k mem.size.toUInt64 i lim base len = true := by
        intro k base len hs
        cases k with
        | zero => rfl
        | uncond => exact (rangeOkU64_iff_safe hsz).mpr hs
        | cond => exact (rangeOkU64_iff_safe hsz).mpr hs
      simp [hlt, srcTo hA, srcTo hB, (rangeOkU64_iff_safe hsz).mpr hO]
    · simp [hlt]

/-! ## 2. Concrete `ByteArray` ↔ `Mem 64` Refinement -/

private theorem memLoad8_eq_loadBytes {m : Mem 64} {addr v : UInt64}
    (h : AVM.memLoad m 8 false addr 0xffffffffffffffff = some v) :
    ∃ bs : List UInt8, m.loadBytes addr.toBitVec 8 = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) := by
  unfold AVM.memLoad at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, rfl⟩ := h
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hz
  obtain ⟨bs, hbs, rfl⟩ := hz
  refine ⟨bs, hbs, ?_⟩
  rw [u64_and_allOnes, int_ofBytes_eq_nat_ofBytes, Int.toNat_natCast]

private theorem readLimbFast_eq_mem64 {mem : ByteArray} {m : Mem 64} (src : LimbSrc)
    (f : List UInt64) (i lim : UInt64) (hsz : mem.size < USize.size) (hlt : i < lim)
    (hsafe : srcRangeSafe src.kind i lim (AVM.frameGet f src.ptrSlot)
      (AVM.frameGet f src.lenSlot) mem.size)
    {av : UInt64} (href : MemRefines mem m)
    (hread : readLimbMem64 m src f i = some av) :
    readLimbFast src.kind i lim (AVM.frameGet f src.ptrSlot)
      (AVM.frameGet f src.lenSlot) mem hsz hlt hsafe = av := by
  cases src with
  | zero =>
    simp only [readLimbMem64, Option.some.injEq] at hread
    exact hread
  | uncond ptr =>
    simp only [readLimbMem64] at hread
    obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
    have hadr : UInt64.ofBitVec (limbAddr (AVM.frameGet f ptr) i).toBitVec =
        limbAddr (AVM.frameGet f ptr) i := rfl
    dsimp only [LimbSrc.kind, LimbSrc.ptrSlot, LimbSrc.lenSlot] at hsafe ⊢
    dsimp only [readLimbFast]
    exact ld8_of_loadBytes href hsz hload
      (by simpa [hadr] using ptrRangeSafe_addr_ok hsafe hsz hlt)
  | cond ptr len =>
    simp only [readLimbMem64] at hread
    dsimp only [LimbSrc.kind, LimbSrc.ptrSlot, LimbSrc.lenSlot] at hsafe ⊢
    dsimp only [readLimbFast]
    by_cases hc : i < AVM.frameGet f len
    · simp only [hc, ↓reduceIte, ↓reduceDIte] at hread ⊢
      obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
      have hadr : UInt64.ofBitVec (limbAddr (AVM.frameGet f ptr) i).toBitVec =
          limbAddr (AVM.frameGet f ptr) i := rfl
      have hltHi : i < (if AVM.frameGet f len < lim then AVM.frameGet f len else lim) := by
        split <;> assumption
      exact ld8_of_loadBytes href hsz hload
        (by simpa [hadr] using ptrRangeSafe_addr_ok hsafe hsz hltHi)
    · simp only [hc, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at hread ⊢
      exact hread

public theorem readLimbFast1_eq_mem64 {mem : ByteArray} {m : Mem 64} (src : LimbSrc)
    (f : List UInt64) (i : UInt64) (hsz : mem.size < USize.size)
    (hok : srcAddr1OkU64 src.kind mem.size.toUInt64 i
      (AVM.frameGet f src.ptrSlot) (AVM.frameGet f src.lenSlot) = true)
    {av : UInt64} (href : MemRefines mem m)
    (hread : readLimbMem64 m src f i = some av) :
    readLimbFast1 src.kind i (AVM.frameGet f src.ptrSlot)
      (AVM.frameGet f src.lenSlot) mem hsz hok = av := by
  cases src with
  | zero =>
    simp only [readLimbMem64, Option.some.injEq] at hread
    exact hread
  | uncond ptr =>
    simp only [readLimbMem64] at hread
    obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
    have hadr : UInt64.ofBitVec (limbAddr (AVM.frameGet f ptr) i).toBitVec =
        limbAddr (AVM.frameGet f ptr) i := rfl
    dsimp only [LimbSrc.kind, LimbSrc.ptrSlot, LimbSrc.lenSlot] at hok ⊢
    dsimp only [readLimbFast1]
    exact ld8_of_loadBytes href hsz hload (by simpa [hadr] using addr8OkU64_lt hsz hok)
  | cond ptr len =>
    simp only [readLimbMem64] at hread
    dsimp only [LimbSrc.kind, LimbSrc.ptrSlot, LimbSrc.lenSlot] at hok ⊢
    dsimp only [readLimbFast1]
    by_cases hc : i < AVM.frameGet f len
    · simp only [hc, ↓reduceIte, ↓reduceDIte] at hread ⊢
      obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
      have hadr : UInt64.ofBitVec (limbAddr (AVM.frameGet f ptr) i).toBitVec =
          limbAddr (AVM.frameGet f ptr) i := rfl
      have hok' : addr8OkU64 mem.size.toUInt64 (limbAddr (AVM.frameGet f ptr) i) = true := by
        have hnc : (!(i < AVM.frameGet f len)) = false := by simp [hc]
        simpa [srcAddr1OkU64, hnc] using hok
      exact ld8_of_loadBytes href hsz hload (by simpa [hadr] using addr8OkU64_lt hsz hok')
    · simp only [hc, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at hread ⊢
      exact hread

private theorem int_toBytes_natCast' (n k : Nat) :
    Int.toBytes n (k : Int) = Nat.toBytes n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Int.toBytes, Nat.toBytes, Int.take, Nat.take]
    have hmod : ((k : Int) % (2 : Int) ^ 8).toNat = k % 2 ^ 8 := by
      rw [show (2 : Int) ^ 8 = ((2 ^ 8 : Nat) : Int) by decide, ← Int.natCast_emod]; rfl
    have hdiv : (k : Int) / 256 = ((k / 256 : Nat) : Int) := rfl
    rw [hmod, hdiv, ih (k / 256)]

public theorem st8_refines_memStore {mem : ByteArray} {m m' : Mem 64} {addr val : UInt64}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hst : AVM.memStore m 8 addr val = some m')
    (h : addr.toUSize.toNat + 7 < mem.size) :
    (st8 mem addr.toUSize val h hsz).size = mem.size ∧
      MemRefines (st8 mem addr.toUSize val h hsz) m' := by
  unfold AVM.memStore at hst
  cases hli : m.loadInt addr.toBitVec 8 with
  | none => simp [hli] at hst
  | some z =>
    simp only [hli, Option.some.injEq] at hst
    subst hst
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hli
    obtain ⟨oldBs, hload, -⟩ := hli
    have hfit := (memRefines_loadBytes href hsz (by decide) hload).1
    have husz : USize.size ≤ 2 ^ 64 := USize.size_le
    have hoff : addr.toUSize.toNat = addr.toBitVec.toNat := by
      have ha : addr.toNat = addr.toBitVec.toNat := rfl
      have haLt : addr.toNat < USize.size := by omega
      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt haLt]; exact ha
    let mem' := writeBytesNatIn mem addr.toBitVec.toNat 8 val.toNat
    have hmem'_sz : mem'.size = mem.size := writeBytesNatIn_size ..
    have hmem'_list : mem'.data.toList =
        mem.data.toList.take addr.toBitVec.toNat ++ Nat.toBytes 8 val.toNat ++
        mem.data.toList.drop (addr.toBitVec.toNat + 8) :=
      writeBytesNatIn_data_toList mem addr.toBitVec.toNat 8 val.toNat hfit
    have hst_eq : st8 mem addr.toUSize val h hsz = mem' := by
      rw [st8_eq_spec]; unfold st8Spec stKSpec; rw [hoff]
    have hm'_eq : m.storeInt addr.toBitVec 8 (val.toNat : Int) =
        m.storeBytes addr.toBitVec (Nat.toBytes 8 val.toNat) := by
      rw [mem_storeInt_def, int_toBytes_natCast']
    rw [hst_eq, hm'_eq]
    exact ⟨hmem'_sz, memRefines_storeBytes href hsz (by decide) hload
      (Nat.toBytes_length 8 val.toNat) hmem'_sz hmem'_list⟩

public theorem carryLoopCore_refines_mem64 {op : CarryOp} {srcA srcB : LimbSrc} {sOut : Slot}
    {f : List UInt64} {lim : UInt64} :
    ∀ (n : Nat) (i c c' : UInt64) (m m' : Mem 64) (mem : ByteArray)
      (hsafe : LimbLoopSafe srcA.kind srcB.kind i lim
        (AVM.frameGet f srcA.ptrSlot) (AVM.frameGet f srcA.lenSlot)
        (AVM.frameGet f srcB.ptrSlot) (AVM.frameGet f srcB.lenSlot)
        (AVM.frameGet f sOut) mem.size),
      n = lim.toNat - i.toNat →
      MemRefines mem m →
      carryLoopMem64 op srcA srcB sOut f lim n i c m = some (c', m') →
      (carryLoopCore op srcA.kind srcB.kind i lim c
          (AVM.frameGet f srcA.ptrSlot) (AVM.frameGet f srcA.lenSlot)
          (AVM.frameGet f srcB.ptrSlot) (AVM.frameGet f srcB.lenSlot)
          (AVM.frameGet f sOut) mem hsafe).1 = c' ∧
        MemRefines
          (carryLoopCore op srcA.kind srcB.kind i lim c
            (AVM.frameGet f srcA.ptrSlot) (AVM.frameGet f srcA.lenSlot)
            (AVM.frameGet f srcB.ptrSlot) (AVM.frameGet f srcB.lenSlot)
            (AVM.frameGet f sOut) mem hsafe).2 m' ∧
        (carryLoopCore op srcA.kind srcB.kind i lim c
          (AVM.frameGet f srcA.ptrSlot) (AVM.frameGet f srcA.lenSlot)
          (AVM.frameGet f srcB.ptrSlot) (AVM.frameGet f srcB.lenSlot)
          (AVM.frameGet f sOut) mem hsafe).2.size = mem.size := by
  intro n
  induction n with
  | zero =>
    intro i c c' m m' mem hsafe hn href hloop
    have hnot : ¬ (i < lim) := by
      intro hlt; have : i.toNat < lim.toNat := hlt; omega
    simp only [carryLoopMem64, Option.some.injEq, Prod.mk.injEq] at hloop
    obtain ⟨rfl, rfl⟩ := hloop
    unfold carryLoopCore
    simp [hnot, href]
  | succ k ih =>
    intro i c c' m m' mem hsafe hn href hloop
    have hlt : i < lim := by
      have : i.toNat < lim.toNat := by omega
      exact this
    have hltNat : i.toNat < lim.toNat := hlt
    have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
    have hstep : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
    simp only [carryLoopMem64, stepCarryMem64, hlt, ↓reduceIte] at hloop
    cases hrA : readLimbMem64 m srcA f i with
    | none => simp [hrA] at hloop
    | some av =>
      simp only [hrA] at hloop
      cases hrB : readLimbMem64 m srcB f i with
      | none => simp [hrB] at hloop
      | some bv =>
        simp only [hrB] at hloop
        cases hm1 : AVM.memStore m 8 (limbAddr (AVM.frameGet f sOut) i)
            (stepCarry op av bv c).1 with
        | none => simp [hm1] at hloop
        | some m1 =>
          simp only [hm1] at hloop
          unfold carryLoopCore
          simp only [hlt, ↓reduceDIte]
          have hA_eq := readLimbFast_eq_mem64 srcA f i lim hsafe.1 hlt (hsafe.2 hlt).1 href hrA
          have hB_eq := readLimbFast_eq_mem64 srcB f i lim hsafe.1 hlt (hsafe.2 hlt).2.1 href hrB
          rw [hA_eq, hB_eq]
          let hOut := ptrRangeSafe_addr_ok (hsafe.2 hlt).2.2 hsafe.1 hlt
          obtain ⟨hsz', href1⟩ := st8_refines_memStore href hsafe.1 hm1 hOut
          have ihRes := ih (i + 1) (stepCarry op av bv c).2 c' m1 m'
            (st8 mem (limbAddr (AVM.frameGet f sOut) i).toUSize
              (stepCarry op av bv c).1 hOut hsafe.1)
            (by rw [hsz']; exact limbLoopSafe_step hsafe hlt)
            (by omega) href1 hloop
          exact ⟨ihRes.1, ihRes.2.1, ihRes.2.2.trans hsz'⟩

public theorem frameGet_frameSet_same (f : List UInt64) (s : Slot) (v : UInt64)
    (hs : s.toNat < f.length) :
    AVM.frameGet (AVM.frameSet f s v) s = v := by
  simp only [AVM.frameGet, AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set,
    hs, ↓reduceIte]; rfl

public theorem frameGet_frameSet_other (f : List UInt64) {d s : Slot} (v : UInt64)
    (hne : d ≠ s) :
    AVM.frameGet (AVM.frameSet f d v) s = AVM.frameGet f s := by
  have hneN : d.toNat ≠ s.toNat := fun h => hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  simp only [AVM.frameGet, AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set,
    hneN, ↓reduceIte]

public theorem runLimbKernelRaw_refines_execAVM {desc : LimbKernelDesc} {fnEntry : Nat}
    {s : AVM.State} {mem : ByteArray} {i' c' : UInt64} {mem' : ByteArray} {sExec : AVM.State}
    (hrot : desc.isRotated = false)
    (hsIdxNe : desc.sIdx ≠ desc.sCarry) (hFrameLen : desc.sCarry.toNat < s.frame.length)
    (hsIdxLen : desc.sIdx.toNat < s.frame.length)
    (href : MemRefines mem s.mem)
    (hraw : runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sCarry)
      (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
      (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
      (AVM.frameGet s.frame desc.sOut) mem = some (i', c', mem'))
    (hexec : execLimbKernelAVM desc fnEntry s = some sExec) :
    AVM.frameGet sExec.frame desc.sIdx = i' ∧
      AVM.frameGet sExec.frame desc.sCarry = c' ∧
      MemRefines mem' sExec.mem ∧
      mem'.size = mem.size := by
  unfold runLimbKernelRaw at hraw
  unfold execLimbKernelAVM at hexec
  simp only [hrot, Bool.false_eq_true, ↓reduceIte] at hexec
  by_cases hchk : checkLimbBounds desc.srcA.kind desc.srcB.kind
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
      (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
      (AVM.frameGet s.frame desc.sOut) mem = true
  · simp only [hchk, ↓reduceDIte] at hraw
    by_cases hlt : AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim
    · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hraw hexec
      cases hloop : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
          (AVM.frameGet s.frame desc.sLim)
          ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat)
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => simp [hloop] at hraw hexec
      | some res =>
        obtain ⟨cAbs, mAbs⟩ := res
        simp only [hloop, Option.some.injEq] at hexec
        subst hexec
        have hsafe := (checkLimbBounds_iff_safe desc.srcA.kind desc.srcB.kind
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
          (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
          (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
          (AVM.frameGet s.frame desc.sOut) mem).mp hchk
        have hcore := carryLoopCore_refines_mem64
          ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat)
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry)
          cAbs s.mem mAbs mem hsafe rfl href hloop
        have hpair : i' = AVM.frameGet s.frame desc.sLim ∧
            (c', mem') = carryLoopCore desc.op desc.srcA.kind desc.srcB.kind
              (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
              (AVM.frameGet s.frame desc.sCarry)
              (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
              (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
              (AVM.frameGet s.frame desc.sOut) mem hsafe := by
          rcases desc with ⟨dop, dsrcA, dsrcB, dsOut, dsIdx, dsLim, dsCarry, dh, db, de, drot⟩
          cases dop <;> cases dsrcA <;> cases dsrcB <;>
            · simp only [LimbSrc.kind, LimbSrc.ptrSlot, LimbSrc.lenSlot,
                Option.some.injEq, Prod.mk.injEq] at hraw ⊢
              obtain ⟨rfl, rfl, rfl⟩ := hraw
              exact ⟨rfl, rfl⟩
        have hfIdx : AVM.frameGet
            (AVM.frameSet (AVM.frameSet s.frame desc.sIdx (AVM.frameGet s.frame desc.sLim))
              desc.sCarry cAbs) desc.sIdx = AVM.frameGet s.frame desc.sLim := by
          rw [frameGet_frameSet_other _ _ hsIdxNe.symm]
          exact frameGet_frameSet_same _ _ _ hsIdxLen
        have hfCarry : AVM.frameGet
            (AVM.frameSet (AVM.frameSet s.frame desc.sIdx (AVM.frameGet s.frame desc.sLim))
              desc.sCarry cAbs) desc.sCarry = cAbs :=
          frameGet_frameSet_same _ _ _
            (by simp only [AVM.frameSet, List.length_set]; exact hFrameLen)
        have hcEq : c' = cAbs := by rw [← hcore.1, ← congrArg Prod.fst hpair.2]
        have hmRef : MemRefines mem' mAbs := by
          have h := hcore.2.1
          rwa [← congrArg Prod.snd hpair.2] at h
        have hmSz : mem'.size = mem.size := by
          have h := hcore.2.2
          rwa [← congrArg Prod.snd hpair.2] at h
        exact ⟨hfIdx.trans hpair.1.symm, hfCarry.trans hcEq.symm, hmRef, hmSz⟩
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hraw hexec
      obtain ⟨rfl, rfl, rfl⟩ := hraw
      subst hexec
      exact ⟨rfl, rfl, href, rfl⟩
  · simp [hchk] at hraw

private theorem runLimbKernelRaw_lt {op : CarryOp} {kA kB : LimbSrcKind}
    {i lim c pA na pB nb pOut : UInt64} {mem : ByteArray}
    (hchk : checkLimbBounds kA kB i lim pA na pB nb pOut mem = true) (hlt : i < lim) :
    runLimbKernelRaw op kA kB i lim c pA na pB nb pOut mem =
      let p := carryLoopCore op kA kB i lim c pA na pB nb pOut mem
        ((checkLimbBounds_iff_safe kA kB i lim pA na pB nb pOut mem).mp hchk)
      some (lim, p.1, p.2) := by
  unfold runLimbKernelRaw; simp only [hchk, ↓reduceDIte, hlt]
  cases op <;> cases kA <;> cases kB <;> rfl

private theorem runLimbKernelRaw_ge {op : CarryOp} {kA kB : LimbSrcKind}
    {i lim c pA na pB nb pOut : UInt64} {mem : ByteArray}
    (hchk : checkLimbBounds kA kB i lim pA na pB nb pOut mem = true) (hnlt : ¬ i < lim) :
    runLimbKernelRaw op kA kB i lim c pA na pB nb pOut mem = some (i, c, mem) := by
  unfold runLimbKernelRaw; simp only [hchk, ↓reduceDIte, hnlt]

/-- Zero-check rotated `runLimbKernelRot` refines `execLimbKernelAVM` when `isRotated = true`. -/
public theorem runLimbKernelRot_refines_execAVM
    {desc : LimbKernelDesc} {fnEntry : Nat} {s : AVM.State} {mem : ByteArray}
    {i' c' : UInt64} {mem' : ByteArray} {sExec : AVM.State}
    (hrot : desc.isRotated = true) (hsIdxNe : desc.sIdx ≠ desc.sCarry)
    (hsCarryLen : desc.sCarry.toNat < s.frame.length)
    (hsIdxLen : desc.sIdx.toNat < s.frame.length) (href : MemRefines mem s.mem)
    (hraw : runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sCarry)
      (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
      (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
      (AVM.frameGet s.frame desc.sOut) mem = some (i', c', mem'))
    (hexec : execLimbKernelAVM desc fnEntry s = some sExec) :
    AVM.frameGet sExec.frame desc.sIdx = i' ∧ AVM.frameGet sExec.frame desc.sCarry = c' ∧
      MemRefines mem' sExec.mem ∧ mem'.size = mem.size := by
  unfold runLimbKernelRot at hraw
  by_cases hchk : checkLimbBoundsRot desc.srcA.kind desc.srcB.kind
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
      (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
      (AVM.frameGet s.frame desc.sOut) mem = true
  · have hchk0 := hchk; unfold checkLimbBoundsRot at hchk
    by_cases hsz : mem.size < USize.size
    · simp only [hsz, ↓reduceDIte, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hokA, hokB⟩, hokO⟩, hchkRest⟩
      unfold execLimbKernelAVM at hexec; simp only [hrot, ↓reduceIte] at hexec
      cases hstep : stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => simp [hstep] at hexec
      | some p1 =>
        obtain ⟨c1, m1⟩ := p1; simp only [hstep] at hexec; unfold stepCarryMem64 at hstep
        cases hrA : readLimbMem64 s.mem desc.srcA s.frame (AVM.frameGet s.frame desc.sIdx) with
        | none => simp [hrA] at hstep
        | some av =>
          cases hrB : readLimbMem64 s.mem desc.srcB s.frame (AVM.frameGet s.frame desc.sIdx) with
          | none => simp [hrA, hrB] at hstep
          | some bv =>
            simp only [hrA, hrB] at hstep
            cases hst : AVM.memStore s.mem 8 (limbAddr (AVM.frameGet s.frame desc.sOut)
                (AVM.frameGet s.frame desc.sIdx))
                (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).1 with
            | none => simp [hst] at hstep
            | some m1' =>
              simp only [hst, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              have hAv := readLimbFast1_eq_mem64 desc.srcA s.frame
                (AVM.frameGet s.frame desc.sIdx) hsz hokA href hrA
              have hBv := readLimbFast1_eq_mem64 desc.srcB s.frame
                (AVM.frameGet s.frame desc.sIdx) hsz hokB href hrB
              have hOutLt := addr8OkU64_lt hsz hokO
              obtain ⟨hMem1Sz, hMem1Ref⟩ := st8_refines_memStore href hsz hst hOutLt
              simp only [hchk0, ↓reduceDIte, hAv, hBv] at hraw
              have hSafeRest : LimbLoopSafe desc.srcA.kind desc.srcB.kind
                  (AVM.frameGet s.frame desc.sIdx + 1) (AVM.frameGet s.frame desc.sLim)
                  (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
                  (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
                  (AVM.frameGet s.frame desc.sOut)
                  (st8 mem (limbAddr (AVM.frameGet s.frame desc.sOut)
                      (AVM.frameGet s.frame desc.sIdx)).toUSize
                    (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).1
                    hOutLt hsz).size := by
                rw [hMem1Sz]; exact (checkLimbBounds_iff_safe _ _ _ _ _ _ _ _ _ mem).mp hchkRest
              have hChkRest1 := (checkLimbBounds_iff_safe _ _ _ _ _ _ _ _ _ _).mpr hSafeRest
              by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
              · rw [runLimbKernelRaw_lt hChkRest1 hlt1] at hraw
                simp only [Option.some.injEq, Prod.mk.injEq] at hraw
                rcases hraw with ⟨rfl, rfl, rfl⟩; simp only [hlt1, ↓reduceIte] at hexec
                cases htail : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
                    (AVM.frameGet s.frame desc.sLim) ((AVM.frameGet s.frame desc.sLim).toNat -
                      (AVM.frameGet s.frame desc.sIdx + 1).toNat)
                    (AVM.frameGet s.frame desc.sIdx + 1)
                    (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).2 m1' with
                | none => rw [htail] at hexec; cases hexec
                | some pair =>
                  obtain ⟨c', m'⟩ := pair; simp only [htail, Option.some.injEq] at hexec
                  subst hexec
                  obtain ⟨hF, hR, hS⟩ := carryLoopCore_refines_mem64 _ _ _ _ _ _ _
                    hSafeRest rfl hMem1Ref htail
                  exact ⟨(by rw [frameGet_frameSet_other _ _ hsIdxNe.symm]
                             exact frameGet_frameSet_same _ _ _ hsIdxLen),
                    (by rw [frameGet_frameSet_same _ _ _ (by simp [AVM.frameSet, hsCarryLen])]
                        exact hF.symm), hF ▸ hR, hS.trans hMem1Sz⟩
              · rw [runLimbKernelRaw_ge hChkRest1 hlt1] at hraw
                simp only [Option.some.injEq, Prod.mk.injEq] at hraw
                rcases hraw with ⟨rfl, rfl, rfl⟩
                simp only [hlt1, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
                exact ⟨(by rw [frameGet_frameSet_other _ _ hsIdxNe.symm]
                           exact frameGet_frameSet_same _ _ _ hsIdxLen),
                  frameGet_frameSet_same _ _ _ (by simp [AVM.frameSet, hsCarryLen]),
                  hMem1Ref, hMem1Sz⟩
    · simp [hsz] at hchk
  · simp [hchk] at hraw

/-! ## 3. Symbolic Loop Body Invariants & Single-Step Soundness -/

public theorem fn_code_props {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    0 < fn.codeLen.toNat ∧ fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
      fn.arity.toNat ≤ fn.numSlots.toNat := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨_, _⟩, _⟩, hall⟩ := hwf
  rw [Array.all_eq_true] at hall
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
  have h1 := hall i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2⟩

public theorem extractSlice_get?_eq {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} (hk : k < slice.size) :
    P.code[fn.entry.toNat + k]? = slice[k]? := by
  subst hslice
  simp only [extractSlice, Array.size_map, Array.size_range] at hk ⊢
  rw [Array.getElem?_map, Array.getElem?_range]
  have hlt : fn.entry.toNat + k < P.code.size := by omega
  simp [hk, Array.getD, hlt]

private theorem u64_shl3_eq_mul8 (x : UInt64) : x <<< 3 = x * 8 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show (x <<< 3).toNat = (x * 8).toNat
  have hm : UInt64.toNat 3 % 64 = 3 := by decide
  rw [UInt64.toNat_shiftLeft, hm, UInt64.toNat_mul, Nat.shiftLeft_eq]
  simp

public theorem avm_run_step_next {P : Prog} {s s' s'' : AVM.State} {k : Nat}
    (hstep : AVM.step P s = .next s') (hr : ∀ r, AVM.run P (k + r) s' = AVM.run P r s'') :
    ∀ r, AVM.run P ((1 + k) + r) s = AVM.run P r s'' := by
  intro r
  rw [show (1 + k) + r = (k + r) + 1 by omega]
  dsimp only [AVM.run]
  rw [hstep]
  exact hr r

public theorem avm_run_compose {P : Prog} {s0 s1 s2 : AVM.State} {k1 k2 : Nat}
    (h1 : ∀ r, AVM.run P (k1 + r) s0 = AVM.run P r s1)
    (h2 : ∀ r, AVM.run P (k2 + r) s1 = AVM.run P r s2) :
    ∀ r, AVM.run P ((k1 + k2) + r) s0 = AVM.run P r s2 := by
  intro r
  rw [Nat.add_assoc, h1 (k2 + r), h2 r]

public theorem avm_run_compose_trap {P : Prog} {s0 s1 : AVM.State} {k1 k2 : Nat}
    (h1 : ∀ r, AVM.run P (k1 + r) s0 = AVM.run P r s1)
    (h2 : ∀ r, AVM.run P (k2 + 1 + r) s1 = .trap) :
    ∀ r, AVM.run P ((k1 + k2) + 1 + r) s0 = .trap := by
  intro r
  rw [Nat.add_assoc k1 k2 1, Nat.add_assoc k1 (k2 + 1) r, h1 (k2 + 1 + r)]
  exact h2 r

/-- Exact value of a symbolic slot expression relative to iteration-entry `(f0, m0)`. -/
@[expose] public def evalSymVal (st : SymState) (sIdx : Slot) (f0 : List UInt64) (m0 : Mem 64) :
    SymVal → Option UInt64
  | .unk => none
  | .init s => some (AVM.frameGet f0 s)
  | .zero => some 0
  | .byteOff si => if si == sIdx then some (AVM.frameGet f0 sIdx <<< 3) else none
  | .ptrOff base si =>
    if si == sIdx then some (limbAddr (AVM.frameGet f0 base) (AVM.frameGet f0 sIdx)) else none
  | .limbOf src => readLimbMem64 m0 src f0 (AVM.frameGet f0 sIdx)
  | .condBool len si =>
    if si == sIdx then
      some (if AVM.frameGet f0 sIdx < AVM.frameGet f0 len then 1 else 0)
    else none
  | .carryLo =>
    match st.arithOp, st.srcA?, st.srcB?, st.sCarry? with
    | some op, some sA, some sB, some sC =>
      match readLimbMem64 m0 sA f0 (AVM.frameGet f0 sIdx),
            readLimbMem64 m0 sB f0 (AVM.frameGet f0 sIdx) with
      | some av, some bv => some (stepCarry op av bv (AVM.frameGet f0 sC)).1
      | _, _ => none
    | _, _, _, _ => none
  | .carryHi =>
    match st.arithOp, st.srcA?, st.srcB?, st.sCarry? with
    | some op, some sA, some sB, some sC =>
      match readLimbMem64 m0 sA f0 (AVM.frameGet f0 sIdx),
            readLimbMem64 m0 sB f0 (AVM.frameGet f0 sIdx) with
      | some av, some bv => some (stepCarry op av bv (AVM.frameGet f0 sC)).2
      | _, _ => none
    | _, _, _, _ => none
  | .nextIdx si => if si == sIdx then some (AVM.frameGet f0 sIdx + 1) else none

/-- Pure static invariants on symbolic state `st`. -/
public structure StaticInv (ns : Nat) (st : SymState) : Prop where
  slotsSz : st.slots.size = ns
  writtenSz : st.written.size = ns
  unwrittenInit : ∀ k, k < ns → st.written.getD k false = false →
    st.slots.getD k .unk = .init (UInt16.ofNat k)
  arithFields :
    (st.arithDone = false ∧ st.arithOp = none ∧ st.srcA? = none ∧ st.srcB? = none ∧
      st.sCarry? = none ∧ st.sOut? = none ∧ st.stored = false ∧
      ∀ k, st.slots.getD k .unk ≠ .carryLo ∧ st.slots.getD k .unk ≠ .carryHi) ∨
    (st.arithDone = true ∧ ∃ op sA sB sC,
      st.arithOp = some op ∧ st.srcA? = some sA ∧ st.srcB? = some sB ∧
      st.sCarry? = some sC)
  storedFields : st.stored = true →
    st.arithDone = true ∧ ∃ sOut, st.sOut? = some sOut

/-- Runtime invariant linking symbolic state `st` to actual VM state `s` during one iteration
started at `(f0, m0)` (`ns = f0.length`). -/
public structure SymStateRel (ns : Nat) (sIdx : Slot) (f0 : List UInt64) (m0 : Mem 64)
    (st : SymState) (s : AVM.State) : Prop where
  static : StaticInv ns st
  fLen : s.frame.length = ns
  f0Len : f0.length = ns
  slotMatch : ∀ k, k < ns →
    match st.slots.getD k .unk with
    | .unk => True
    | sv => ∃ v, evalSymVal st sIdx f0 m0 sv = some v ∧ s.frame.getD k 0 = v
  memBeforeStore : st.stored = false → s.mem = m0
  memAfterStore : st.stored = true →
    ∃ op sA sB sOut sC av bv m1,
      st.arithOp = some op ∧ st.srcA? = some sA ∧ st.srcB? = some sB ∧
      st.sOut? = some sOut ∧ st.sCarry? = some sC ∧
      readLimbMem64 m0 sA f0 (AVM.frameGet f0 sIdx) = some av ∧
      readLimbMem64 m0 sB f0 (AVM.frameGet f0 sIdx) = some bv ∧
      AVM.memStore m0 8 (limbAddr (AVM.frameGet f0 sOut) (AVM.frameGet f0 sIdx))
        (stepCarry op av bv (AVM.frameGet f0 sC)).1 = some m1 ∧
      s.mem = m1
  arithLoadsOk : st.arithDone = true →
    ∃ sA sB av bv, st.srcA? = some sA ∧ st.srcB? = some sB ∧
      readLimbMem64 m0 sA f0 (AVM.frameGet f0 sIdx) = some av ∧
      readLimbMem64 m0 sB f0 (AVM.frameGet f0 sIdx) = some bv

/-- Condition expressing that a trap during body execution implies either one of `loads` failed
or the active `st8` failed on `(f0, m0)`. -/
@[expose] public def TrapExplained (loads : Array LimbSrc) (st : SymState) (sIdx : Slot)
    (f0 : List UInt64) (m0 : Mem 64) : Prop :=
  (∃ src, src ∈ loads.toList ∧ readLimbMem64 m0 src f0 (AVM.frameGet f0 sIdx) = none) ∨
  (∃ op sA sB sOut sC av bv,
    st.stored = true ∧ st.arithDone = true ∧ st.arithOp = some op ∧ st.srcA? = some sA ∧
    st.srcB? = some sB ∧ st.sOut? = some sOut ∧ st.sCarry? = some sC ∧
    readLimbMem64 m0 sA f0 (AVM.frameGet f0 sIdx) = some av ∧
    readLimbMem64 m0 sB f0 (AVM.frameGet f0 sIdx) = some bv ∧
    AVM.memStore m0 8 (limbAddr (AVM.frameGet f0 sOut) (AVM.frameGet f0 sIdx))
      (stepCarry op av bv (AVM.frameGet f0 sC)).1 = none)

private theorem arr_getD_eq_getElem? {α : Type _} (a : Array α) (i : Nat) (d : α) :
    a.getD i d = a[i]?.getD d := by
  simp only [Array.getD]
  split
  · rename_i h; rw [Array.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

public theorem arr_getD_ge {α : Type _} {a : Array α} {i : Nat} {d : α} (h : a.size ≤ i) :
    a.getD i d = d := by
  rw [arr_getD_eq_getElem?, Array.getElem?_eq_none h]; rfl

private theorem arr_getD_set! {α : Type _} (a : Array α) (j k : Nat) (v d : α)
    (hj : j < a.size) (_hk : k < a.size) :
    (a.set! j v).getD k d = if j = k then v else a.getD k d := by
  rw [arr_getD_eq_getElem?, arr_getD_eq_getElem?]
  show (a.setIfInBounds j v)[k]?.getD d = _
  rw [Array.getElem?_setIfInBounds]
  by_cases hjk : j = k
  · subst hjk; simp [hj]
  · simp [hjk]

public theorem arr_getD_ofFn {α : Type _} {n : Nat} (f : Fin n → α) (k : Nat) (d : α)
    (hk : k < n) :
    (Array.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [arr_getD_eq_getElem?, Array.getElem?_ofFn]
  simp [hk]

private theorem arr_getD_replicate {α : Type _} (n k : Nat) (v d : α) (hk : k < n) :
    (Array.replicate n v).getD k d = v := by
  rw [arr_getD_eq_getElem?, Array.getElem?_replicate]
  simp [hk]

private theorem getD_ne_unk_lt {arr : Array SymVal} {k : Nat}
    (h : arr.getD k .unk ≠ .unk) : k < arr.size :=
  Classical.byContradiction fun hk => h (arr_getD_ge (Nat.le_of_not_lt hk))

private theorem evalSymVal_ext_arith {st st' : SymState} {sIdx : Slot}
    {f0 : List UInt64} {m0 : Mem 64} {sv : SymVal}
    (h1 : sv ≠ .carryLo) (h2 : sv ≠ .carryHi) :
    evalSymVal st' sIdx f0 m0 sv = evalSymVal st sIdx f0 m0 sv := by
  cases sv <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

public theorem evalSymVal_setSlot_eq {st st' : SymState} {d : Slot} {sv : SymVal}
    (hs : st.setSlot d sv = some st') :
    st'.arithDone = st.arithDone ∧ st'.arithOp = st.arithOp ∧
      st'.srcA? = st.srcA? ∧ st'.srcB? = st.srcB? ∧
      st'.sOut? = st.sOut? ∧ st'.sCarry? = st.sCarry? ∧
      st'.stored = st.stored ∧ st'.loadsDone = st.loadsDone := by
  unfold SymState.setSlot at hs
  split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
  subst hs
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem staticInv_init {ns : Nat} (hCmp? : Option Slot) :
    StaticInv ns (initSymState ns hCmp?) := by
  have hbase : ∀ (sl : Array SymVal) (wr : Array Bool),
      sl.size = ns → wr.size = ns →
      (∀ k, k < ns → wr.getD k false = false → sl.getD k .unk = .init (UInt16.ofNat k)) →
      (∀ k, sl.getD k .unk ≠ .carryLo ∧ sl.getD k .unk ≠ .carryHi) →
      StaticInv ns
        { slots := sl, written := wr, arithDone := false, stored := false,
          arithOp := none, srcA? := none, srcB? := none, sOut? := none, sCarry? := none,
          loadsDone := #[] } := fun sl wr hs hw hu hnc =>
    ⟨hs, hw, hu, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnc⟩, fun h => by cases h⟩
  unfold initSymState
  have hbaseInit : StaticInv ns
      { slots := Array.ofFn (n := ns) fun s => .init (UInt16.ofNat s.val),
        written := Array.replicate ns false, arithDone := false, stored := false, arithOp := none,
        srcA? := none, srcB? := none, sOut? := none, sCarry? := none, loadsDone := #[] } := by
    refine hbase _ _ (by simp) (by simp)
      (fun k hk _ => arr_getD_ofFn _ k SymVal.unk hk) (fun k => ?_)
    by_cases hk : k < ns
    · rw [arr_getD_ofFn _ k SymVal.unk hk]; exact ⟨by simp, by simp⟩
    · rw [arr_getD_ge (by simp; omega)]; exact ⟨by simp, by simp⟩
  cases hCmp? with
  | none => exact hbaseInit
  | some hc =>
    dsimp only
    by_cases hlt : hc.toNat < ns
    · simp only [hlt, ↓reduceIte]
      refine hbase _ _ (by simp [Array.size_setIfInBounds])
        (by simp [Array.size_setIfInBounds]) ?_ ?_
      · intro k hk hwr
        by_cases heq : hc.toNat = k
        · subst heq
          rw [arr_getD_set! _ _ _ _ _ (by simp [hlt]) (by simp [hlt])] at hwr
          simp at hwr
        · rw [arr_getD_set! _ _ _ _ _ (by simp [hlt]) (by simp [hk])]
          simp only [heq, ↓reduceIte]
          exact arr_getD_ofFn _ k SymVal.unk hk
      · intro k
        by_cases hk : k < ns
        · rw [arr_getD_set! _ _ _ _ _ (by simp [hlt]) (by simp [hk])]
          split
          · exact ⟨by simp, by simp⟩
          · rw [arr_getD_ofFn _ k SymVal.unk hk]; exact ⟨by simp, by simp⟩
        · rw [arr_getD_ge (by simp [Array.size_setIfInBounds]; omega)]; exact ⟨by simp, by simp⟩
    · simp only [hlt, ↓reduceIte]; exact hbaseInit

public theorem symStateRel_init {ns : Nat} {sIdx : Slot} {f0 : List UInt64} {m0 : Mem 64}
    {s : AVM.State} (hCmp? : Option Slot) (hns : ns ≤ 65536) (hf0 : f0.length = ns)
    (hf : s.frame.length = ns) (hm : s.mem = m0)
    (hagree : ∀ k, k < ns → hCmp?.map (·.toNat) ≠ some k → s.frame.getD k 0 = f0.getD k 0) :
    SymStateRel ns sIdx f0 m0 (initSymState ns hCmp?) s := by
  have hst := staticInv_init (ns := ns) hCmp?
  refine ⟨hst, hf, hf0, ?_, fun _ => hm, fun h => by cases hCmp? <;> simp [initSymState] at h,
    fun h => by cases hCmp? <;> simp [initSymState] at h⟩
  intro k hk
  have hcast : (UInt16.ofNat k).toNat = k := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  cases hCmp? with
  | none =>
    unfold initSymState; dsimp only
    rw [arr_getD_ofFn _ k SymVal.unk hk]
    refine ⟨f0.getD k 0, ?_, hagree k hk (by simp)⟩
    show some (AVM.frameGet f0 (UInt16.ofNat k)) = some (f0.getD k 0)
    simp [AVM.frameGet, hcast]
  | some hc =>
    unfold initSymState; dsimp only
    by_cases hlt : hc.toNat < ns
    · simp only [hlt, ↓reduceIte]
      rw [arr_getD_set! _ _ _ _ _ (by simp [hlt]) (by simp [hk])]
      by_cases heq : hc.toNat = k
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        rw [arr_getD_ofFn _ k SymVal.unk hk]
        refine ⟨f0.getD k 0, ?_, hagree k hk (by simp [heq])⟩
        show some (AVM.frameGet f0 (UInt16.ofNat k)) = some (f0.getD k 0)
        simp [AVM.frameGet, hcast]
    · simp only [hlt, ↓reduceIte]
      rw [arr_getD_ofFn _ k SymVal.unk hk]
      refine ⟨f0.getD k 0, ?_, hagree k hk (by intro h; simp at h; omega)⟩
      show some (AVM.frameGet f0 (UInt16.ofNat k)) = some (f0.getD k 0)
      simp [AVM.frameGet, hcast]

public theorem staticInv_setSlot {ns : Nat} {st st' : SymState} {d : Slot} {sv : SymVal}
    (hinv : StaticInv ns st) (hset : st.setSlot d sv = some st')
    (hnotCarry : st.arithDone = true ∨ (sv ≠ .carryLo ∧ sv ≠ .carryHi)) :
    StaticInv ns st' := by
  unfold SymState.setSlot at hset
  split at hset <;> simp only [Option.some.injEq, reduceCtorEq] at hset
  rename_i hcond
  subst hset
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  obtain ⟨hd, _⟩ := hcond
  have hdS : d.toNat < st.slots.size := hd
  have hdW : d.toNat < st.written.size := hinv.writtenSz ▸ hinv.slotsSz ▸ hd
  refine ⟨?_, ?_, ?_, ?_, hinv.storedFields⟩
  · simpa [Array.size_setIfInBounds] using hinv.slotsSz
  · simpa [Array.size_setIfInBounds] using hinv.writtenSz
  · intro k hk hwr
    have hkS : k < st.slots.size := hinv.slotsSz.symm ▸ hk
    have hkW : k < st.written.size := hinv.writtenSz.symm ▸ hk
    by_cases hkd : d.toNat = k
    · subst hkd; rw [arr_getD_set! _ _ _ _ _ hdW hkW] at hwr; simp at hwr
    · rw [arr_getD_set! _ _ _ _ _ hdW hkW] at hwr; simp only [hkd, ↓reduceIte] at hwr
      rw [arr_getD_set! _ _ _ _ _ hdS hkS]; simp only [hkd, ↓reduceIte]
      exact hinv.unwrittenInit k hk hwr
  · rcases hinv.arithFields with ⟨ha0, hop, ha, hb, hc, ho, hs, hnc⟩ | h1
    · left
      refine ⟨ha0, hop, ha, hb, hc, ho, hs, fun k => ?_⟩
      rcases hnotCarry with h | ⟨hc1, hc2⟩
      · simp [ha0] at h
      · by_cases hk : k < st.slots.size
        · rw [arr_getD_set! _ _ _ _ _ hdS hk]
          by_cases hdk : d.toNat = k
          · simp only [hdk, ↓reduceIte]; exact ⟨hc1, hc2⟩
          · simp only [hdk, ↓reduceIte]; exact hnc k
        · rw [arr_getD_ge (by simp [Array.size_setIfInBounds]; omega)]; exact ⟨by simp, by simp⟩
    · right; exact h1

private theorem evalSymVal_withSlots (st : SymState) (sl : Array SymVal) (wr : Array Bool)
    (sIdx : Slot) (f0 : List UInt64) (m0 : Mem 64) (sv : SymVal) :
    evalSymVal { st with slots := sl, written := wr } sIdx f0 m0 sv =
      evalSymVal st sIdx f0 m0 sv := by
  cases sv <;> rfl

public theorem symStateRel_setSlot {ns : Nat} {sIdx d : Slot} {f0 : List UInt64} {m0 : Mem 64}
    {st st' : SymState} {s : AVM.State} {sv : SymVal} {val : UInt64}
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hset : st.setSlot d sv = some st')
    (hstatic' : StaticInv ns st')
    (heval : sv ≠ .unk → evalSymVal st' sIdx f0 m0 sv = some val) :
    SymStateRel ns sIdx f0 m0 st' { s with frame := AVM.frameSet s.frame d val } := by
  let sl := st.slots.set! d.toNat sv
  let wr := st.written.set! d.toNat true
  let stExp : SymState := { st with slots := sl, written := wr }
  have hunpack : d.toNat < st.slots.size ∧ st' = stExp := by
    unfold SymState.setSlot at hset
    by_cases hc : (d.toNat < st.slots.size && st.slots.size == st.written.size) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hset
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1, hset.symm⟩
    · simp [hc] at hset
  obtain ⟨hdS, hst'⟩ := hunpack
  refine ⟨hstatic', by simp [AVM.frameSet, hrel.fLen], hrel.f0Len, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hkS : k < st.slots.size := hrel.static.slotsSz.symm ▸ hk
    by_cases hkd : d.toNat = k
    · subst hkd
      have hslot : st'.slots.getD d.toNat SymVal.unk = sv := by
        rw [hst']; dsimp only [stExp, sl]
        rw [arr_getD_set! _ _ _ _ _ hdS hkS]
        simp only [↓reduceIte]
      have hf_eq : (AVM.frameSet s.frame d val).getD d.toNat 0 = val := by
        simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set,
          hrel.fLen ▸ hk, ↓reduceIte, Option.getD_some]
      rw [hslot]
      cases hsv : sv
      · trivial
      all_goals
        refine ⟨val, ?_, hf_eq⟩
        have h' := heval (by intro h; simp [hsv] at h)
        simpa [hsv] using h'
    · have hslot : st'.slots.getD k SymVal.unk = st.slots.getD k SymVal.unk := by
        rw [hst']; dsimp only [stExp, sl]
        rw [arr_getD_set! _ _ _ _ _ hdS hkS]
        simp only [hkd, ↓reduceIte]
      have hf_eq : (AVM.frameSet s.frame d val).getD k 0 = s.frame.getD k 0 := by
        simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set,
          hkd, ↓reduceIte]
      rw [hslot, hf_eq]
      have hk0 := hrel.slotMatch k hk
      cases hsk : st.slots.getD k SymVal.unk <;> simp only [hsk] at hk0 ⊢
      · trivial
      all_goals
        rw [hst', evalSymVal_withSlots]; exact hk0
  · intro hs0; rw [hst'] at hs0; dsimp only [stExp] at hs0; exact hrel.memBeforeStore hs0
  · intro hs1; rw [hst'] at hs1 ⊢; dsimp only [stExp] at hs1 ⊢; exact hrel.memAfterStore hs1
  · intro ha1; rw [hst'] at ha1 ⊢; dsimp only [stExp] at ha1 ⊢; exact hrel.arithLoadsOk ha1

public theorem symStateRel_withPc {ns : Nat} {sIdx : Slot} {f0 : List UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} (pc' : Nat) (hrel : SymStateRel ns sIdx f0 m0 st s) :
    SymStateRel ns sIdx f0 m0 st { s with pc := pc' } :=
  ⟨hrel.static, hrel.fLen, hrel.f0Len, hrel.slotMatch, hrel.memBeforeStore,
    hrel.memAfterStore, hrel.arithLoadsOk⟩

public theorem symVal_get_eq {ns : Nat} {sIdx : Slot} {f0 : List UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {a : Slot} {sv : SymVal}
    (hrel : SymStateRel ns sIdx f0 m0 st s)
    (hget : st.slots.getD a.toNat .unk = sv) (hne : sv ≠ .unk) :
    a.toNat < ns ∧ ∃ v, evalSymVal st sIdx f0 m0 sv = some v ∧ AVM.frameGet s.frame a = v := by
  have haS : a.toNat < st.slots.size := getD_ne_unk_lt (by simpa [hget] using hne)
  have ha : a.toNat < ns := hrel.static.slotsSz ▸ haS
  have hm := hrel.slotMatch a.toNat ha
  rw [hget] at hm
  cases sv
  · exact absurd rfl hne
  all_goals exact ⟨ha, hm⟩

private theorem mem_toList_push {α : Type _} (xs : Array α) (a x : α) :
    a ∈ (xs.push x).toList ↔ a ∈ xs.toList ∨ a = x := by
  simp [Array.toList_push]

@[expose] public def mkArithSymState (st : SymState) (op : CarryOp) (sA sB : LimbSrc)
    (cSlot : Slot) : SymState :=
  { st with
    arithDone := true
    arithOp := some op
    srcA? := some sA
    srcB? := some sB
    sCarry? := some cSlot }

private theorem preserves_of_setSlot {st st' : SymState} {d : Slot} {sv : SymVal}
    (hs : st.setSlot d sv = some st') :
    (∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList) ∧
      (st.arithDone = true → st'.arithDone = true ∧ st'.arithOp = st.arithOp ∧
        st'.srcA? = st.srcA? ∧ st'.srcB? = st.srcB? ∧ st'.sCarry? = st.sCarry?) ∧
      (st.stored = true → st'.stored = true ∧ st'.sOut? = st.sOut?) ∧
      (∀ k, st.written.getD k false = true → st'.written.getD k false = true) := by
  have he := evalSymVal_setSlot_eq hs
  refine ⟨fun _ h => he.2.2.2.2.2.2.2 ▸ h,
    fun ha => ⟨he.1 ▸ ha, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.2.1⟩,
    fun hst => ⟨he.2.2.2.2.2.2.1 ▸ hst, he.2.2.2.2.1⟩, fun k hk => ?_⟩
  unfold SymState.setSlot at hs
  split at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
  rename_i hcond; subst hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  by_cases hlt : k < st.written.size
  · rw [arr_getD_set! _ _ _ _ _ (hcond.2 ▸ hcond.1) hlt]
    split
    · rfl
    · simp [Array.getD, hlt] at hk; exact hk
  · rw [arr_getD_ge (Nat.le_of_not_lt hlt)] at hk; cases hk

public theorem stepSymSimple_preserves {sIdx : Slot} {condLen? : Option Slot}
    {st st' : SymState} {ins : Instr}
    (hsym : stepSymSimple sIdx condLen? st ins = some st') :
    (∀ src, src ∈ st.loadsDone.toList → src ∈ st'.loadsDone.toList) ∧
      (st.arithDone = true → st'.arithDone = true ∧ st'.arithOp = st.arithOp ∧
        st'.srcA? = st.srcA? ∧ st'.srcB? = st.srcB? ∧ st'.sCarry? = st.sCarry?) ∧
      (st.stored = true → st'.stored = true ∧ st'.sOut? = st.sOut?) ∧
      (∀ k, st.written.getD k false = true → st'.written.getD k false = true) := by
  unfold stepSymSimple at hsym
  split at hsym
  · split at hsym <;> first | exact preserves_of_setSlot hsym | cases hsym
  · split at hsym <;> first | exact preserves_of_setSlot hsym | cases hsym
  · split at hsym <;> try cases hsym
    split at hsym <;> first | exact preserves_of_setSlot hsym | cases hsym
  · split at hsym <;> try cases hsym
    split at hsym <;> first | exact preserves_of_setSlot hsym | cases hsym
  · split at hsym <;> try cases hsym
    dsimp only at hsym
    split at hsym <;> try cases hsym
    all_goals split at hsym <;> first | exact preserves_of_setSlot hsym | cases hsym
  · split at hsym <;> try cases hsym
    rename_i hpre
    split at hsym <;> try cases hsym
    split at hsym <;> try cases hsym
    dsimp only at hsym
    have hp := preserves_of_setSlot hsym
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    refine ⟨fun x hx => hp.1 x (by simp [hx]),
      hp.2.1, fun hs => by simp [hpre.1] at hs, hp.2.2.2⟩
  · split at hsym <;> try cases hsym
    split at hsym <;> try cases hsym
    split at hsym <;> first | exact preserves_of_setSlot hsym | cases hsym
  · split at hsym <;> try cases hsym
    rename_i hpre
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    split at hsym <;> try cases hsym
    dsimp only at hsym
    split at hsym <;> try cases hsym
    rename_i st2 hset2
    have hp2 := preserves_of_setSlot hset2
    have hp3 := preserves_of_setSlot hsym
    exact ⟨fun x hx => hp3.1 x (hp2.1 x hx), fun ha => by simp [hpre.1.1.1.2] at ha,
      fun hs => by simp [hpre.1.1.1.1] at hs, fun k hk => hp3.2.2.2 k (hp2.2.2.2 k hk)⟩
  · split at hsym <;> try cases hsym
    rename_i hpre
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    split at hsym <;> try cases hsym
    dsimp only at hsym
    split at hsym <;> try cases hsym
    rename_i st2 hset2
    have hp2 := preserves_of_setSlot hset2
    have hp3 := preserves_of_setSlot hsym
    exact ⟨fun x hx => hp3.1 x (hp2.1 x hx), fun ha => by simp [hpre.1.1.2] at ha,
      fun hs => by simp [hpre.1.1.1] at hs, fun k hk => hp3.2.2.2 k (hp2.2.2.2 k hk)⟩
  · split at hsym <;> try cases hsym
    rename_i hpre
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    split at hsym <;> try cases hsym
    split at hsym
    · simp only [Option.some.injEq] at hsym; subst hsym
      exact ⟨fun _ h => h, fun _ => ⟨hpre.2, rfl, rfl, rfl, rfl⟩,
        fun hs => by simp [hpre.1] at hs, fun _ h => h⟩
    · cases hsym
  · split at hsym <;> try cases hsym
    split at hsym <;> first | exact preserves_of_setSlot hsym | cases hsym
  · cases hsym

private theorem stepSymSimple_loads_mono {sIdx : Slot} {condLen? : Option Slot}
    {st st' : SymState} {ins : Instr}
    (hsym : stepSymSimple sIdx condLen? st ins = some st') :
    ∀ src, src ∈ st.loadsDone.toList → src ∈ st'.loadsDone.toList :=
  (stepSymSimple_preserves hsym).1

private theorem stepArith2_rel {ns : Nat} {sIdx dLo dHi a b cin : Slot}
    {op : CarryOp} {sA sB : LimbSrc} {cSlot : Slot}
    {f0 : List UInt64} {m0 : Mem 64} {st st' : SymState} {s : AVM.State}
    {av bv : UInt64}
    (hrel : SymStateRel ns sIdx f0 m0 st s)
    (hnotSt : st.stored = false) (hnotAr : st.arithDone = false)
    (_hA : symLimbArg? st a = some sA) (_hB : symLimbArg? st b = some sB)
    (hC : st.slots.getD cin.toNat .unk = .init cSlot)
    (hrA : readLimbMem64 m0 sA f0 (AVM.frameGet f0 sIdx) = some av)
    (hrB : readLimbMem64 m0 sB f0 (AVM.frameGet f0 sIdx) = some bv)
    (hset : (match (mkArithSymState st op sA sB cSlot).setSlot dLo .carryLo with
      | none => none
      | some st2 => st2.setSlot dHi .carryHi) = some st') :
    StaticInv ns st' ∧
      SymStateRel ns sIdx f0 m0 st'
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet (AVM.frameSet s.frame dLo
            (stepCarry op av bv (AVM.frameGet s.frame cin)).1)
            dHi (stepCarry op av bv (AVM.frameGet s.frame cin)).2 } := by
  obtain ⟨_, hvC, hevC, hfC⟩ := symVal_get_eq hrel hC (by simp)
  have hvC_eq : hvC = AVM.frameGet f0 cSlot := by
    simp only [evalSymVal, Option.some.injEq] at hevC; exact hevC.symm
  rw [hvC_eq] at hfC
  let st1 := mkArithSymState st op sA sB cSlot
  have hnc : ∀ k, st.slots.getD k .unk ≠ .carryLo ∧ st.slots.getD k .unk ≠ .carryHi := by
    rcases hrel.static.arithFields with h0 | h1
    · exact h0.2.2.2.2.2.2.2
    · simp [hnotAr] at h1
  have hst1Stored : st1.stored = false := hnotSt
  have hinv1 : StaticInv ns st1 :=
    ⟨hrel.static.slotsSz, hrel.static.writtenSz, hrel.static.unwrittenInit,
      Or.inr ⟨rfl, op, sA, sB, cSlot, rfl, rfl, rfl, rfl⟩,
      fun hs => by rw [hst1Stored] at hs; simp at hs⟩
  have hrel1 : SymStateRel ns sIdx f0 m0 st1 s := by
    refine ⟨hinv1, hrel.fLen, hrel.f0Len, ?_, fun _ => hrel.memBeforeStore hnotSt,
      fun hs => by rw [hst1Stored] at hs; simp at hs, fun _ => ⟨sA, sB, av, bv, rfl, rfl, hrA, hrB⟩⟩
    intro k hk
    have hk0 := hrel.slotMatch k hk
    have hncK := hnc k
    have hst1Slots : st1.slots = st.slots := rfl
    rw [hst1Slots]
    cases hsk : st.slots.getD k .unk
    · dsimp only
    all_goals
      simp only [hsk] at hk0
      first
      | exact absurd hsk hncK.1
      | exact absurd hsk hncK.2
      | exact hk0
  cases hset1 : (mkArithSymState st op sA sB cSlot).setSlot dLo .carryLo with
  | none => simp [hset1] at hset
  | some st2 =>
    simp only [hset1] at hset
    have hinv2 : StaticInv ns st2 := staticInv_setSlot hinv1 hset1 (Or.inl rfl)
    have hinv3 : StaticInv ns st' :=
      staticInv_setSlot hinv2 hset (Or.inl (evalSymVal_setSlot_eq hset1).1)
    have hrel2 := symStateRel_setSlot hrel1 hset1 hinv2 (fun _ => by
      obtain ⟨_, hop, hA', hB', _, hC', _, _⟩ := evalSymVal_setSlot_eq hset1
      simp only [evalSymVal, mkArithSymState, hop, hA', hB', hC', hrA, hrB]; rfl)
    have hrel3 := symStateRel_setSlot hrel2 hset hinv3 (fun _ => by
      obtain ⟨_, hop, hA', hB', _, hC', _, _⟩ := evalSymVal_setSlot_eq hset
      obtain ⟨_, hop1, hA1, hB1, _, hC1, _, _⟩ := evalSymVal_setSlot_eq hset1
      simp only [evalSymVal, mkArithSymState, hop, hop1, hA', hA1, hB', hB1, hC', hC1,
        hrA, hrB]; rfl)
    exact ⟨hinv3, by rw [hfC]; exact symStateRel_withPc (s.pc + 1) hrel3⟩

private theorem stepArithSym_unpack {ns : Nat} {sIdx dLo dHi a b cin : Slot}
    {op : CarryOp} {f0 : List UInt64} {m0 : Mem 64} {st st' : SymState} {s : AVM.State}
    (hrel : SymStateRel ns sIdx f0 m0 st s)
    (hnotSt : st.stored = false) (hnotAr : st.arithDone = false)
    (hsym : (match symLimbArg? st a, symLimbArg? st b, st.slots.getD cin.toNat .unk with
      | some sA, some sB, .init cSlot =>
        let st1 := mkArithSymState st op sA sB cSlot
        match st1.setSlot dLo .carryLo with | none => none | some st2 => st2.setSlot dHi .carryHi
      | _, _, _ => none) = some st') :
    StaticInv ns st' ∧
      SymStateRel ns sIdx f0 m0 st'
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet (AVM.frameSet s.frame dLo
            (stepCarry op (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
              (AVM.frameGet s.frame cin)).1)
            dHi (stepCarry op (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
              (AVM.frameGet s.frame cin)).2 } := by
  cases hA : symLimbArg? st a with
  | none => simp [hA] at hsym
  | some sA =>
    cases hB : symLimbArg? st b with
    | none => simp [hA, hB] at hsym
    | some sB =>
      cases hC : st.slots.getD cin.toNat .unk <;> simp [hA, hB, hC] at hsym
      rename_i cSlot
      have haNe : st.slots.getD a.toNat .unk ≠ .unk := by
        intro h; unfold symLimbArg? at hA; simp [h] at hA
      have hbNe : st.slots.getD b.toNat .unk ≠ .unk := by
        intro h; unfold symLimbArg? at hB; simp [h] at hB
      obtain ⟨_, av, hevA, hfgA⟩ := symVal_get_eq hrel rfl haNe
      obtain ⟨_, bv, hevB, hfgB⟩ := symVal_get_eq hrel rfl hbNe
      have hrA : readLimbMem64 m0 sA f0 (AVM.frameGet f0 sIdx) = some av := by
        unfold symLimbArg? at hA
        cases hsk : st.slots.getD a.toNat .unk <;> simp [hsk] at hA hevA <;> subst hA <;> exact hevA
      have hrB : readLimbMem64 m0 sB f0 (AVM.frameGet f0 sIdx) = some bv := by
        unfold symLimbArg? at hB
        cases hsk : st.slots.getD b.toNat .unk <;> simp [hsk] at hB hevB <;> subst hB <;> exact hevB
      obtain ⟨hinv', hrel'⟩ := stepArith2_rel hrel hnotSt hnotAr hA hB hC hrA hrB hsym
      rw [← hfgA, ← hfgB] at hrel'
      exact ⟨hinv', hrel'⟩

private theorem symVal_beq_init_iff (v : SymVal) (sIdx : Slot) :
    (v == .init sIdx) = true ↔ v = .init sIdx := by
  cases v
  case init si =>
    exact ⟨fun h => congrArg SymVal.init (beq_iff_eq.mp h),
      fun h => by cases h; exact beq_self_eq_true sIdx⟩
  all_goals exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => by cases h⟩

private theorem stepLd8_rel {P : Prog} {fn : FnInfo} {ns : Nat} {sIdx d addr base : Slot}
    {f0 : List UInt64} {m0 : Mem 64} {cur : Nat} {st st' : SymState} {s : AVM.State}
    (src : LimbSrc)
    (hrel : SymStateRel ns sIdx f0 m0 st s)
    (hnotSt : st.stored = false)
    (hmono : ∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList)
    (hstep : AVM.step P s = AVM.dstep P (Instr.ld8 d addr 0xffffffffffffffff).sem s)
    (hfgAdr : AVM.frameGet s.frame addr = limbAddr (AVM.frameGet f0 base) (AVM.frameGet f0 sIdx))
    (hreadEq : readLimbMem64 m0 src f0 (AVM.frameGet f0 sIdx) =
      AVM.memLoad m0 8 false (limbAddr (AVM.frameGet f0 base) (AVM.frameGet f0 sIdx))
        0xffffffffffffffff)
    (hsym : ({ st with loadsDone := st.loadsDone.push src }.setSlot d (.limbOf src)) = some st')
    (hpc : s.pc = fn.entry.toNat + cur) :
    StaticInv ns st' ∧ (∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList) ∧
      ((AVM.step P s = .trap ∧ TrapExplained st'.loadsDone st' sIdx f0 m0) ∨
        ∃ s', AVM.step P s = .next s' ∧ s'.pc = fn.entry.toNat + (cur + 1) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ SymStateRel ns sIdx f0 m0 st' s') := by
  let st1 : SymState := { st with loadsDone := st.loadsDone.push src }
  have hinv1 : StaticInv ns st1 :=
    ⟨hrel.static.slotsSz, hrel.static.writtenSz, hrel.static.unwrittenInit,
      hrel.static.arithFields, hrel.static.storedFields⟩
  have hrel1 : SymStateRel ns sIdx f0 m0 st1 s :=
    ⟨hinv1, hrel.fLen, hrel.f0Len, hrel.slotMatch, hrel.memBeforeStore,
      hrel.memAfterStore, hrel.arithLoadsOk⟩
  have hmem0 : s.mem = m0 := hrel.memBeforeStore hnotSt
  have hinv' := staticInv_setSlot hinv1 hsym (Or.inr ⟨by simp, by simp⟩)
  cases hld : AVM.memLoad m0 8 false (limbAddr (AVM.frameGet f0 base) (AVM.frameGet f0 sIdx))
      0xffffffffffffffff with
  | none =>
    refine ⟨hinv', hmono, Or.inl ⟨?_, Or.inl ⟨src, ?_, ?_⟩⟩⟩
    · rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; simp only [hfgAdr, hmem0, hld]
    · rw [(evalSymVal_setSlot_eq hsym).2.2.2.2.2.2.2, mem_toList_push]; exact Or.inr rfl
    · rw [hreadEq, hld]
  | some val =>
    refine ⟨hinv', hmono, Or.inr ⟨{ s with pc := s.pc + 1, frame := AVM.frameSet s.frame d val },
      ?_, by dsimp only; omega, rfl, rfl, ?_⟩⟩
    · rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; simp only [hfgAdr, hmem0, hld]
    · exact symStateRel_withPc (s.pc + 1)
        (symStateRel_setSlot hrel1 hsym hinv' (fun _ => by
          simp only [evalSymVal]; rw [hreadEq, hld]))

private theorem finishSetSlot_exec {P : Prog} {fn : FnInfo} {ns : Nat} {sIdx d : Slot}
    {f0 : List UInt64} {m0 : Mem 64} {cur : Nat} {st st' : SymState} {s : AVM.State}
    {sv : SymVal} {val : UInt64}
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hpc : s.pc = fn.entry.toNat + cur)
    (hmono : ∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList)
    (hset : st.setSlot d sv = some st')
    (hnc : st.arithDone = true ∨ (sv ≠ .carryLo ∧ sv ≠ .carryHi))
    (hstepEq : AVM.step P s =
      .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d val })
    (heval : sv ≠ .unk → evalSymVal st' sIdx f0 m0 sv = some val) :
    StaticInv ns st' ∧ (∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList) ∧
      ((AVM.step P s = .trap ∧ TrapExplained st'.loadsDone st' sIdx f0 m0) ∨
        ∃ s', AVM.step P s = .next s' ∧ s'.pc = fn.entry.toNat + (cur + 1) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ SymStateRel ns sIdx f0 m0 st' s') := by
  have hinv' := staticInv_setSlot hrel.static hset hnc
  exact ⟨hinv', hmono, Or.inr ⟨_, hstepEq, by dsimp only; omega, rfl, rfl,
    symStateRel_withPc (s.pc + 1) (symStateRel_setSlot hrel hset hinv' heval)⟩⟩

private theorem stepIdxUnOp_exec {P : Prog} {fn : FnInfo} {ns : Nat} {sIdx d a : Slot}
    {f0 : List UInt64} {m0 : Mem 64} {cur : Nat} {st st' : SymState} {s : AVM.State}
    {sv : SymVal} {val : UInt64}
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hpc : s.pc = fn.entry.toNat + cur)
    (hmono : ∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList)
    (hsym : (if st.slots.getD a.toNat .unk == .init sIdx then st.setSlot d sv else none) =
      some st')
    (hnc : sv ≠ .carryLo ∧ sv ≠ .carryHi)
    (hsem : ∀ v, AVM.frameGet s.frame a = v → AVM.frameGet f0 sIdx = v →
      AVM.step P s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d val })
    (heval : sv ≠ .unk → evalSymVal st' sIdx f0 m0 sv = some val) :
    StaticInv ns st' ∧ (∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList) ∧
      ((AVM.step P s = .trap ∧ TrapExplained st'.loadsDone st' sIdx f0 m0) ∨
        ∃ s', AVM.step P s = .next s' ∧ s'.pc = fn.entry.toNat + (cur + 1) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ SymStateRel ns sIdx f0 m0 st' s') := by
  by_cases hsa : st.slots.getD a.toNat .unk = .init sIdx
  · have hbeq : (st.slots.getD a.toNat .unk == .init sIdx) = true :=
      (symVal_beq_init_iff _ _).mpr hsa
    simp only [hbeq, ↓reduceIte] at hsym
    obtain ⟨_, v, hev, hfg⟩ := symVal_get_eq hrel hsa (by simp)
    have hv : AVM.frameGet f0 sIdx = v := by simpa [evalSymVal] using hev
    exact finishSetSlot_exec hrel hpc hmono hsym (Or.inr hnc) (hsem v hfg hv) heval
  · have hbeq : (st.slots.getD a.toNat .unk == .init sIdx) = false :=
      Bool.eq_false_iff.mpr (mt (symVal_beq_init_iff _ _).mp hsa)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsym; cases hsym

private theorem stepAddM_exec {P : Prog} {fn : FnInfo} {ns : Nat} {sIdx d a b base si : Slot}
    {f0 : List UInt64} {m0 : Mem 64} {cur : Nat} {st st' : SymState} {s : AVM.State}
    {svA svB : SymVal}
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hpc : s.pc = fn.entry.toNat + cur)
    (hmono : ∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList)
    (hva : st.slots.getD a.toNat .unk = svA) (hvb : st.slots.getD b.toNat .unk = svB)
    (hstep : AVM.step P s = AVM.dstep P (Instr.addM d a b 0xffffffffffffffff).sem s)
    (hsym : (if si == sIdx then st.setSlot d (.ptrOff base sIdx) else none) = some st')
    (hpair : (svA = .init base ∧ svB = .byteOff si) ∨
      (svA = .byteOff si ∧ svB = .init base)) :
    StaticInv ns st' ∧ (∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList) ∧
      ((AVM.step P s = .trap ∧ TrapExplained st'.loadsDone st' sIdx f0 m0) ∨
        ∃ s', AVM.step P s = .next s' ∧ s'.pc = fn.entry.toNat + (cur + 1) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ SymStateRel ns sIdx f0 m0 st' s') := by
  by_cases hsi : si = sIdx
  · subst si; simp only [beq_self_eq_true, ↓reduceIte] at hsym
    have hstepEq : AVM.step P s = .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d
          (limbAddr (AVM.frameGet f0 base) (AVM.frameGet f0 sIdx)) } := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨_, vA, hevA, hfgA⟩ := symVal_get_eq hrel hva (by simp)
        obtain ⟨_, vB, hevB, hfgB⟩ := symVal_get_eq hrel hvb (by simp)
        have hvA : AVM.frameGet f0 base = vA := by simpa [evalSymVal] using hevA
        have hvB : AVM.frameGet f0 sIdx <<< 3 = vB := by simpa [evalSymVal] using hevB
        rw [hstep]; dsimp only [Instr.sem, AVM.dstep]
        rw [u64_and_allOnes, hfgA, hfgB, ← hvA, ← hvB]
        rfl
      · obtain ⟨_, vA, hevA, hfgA⟩ := symVal_get_eq hrel hva (by simp)
        obtain ⟨_, vB, hevB, hfgB⟩ := symVal_get_eq hrel hvb (by simp)
        have hvA : AVM.frameGet f0 sIdx <<< 3 = vA := by simpa [evalSymVal] using hevA
        have hvB : AVM.frameGet f0 base = vB := by simpa [evalSymVal] using hevB
        rw [hstep]; dsimp only [Instr.sem, AVM.dstep]
        rw [u64_and_allOnes, hfgA, hfgB, ← hvA, ← hvB, UInt64.add_comm]; rfl
    exact finishSetSlot_exec hrel hpc hmono hsym (Or.inr ⟨by simp, by simp⟩)
      hstepEq (fun _ => by simp [evalSymVal])
  · have hbeq : (si == sIdx) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsi)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsym; cases hsym

public theorem stepSymSimple_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {condLen? : Option Slot}
    {f0 : List UInt64} {m0 : Mem 64} {cur : Nat} {ins : Instr} {st st' : SymState}
    {s : AVM.State}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hcur : cur < slice.size) (hins : slice[cur]? = some ins)
    (hsym : stepSymSimple sIdx condLen? st ins = some st')
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hpc : s.pc = fn.entry.toNat + cur)
    (hcond : ∀ len, condLen? = some len → AVM.frameGet f0 sIdx < AVM.frameGet f0 len) :
    StaticInv ns st' ∧ (∀ x, x ∈ st.loadsDone.toList → x ∈ st'.loadsDone.toList) ∧
      ((AVM.step P s = .trap ∧ TrapExplained st'.loadsDone st' sIdx f0 m0) ∨
        ∃ s', AVM.step P s = .next s' ∧ s'.pc = fn.entry.toNat + (cur + 1) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ SymStateRel ns sIdx f0 m0 st' s') := by
  have hmono := stepSymSimple_loads_mono hsym
  have hstep : AVM.step P s = AVM.dstep P ins.sem s := by
    unfold AVM.step; rw [hpc, hcode cur hcur, hins]
  have hnc : st.arithDone = true ∨
      ∀ k, st.slots.getD k .unk ≠ .carryLo ∧ st.slots.getD k .unk ≠ .carryHi := by
    rcases hrel.static.arithFields with h0 | h1
    · exact Or.inr h0.2.2.2.2.2.2.2
    · exact Or.inl h1.1
  have mkNc : ∀ sv, (∃ a, st.slots.getD a .unk = sv) →
      st.arithDone = true ∨ (sv ≠ .carryLo ∧ sv ≠ .carryHi) := by
    intro sv ⟨a, ha⟩; rcases hnc with h | h; exact Or.inl h; exact Or.inr (ha ▸ h a)
  unfold stepSymSimple at hsym
  split at hsym
  · rename_i d a
    by_cases ha : a.toNat < st.slots.size
    · simp only [ha, ↓reduceIte] at hsym
      exact finishSetSlot_exec hrel hpc hmono hsym (mkNc _ ⟨a.toNat, rfl⟩)
        (by rw [hstep]; dsimp only [Instr.sem, AVM.dstep, id])
        (fun hne => by
          obtain ⟨_, v, hev, hfg⟩ := symVal_get_eq hrel rfl hne
          obtain ⟨_, hop, hA, hB, _, hC, _, _⟩ := evalSymVal_setSlot_eq hsym
          have heq : evalSymVal st' sIdx f0 m0 (st.slots.getD a.toNat .unk) =
              evalSymVal st sIdx f0 m0 (st.slots.getD a.toNat .unk) := by
            cases hsk : st.slots.getD a.toNat .unk <;> simp [evalSymVal, hop, hA, hB, hC]
          rw [heq, hev, hfg])
    · simp [ha] at hsym
  · rename_i d imm
    by_cases hi : imm = 0
    · subst hi; simp only [beq_self_eq_true, ↓reduceIte] at hsym
      exact finishSetSlot_exec hrel hpc hmono hsym (Or.inr ⟨by simp, by simp⟩)
        (by rw [hstep]; rfl) (fun _ => rfl)
    · simp [hi] at hsym
  · rename_i d a amt m
    by_cases hcondB : (amt == 3 && m == 0xffffffffffffffff) = true
    · simp only [hcondB, ↓reduceIte] at hsym
      simp only [Bool.and_eq_true, beq_iff_eq] at hcondB; rcases hcondB with ⟨rfl, rfl⟩
      exact stepIdxUnOp_exec hrel hpc hmono hsym ⟨by simp, by simp⟩
        (val := AVM.frameGet f0 sIdx <<< 3)
        (fun v hfg hv => by
          rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; rw [u64_and_allOnes, hfg, ← hv]; rfl)
        (fun _ => by simp [evalSymVal])
    · simp [hcondB] at hsym
  · rename_i d a imm m
    by_cases hcondB : (imm == 8 && m == 0xffffffffffffffff) = true
    · simp only [hcondB, ↓reduceIte] at hsym
      simp only [Bool.and_eq_true, beq_iff_eq] at hcondB; rcases hcondB with ⟨rfl, rfl⟩
      exact stepIdxUnOp_exec hrel hpc hmono hsym ⟨by simp, by simp⟩
        (val := AVM.frameGet f0 sIdx <<< 3)
        (fun v hfg hv => by
          rw [hstep]; dsimp only [Instr.sem, AVM.dstep]
          rw [u64_and_allOnes, hfg, ← hv, ← u64_shl3_eq_mul8])
        (fun _ => by simp [evalSymVal])
    · simp [hcondB] at hsym
  · rename_i d a b m
    by_cases hm : m = 0xffffffffffffffff
    · subst hm; simp only [beq_self_eq_true, ↓reduceIte] at hsym
      cases hva : st.slots.getD a.toNat .unk <;> cases hvb : st.slots.getD b.toNat .unk <;>
        simp only [hva, hvb] at hsym <;> try cases hsym
      · rename_i base si
        exact stepAddM_exec hrel hpc hmono hva hvb hstep hsym (Or.inl ⟨rfl, rfl⟩)
      · rename_i si base
        exact stepAddM_exec hrel hpc hmono hva hvb hstep hsym (Or.inr ⟨rfl, rfl⟩)
    · simp [hm] at hsym
  · rename_i d addr m
    by_cases hpre : (!st.stored && m == 0xffffffffffffffff) = true
    · simp only [hpre, ↓reduceIte] at hsym
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpre
      rcases hpre with ⟨hnotSt, rfl⟩
      cases had : st.slots.getD addr.toNat .unk <;> simp only [had] at hsym <;> try cases hsym
      rename_i base si
      by_cases hsi : si = sIdx
      · subst si; simp only [beq_self_eq_true, ↓reduceIte] at hsym
        obtain ⟨_, vAdr, hevAdr, hfgAdr⟩ := symVal_get_eq hrel had (by simp)
        have hvAdr : limbAddr (AVM.frameGet f0 base) (AVM.frameGet f0 sIdx) = vAdr := by
          simpa [evalSymVal] using hevAdr
        rw [← hvAdr] at hfgAdr
        cases hcLen : condLen? with
        | none =>
          simp only [hcLen] at hsym
          exact stepLd8_rel (.uncond base) hrel hnotSt hmono hstep hfgAdr
            (by simp [readLimbMem64]) hsym hpc
        | some len =>
          simp only [hcLen] at hsym
          exact stepLd8_rel (.cond base len) hrel hnotSt hmono hstep hfgAdr
            (by simp [readLimbMem64, hcond len hcLen]) hsym hpc
      · have hbeq : (si == sIdx) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsi)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsym; cases hsym
    · simp [hpre] at hsym
  · rename_i op d a b m
    by_cases hpre : (condLen?.isNone && op == 2 && m == 0) = true
    · simp only [hpre, ↓reduceIte] at hsym
      cases hva : st.slots.getD a.toNat .unk <;> cases hvb : st.slots.getD b.toNat .unk <;>
        simp only [hva, hvb] at hsym <;> try cases hsym
      rename_i si len
      by_cases hsi : si = sIdx
      · subst si; simp only [beq_self_eq_true, ↓reduceIte] at hsym
        simp only [Bool.and_eq_true, beq_iff_eq] at hpre; rcases hpre with ⟨⟨_, rfl⟩, rfl⟩
        obtain ⟨_, vA, hevA, hfgA⟩ := symVal_get_eq hrel hva (by simp)
        obtain ⟨_, vB, hevB, hfgB⟩ := symVal_get_eq hrel hvb (by simp)
        have hvA : AVM.frameGet f0 sIdx = vA := by simpa [evalSymVal] using hevA
        have hvB : AVM.frameGet f0 len = vB := by simpa [evalSymVal] using hevB
        have hcmp : evalCmp 2 0 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) =
            if AVM.frameGet f0 sIdx < AVM.frameGet f0 len then 1 else 0 := by
          rw [hfgA, hfgB, ← hvA, ← hvB]; unfold evalCmp evalCmpBool; simp
        have hstepEq : AVM.step P s = .next { s with
            pc := s.pc + 1
            frame := AVM.frameSet s.frame d
              (if AVM.frameGet f0 sIdx < AVM.frameGet f0 len then 1 else 0) } := by
          rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; rw [hcmp]
        exact finishSetSlot_exec hrel hpc hmono hsym (Or.inr ⟨by simp, by simp⟩)
          hstepEq (fun _ => by simp [evalSymVal])
      · have hbeq : (si == sIdx) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsi)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsym; cases hsym
    · simp [hpre] at hsym
  · rename_i dLo dHi a b cin bits m
    by_cases hpre : (!st.stored && !st.arithDone && dLo != dHi &&
        bits == 64 && m == 0xffffffffffffffff) = true
    · simp only [hpre, ↓reduceIte] at hsym
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hpre
      rcases hpre with ⟨⟨⟨⟨hnotSt, hnotAr⟩, _⟩, rfl⟩, rfl⟩
      obtain ⟨hinv', hrel'⟩ := stepArithSym_unpack hrel hnotSt hnotAr hsym
      refine ⟨hinv', hmono, Or.inr ⟨{ s with pc := s.pc + 1, frame := _ },
        ?_, by dsimp only; omega, rfl, rfl, hrel'⟩⟩
      rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; rw [← stepCarry_eq_evalAddc]
    · simp [hpre] at hsym
  · rename_i dLo dHi a b cin m
    by_cases hpre : (!st.stored && !st.arithDone && dLo != dHi &&
        m == 0xffffffffffffffff) = true
    · simp only [hpre, ↓reduceIte] at hsym
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hpre
      rcases hpre with ⟨⟨⟨hnotSt, hnotAr⟩, _⟩, rfl⟩
      obtain ⟨hinv', hrel'⟩ := stepArithSym_unpack hrel hnotSt hnotAr hsym
      refine ⟨hinv', hmono, Or.inr ⟨{ s with pc := s.pc + 1, frame := _ },
        ?_, by dsimp only; omega, rfl, rfl, hrel'⟩⟩
      rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; rw [← stepCarry_eq_evalSubb]
    · simp [hpre] at hsym
  · rename_i src addr
    by_cases hpre : (!st.stored && st.arithDone) = true
    · simp only [hpre, ↓reduceIte] at hsym
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre; rcases hpre with ⟨hnotSt, har⟩
      cases hsv : st.slots.getD src.toNat .unk <;> cases had : st.slots.getD addr.toNat .unk <;>
        simp only [hsv, had] at hsym <;> try cases hsym
      rename_i sOut si
      by_cases hsi : si = sIdx
      · subst si; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsym
        subst hsym
        obtain ⟨_, vSrc, hevSrc, hfgSrc⟩ := symVal_get_eq hrel hsv (by simp)
        obtain ⟨_, vAdr, hevAdr, hfgAdr⟩ := symVal_get_eq hrel had (by simp)
        obtain ⟨_, op, sA, sB, cSlot, hop, hA', hB', hC'⟩ :=
          hrel.static.arithFields.resolve_left (by simp [har])
        obtain ⟨sA1, sB1, av, bv, hA1, hB1, hrA, hrB⟩ := hrel.arithLoadsOk har
        have hsAeq : sA1 = sA := by rw [hA'] at hA1; exact (Option.some.inj hA1).symm
        have hsBeq : sB1 = sB := by rw [hB'] at hB1; exact (Option.some.inj hB1).symm
        subst sA1 sB1
        have hvSrc : (stepCarry op av bv (AVM.frameGet f0 cSlot)).1 = vSrc := by
          simpa [evalSymVal, hop, hA', hB', hC', hrA, hrB] using hevSrc
        have hvAdr : limbAddr (AVM.frameGet f0 sOut) (AVM.frameGet f0 sIdx) = vAdr := by
          simpa [evalSymVal] using hevAdr
        have hmem0 : s.mem = m0 := hrel.memBeforeStore hnotSt
        have hinv' : StaticInv ns { st with stored := true, sOut? := some sOut } :=
          ⟨hrel.static.slotsSz, hrel.static.writtenSz, hrel.static.unwrittenInit,
            Or.inr ⟨har, op, sA, sB, cSlot, hop, hA', hB', hC'⟩,
            fun _ => ⟨har, sOut, rfl⟩⟩
        cases hstM : AVM.memStore m0 8 (limbAddr (AVM.frameGet f0 sOut) (AVM.frameGet f0 sIdx))
            (stepCarry op av bv (AVM.frameGet f0 cSlot)).1 with
        | none =>
          refine ⟨hinv', hmono, Or.inl ⟨?_, Or.inr ⟨op, sA, sB, sOut, cSlot, av, bv,
            rfl, har, hop, hA', hB', rfl, hC', hrA, hrB, hstM⟩⟩⟩
          unfold AVM.step; rw [hpc, hcode cur hcur, hins]; unfold Instr.sem AVM.dstep
          simp only [hfgSrc, ← hvSrc, hfgAdr, ← hvAdr, hmem0, hstM]
        | some m1 =>
          let s' : AVM.State := { s with pc := s.pc + 1, mem := m1 }
          refine ⟨hinv', hmono, Or.inr ⟨s', ?_, by dsimp only [s']; omega, rfl, rfl, ?_⟩⟩
          · unfold AVM.step; rw [hpc, hcode cur hcur, hins]; unfold Instr.sem AVM.dstep
            simp only [hfgSrc, ← hvSrc, hfgAdr, ← hvAdr, hmem0, hstM]; rfl
          · refine ⟨hinv', hrel.fLen, hrel.f0Len, hrel.slotMatch, fun hs0 => by simp at hs0,
              fun _ => ⟨op, sA, sB, sOut, cSlot, av, bv, m1, hop, hA', hB', rfl, hC', hrA, hrB,
                hstM, rfl⟩, hrel.arithLoadsOk⟩
      · have hbeq : (si == sIdx) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hsi)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsym; cases hsym
    · simp [hpre] at hsym
  · rename_i d a imm m
    by_cases hcondB : (imm == 1 && m == 0xffffffffffffffff) = true
    · simp only [hcondB, ↓reduceIte] at hsym
      simp only [Bool.and_eq_true, beq_iff_eq] at hcondB; rcases hcondB with ⟨rfl, rfl⟩
      exact stepIdxUnOp_exec hrel hpc hmono hsym ⟨by simp, by simp⟩
        (val := AVM.frameGet f0 sIdx + 1)
        (fun v hfg hv => by
          rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; rw [u64_and_allOnes, hfg, ← hv])
        (fun _ => by simp [evalSymVal])
    · simp [hcondB] at hsym
  · cases hsym


end LeanQbe.T.FastInterp
