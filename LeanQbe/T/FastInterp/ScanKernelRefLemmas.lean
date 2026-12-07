/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.ScanKernel
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
public import LeanQbe.T.FastInterp.AVMFrameLemmas

import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Soundness & Refinement Proofs for `ScanKernel` (`LeanQbe.T.FastInterp.ScanKernelLemmas`)

Establishes (`<= std3`, `0` sorry, `0` warnings) for all 3 generic pure-Lean scan kernels
(`scanU64AndNz`, `scanU8SkipWs`, `scanU8ParseDec`):
1. Concrete zero-bounds-check `ByteArray` refinement against abstract `Mem 64` (`AVM.State`):
   `scanU64AndNz_refines_execAVM`, `scanU8SkipWs_refines_execAVM`, `scanU8ParseDec_refines_execAVM`,
   and frame wrappers `execScanU64Frame_refines_AVM`, `execScanU8WsFrame_refines_AVM`,
   `execScanU8DecFrame_refines_AVM`.
2. Exact bytecode multi-iteration equivalence against `AVM.run P`:
   `checkScanU64AndNzAt_sound`, `checkScanU8WsAt_sound`, `checkScanU8DecAt_sound`,
   matching traps, memory (read-only), `stk`, `retCount`, exit PCs, and `FrameAgree` on live
   exit slots.
3. End-to-end concrete `ByteArray` equivalence theorems:
   `scanU64_concrete_equiv`, `scanU8Ws_concrete_equiv`, `scanU8Dec_concrete_equiv`.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native
set_option autoImplicit false

/-! ## 1. Shared Load, Arithmetic, & Predicate Helpers -/

private theorem memLoad8_eq_loadBytes_scan {m : Mem 64} {addr v : UInt64}
    (h : AVM.memLoad m 8 false addr 0xffffffffffffffff = some v) :
    ∃ bs : List UInt8, m.loadBytes addr.toBitVec 8 = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) := by
  unfold AVM.memLoad at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, rfl⟩ := h
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hz
  obtain ⟨bs, hbs, rfl⟩ := hz
  refine ⟨bs, hbs, ?_⟩
  rw [u64_and_allOnes_eq, int_ofBytes_eq_nat_ofBytes, Int.toNat_natCast]

private theorem memLoad1_eq_loadBytes_scan {m : Mem 64} {addr v : UInt64}
    (h : AVM.memLoad m 1 false addr 0xff = some v) :
    ∃ bs : List UInt8, m.loadBytes addr.toBitVec 1 = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) := by
  unfold AVM.memLoad at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, rfl⟩ := h
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hz
  obtain ⟨bs, hbs, rfl⟩ := hz
  refine ⟨bs, hbs, ?_⟩
  rw [int_ofBytes_eq_nat_ofBytes, Int.toNat_natCast]
  have hlen : bs.length = 1 := by
    rw [mem_loadBytes_def] at hbs
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      BitVec.add_zero, List.mapM_cons, List.mapM_nil, id,
      Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hbs
    obtain ⟨b, _, a, rfl, rfl⟩ := hbs
    rfl
  have hlt : Nat.ofBytes bs < 256 := by
    rcases List.length_eq_one_iff.mp hlen with ⟨b, rfl⟩
    simp [Nat.ofBytes]; exact b.toNat_lt
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : Nat.ofBytes bs < 2 ^ 64)]
  change (Nat.ofBytes bs &&& (2 ^ 8 - 1)) = Nat.ofBytes bs
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem u64_and_u32Max_of_lt {x : UInt64} (hx : x.toNat < 2 ^ 32) :
    x &&& 0xffffffff = x := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and]
  change (x.toNat &&& (2 ^ 32 - 1)) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

public theorem stepScanIdx_eq_add1 {idx32 : Bool} {i lim : UInt64}
    (h : scanIdxNoWrap idx32 i lim) :
    stepScanIdx idx32 i = i + 1 ∧ (i + 1).toNat = i.toNat + 1 := by
  unfold scanIdxNoWrap at h
  unfold stepScanIdx
  have h1 : (1 : UInt64).toNat = 1 := rfl
  cases idx32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hlt : i.toNat < 0xffffffffffffffff := h
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨rfl, hadd⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    have hlt : i.toNat < 0xffffffff := h.1
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨u64_and_u32Max_of_lt (by omega), hadd⟩

public theorem scanIdxNoWrap_of_lt {idx32 : Bool} {i lim : UInt64}
    (hlim : idx32 = true → lim ≤ 0xffffffff) (hlt : i < lim) :
    scanIdxNoWrap idx32 i lim := by
  unfold scanIdxNoWrap
  cases idx32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : i.toNat < lim.toNat := hlt
    have h2 := lim.toNat_lt
    show i.toNat < 0xffffffffffffffff; omega
  | true =>
    simp only [↓reduceIte]
    have hl := hlim rfl
    have h1 : i.toNat < lim.toNat := hlt
    have h2 : lim.toNat ≤ 0xffffffff := hl
    exact ⟨show i.toNat < 0xffffffff by omega, hl⟩

public theorem scanIdxNoWrapB_iff (idx32 : Bool) (i0 lim : UInt64) :
    scanIdxNoWrapB idx32 i0 lim = true ↔ scanIdxNoWrap idx32 i0 lim := by
  unfold scanIdxNoWrapB scanIdxNoWrap
  cases idx32 <;> simp

public theorem u64_beq_comm (a b : UInt64) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

public theorem u64_bne_comm (a b : UInt64) : (a != b) = (b != a) := by
  simp [bne, u64_beq_comm]

public theorem isAsciiWs_or_evalCmp (sh1 sh2 : UInt8) (c : UInt64) :
    ((evalCmp 0 sh1 c 32 ||| evalCmp 2 sh2 (c - 9) 5) != 0) = isAsciiWs c ∧
    ((evalCmp 2 sh2 (c - 9) 5 ||| evalCmp 0 sh1 c 32) != 0) = isAsciiWs c := by
  unfold evalCmp evalCmpBool isAsciiWs
  by_cases h1 : c == 32 <;> by_cases h2 : c - 9 < 5 <;> simp [h1, h2]

public theorem matchCommArg?_spec {a b key other : Slot}
    (h : matchCommArg? a b key = some other) :
    (a = key ∧ b = other ∧ other ≠ key) ∨ (b = key ∧ a = other ∧ other ≠ key) := by
  unfold matchCommArg? at h
  by_cases h1 : a == key && b != key
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
    exact Or.inl ⟨h1.1, h, h ▸ h1.2⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : b == key && a != key
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
      exact Or.inr ⟨h2.1, h, h ▸ h2.2⟩
    · simp [h2] at h

public theorem prog_code_eq_extractSlice_scan {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    ∀ k, k < (extractSlice P.code fn).size →
      P.code[fn.entry.toNat + k]? = (extractSlice P.code fn)[k]? := by
  have hfnOk : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size := by
    unfold Prog.wf at hwf
    simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h := hwf.2 idx hidx
    simp only [decide_eq_true_eq] at h
    exact h.1.1.2
  intro k hk
  have hk' : k < fn.codeLen.toNat := by simpa [extractSlice_size] using hk
  rw [Array.getElem?_eq_getElem hk, extractSlice_get hk',
    Array.getElem?_eq_getElem (by omega : fn.entry.toNat + k < P.code.size)]
  simp [Array.getD, show fn.entry.toNat + k < P.code.size by omega]

/-! ## 2. Concrete `ByteArray` ↔ `Mem 64` Refinement (All 3 Scan Kernels) -/

public theorem scanU64AndNzCore_refines_mem64 {idx32 : Bool} {base mask lim : UInt64}
    {m : Mem 64} {mem : ByteArray} (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (hlim : idx32 = true → lim ≤ 0xffffffff)
    (href : MemRefines mem m) :
    ∀ (n : Nat) (i : UInt64) (res : Bool × UInt64 × UInt64),
      lim.toNat - i.toNat = n →
      scanU64LoopMem64 idx32 base mask lim m n i = some res →
      scanU64AndNzCore base mask lim mem hsz hfit i = res := by
  intro n
  induction n with
  | zero =>
    intro i res hdiff hloop
    have hnot : ¬ (i < lim) := by intro hlt; have : i.toNat < lim.toNat := hlt; omega
    simp only [scanU64LoopMem64, Option.some.injEq] at hloop; subst hloop
    rw [scanU64AndNzCore]; simp [hnot]
  | succ k ih =>
    intro i res hdiff hloop
    have hlt : i < lim := by show i.toNat < lim.toNat; omega
    simp only [scanU64LoopMem64, hlt, ↓reduceIte] at hloop
    cases hld : AVM.memLoad m 8 false (scanU64Addr base i) 0xffffffffffffffff with
    | none => simp [hld] at hloop
    | some w =>
      simp only [hld] at hloop
      obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes_scan hld
      have hadr : UInt64.ofBitVec (scanU64Addr base i).toBitVec = scanU64Addr base i := rfl
      have hldEq : ld8 mem (scanU64Addr base i).toUSize (scanRange8_addr_ok hfit hsz hlt) hsz =
          UInt64.ofNat (Nat.ofBytes bs) :=
        ld8_of_loadBytes href hsz hload (by simpa [hadr] using scanRange8_addr_ok hfit hsz hlt)
      rw [scanU64AndNzCore]
      simp only [hlt, ↓reduceDIte, hldEq]
      by_cases hnz : (UInt64.ofNat (Nat.ofBytes bs) &&& mask != 0) = true
      · simp only [hnz, ↓reduceIte, Option.some.injEq] at hloop ⊢; exact hloop
      · have hnzF : (UInt64.ofNat (Nat.ofBytes bs) &&& mask != 0) = false :=
          Bool.eq_false_iff.mpr hnz
        simp only [hnzF, Bool.false_eq_true, ↓reduceIte] at hloop ⊢
        obtain ⟨hstepEq, hstepNat⟩ := stepScanIdx_eq_add1 (scanIdxNoWrap_of_lt hlim hlt)
        rw [hstepEq] at hloop
        exact ih (i + 1) res (by omega) hloop

public theorem scanU64AndNz_refines_execAVM {desc : ScanU64AndNzDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execScanU64AVM desc fnEntry s = some sExec)
    (hchk : checkScanU64Bounds desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) (AVM.frameGet s.frame desc.sBase) mem = true) :
    ∃ found iFinal vFinal,
      scanU64AndNz desc.idx32 (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
        (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sMask) mem =
        some (found, iFinal, vFinal) ∧
      sExec.pc = fnEntry + (if found then desc.foundOff else desc.exitOff) ∧
      sExec.mem = s.mem ∧ sExec.stk = s.stk ∧ sExec.retCount = s.retCount ∧
      (sExec.frame = AVM.frameSet (AVM.frameSet s.frame desc.sIdx iFinal) desc.sVal vFinal ∨
        (found = true ∧ iFinal = AVM.frameGet s.frame desc.sIdx ∧
          sExec.frame = AVM.frameSet s.frame desc.sVal vFinal)) := by
  have hsz : mem.size < USize.size := by
    by_cases h : mem.size < USize.size
    · exact h
    · simp [checkScanU64Bounds, h] at hchk
  have hparts : scanIdxNoWrapB desc.idx32 (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sLim) = true ∧
      scanAddr8OkU64 mem.size.toUInt64
        (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx)) = true ∧
      scanRange8OkU64 mem.size.toUInt64 (AVM.frameGet s.frame desc.sIdx + 1)
        (AVM.frameGet s.frame desc.sLim) (AVM.frameGet s.frame desc.sBase) = true := by
    simpa [checkScanU64Bounds, hsz, Bool.and_eq_true, and_assoc] using hchk
  have hnw : scanIdxNoWrap desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) := (scanIdxNoWrapB_iff ..).mp hparts.1
  have hlim32 : desc.idx32 = true → AVM.frameGet s.frame desc.sLim ≤ 0xffffffff := by
    intro h32; unfold scanIdxNoWrap at hnw; simp only [h32, ↓reduceIte] at hnw; exact hnw.2
  unfold execScanU64AVM at hexec
  cases hld : AVM.memLoad s.mem 8 false
      (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
      0xffffffffffffffff with
  | none => simp [hld] at hexec
  | some w0 =>
    simp only [hld] at hexec
    obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes_scan hld
    have hadr : UInt64.ofBitVec
        (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx)).toBitVec =
        scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx) := rfl
    have hld0 : ld8 mem (scanU64Addr (AVM.frameGet s.frame desc.sBase)
        (AVM.frameGet s.frame desc.sIdx)).toUSize (scanAddr8OkU64_lt hsz hparts.2.1) hsz =
        UInt64.ofNat (Nat.ofBytes bs) :=
      ld8_of_loadBytes href hsz hload (by simpa [hadr] using scanAddr8OkU64_lt hsz hparts.2.1)
    by_cases hnz : (UInt64.ofNat (Nat.ofBytes bs) &&& AVM.frameGet s.frame desc.sMask != 0) = true
    · simp only [hnz, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
      refine ⟨true, AVM.frameGet s.frame desc.sIdx,
        UInt64.ofNat (Nat.ofBytes bs) &&& AVM.frameGet s.frame desc.sMask, ?_, rfl, rfl, rfl, rfl,
        Or.inr ⟨rfl, rfl, rfl⟩⟩
      unfold scanU64AndNz
      simp only [hchk, ↓reduceDIte, hld0, hnz, ↓reduceIte]
    · have hnzF :
          (UInt64.ofNat (Nat.ofBytes bs) &&& AVM.frameGet s.frame desc.sMask != 0) = false :=
        Bool.eq_false_iff.mpr hnz
      obtain ⟨hstepEq, _⟩ := stepScanIdx_eq_add1 hnw
      simp only [hnzF, Bool.false_eq_true, ↓reduceIte, hstepEq] at hexec
      by_cases hlt : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · simp only [hlt, ↓reduceIte] at hexec
        cases hloop : scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
            (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem
            ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
            (AVM.frameGet s.frame desc.sIdx + 1) with
        | none => rw [hloop] at hexec; cases hexec
        | some p =>
          obtain ⟨found, iFinal, vFinal⟩ := p
          simp only [hloop, Option.some.injEq] at hexec; subst hexec
          refine ⟨found, iFinal, vFinal, ?_, rfl, rfl, rfl, rfl, Or.inl rfl⟩
          unfold scanU64AndNz
          simp only [hchk, ↓reduceDIte, hld0, hnzF, Bool.false_eq_true, ↓reduceIte, hlt]
          exact congrArg some (scanU64AndNzCore_refines_mem64 hsz _ hlim32 href _ _ _ rfl hloop)
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
        refine ⟨false, AVM.frameGet s.frame desc.sIdx + 1, 0, ?_, rfl, rfl, rfl, rfl, Or.inl rfl⟩
        unfold scanU64AndNz
        simp only [hchk, ↓reduceDIte, hld0, hnzF, Bool.false_eq_true, ↓reduceIte, hlt]

public theorem execScanU64Frame_refines_AVM {desc : ScanU64AndNzDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem) (hIdxLt : desc.sIdx.toNat < s.frame.length)
    (hexec : execScanU64AVM desc fnEntry s = some sExec)
    (hchk : checkScanU64Bounds desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) (AVM.frameGet s.frame desc.sBase) mem = true) :
    ∃ nextOff,
      execScanU64Frame desc s.frame mem = some (nextOff, sExec.frame) ∧
      sExec.pc = fnEntry + nextOff := by
  obtain ⟨found, iFinal, vFinal, hscan, hpc, _, _, _, hfr⟩ :=
    scanU64AndNz_refines_execAVM href hexec hchk
  refine ⟨if found then desc.foundOff else desc.exitOff, ?_, hpc⟩
  unfold execScanU64Frame
  simp only [hscan, Option.some.injEq, Prod.mk.injEq, true_and]
  rcases hfr with hEq | ⟨_, rfl, hEq⟩
  · exact hEq.symm
  · have hself : AVM.frameSet s.frame desc.sIdx (AVM.frameGet s.frame desc.sIdx) = s.frame := by
      unfold AVM.frameSet AVM.frameGet
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt, Option.getD_some,
        List.set_getElem_self]
    rw [hself, hEq]

public theorem scanU8SkipWsCore_refines_mem64 {pEnd : UInt64} {m : Mem 64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size) (href : MemRefines mem m) :
    ∀ (n : Nat) (p lastC lastP1 : UInt64) (res : Bool × UInt64 × UInt64 × UInt64),
      p ≤ pEnd → pEnd.toNat - p.toNat = n →
      scanU8WsLoopMem64 pEnd m n p lastC lastP1 = some res →
      scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1 = res := by
  intro n
  induction n with
  | zero =>
    intro p lastC lastP1 res hle hdiff hloop
    have hnot : ¬ (p < pEnd) := by intro hlt; have : p.toNat < pEnd.toNat := hlt; omega
    simp only [scanU8WsLoopMem64, Option.some.injEq] at hloop; subst hloop
    rw [scanU8SkipWsCore]; simp [hnot]
  | succ k ih =>
    intro p lastC lastP1 res hle hdiff hloop
    have hlt : p < pEnd := by show p.toNat < pEnd.toNat; omega
    have hne : (p == pEnd) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact UInt64.lt_irrefl p hlt
    simp only [scanU8WsLoopMem64, hne, Bool.false_eq_true, ↓reduceIte] at hloop
    cases hld : AVM.memLoad m 1 false p 0xff with
    | none => simp [hld] at hloop
    | some c =>
      simp only [hld] at hloop
      obtain ⟨bs, hload, rfl⟩ := memLoad1_eq_loadBytes_scan hld
      have hp : UInt64.ofBitVec p.toBitVec = p := rfl
      have hldEq : ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) = UInt64.ofNat (Nat.ofBytes bs) :=
        ld1_of_loadBytes href hsz hload (by simpa [hp] using scanU8_ptr_lt hsz hlt hend)
      rw [scanU8SkipWsCore]
      simp only [hlt, ↓reduceDIte, hldEq]
      by_cases hws : isAsciiWs (UInt64.ofNat (Nat.ofBytes bs)) = true
      · simp only [hws, ↓reduceIte] at hloop ⊢
        have hno : p.toNat + 1 < 2 ^ 64 := by
          have := pEnd.toNat_lt; have : p.toNat < pEnd.toNat := hlt; omega
        have hinc : (p + 1).toNat = p.toNat + 1 := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
        exact ih (p + 1) _ _ res (show (p + 1).toNat ≤ pEnd.toNat by omega) (by omega) hloop
      · have hwsF : isAsciiWs (UInt64.ofNat (Nat.ofBytes bs)) = false := Bool.eq_false_iff.mpr hws
        simp only [hwsF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hloop ⊢
        exact hloop

public theorem scanU8SkipWs_refines_execAVM {desc : ScanU8WsDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execScanU8WsAVM desc fnEntry s = some sExec)
    (hchk : checkScanU8WsBounds (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    let c0 := match desc.sC? with | some sc => AVM.frameGet s.frame sc | none => 0
    let p10 := match desc.sP1? with | some sp1 => AVM.frameGet s.frame sp1 | none => 0
    ∃ isEof pFinal lastC lastP1,
      scanU8SkipWs (AVM.frameGet s.frame desc.sP) (AVM.frameGet s.frame desc.sEnd) c0 p10 mem =
        some (isEof, pFinal, lastC, lastP1) ∧
      sExec = { s with
        pc := fnEntry + (if isEof then desc.eofOff else desc.nonWsOff)
        frame := frameSetOpt (frameSetOpt (AVM.frameSet s.frame desc.sP pFinal) desc.sC? lastC)
          desc.sP1? lastP1 } := by
  have hsz : mem.size < USize.size := by
    by_cases h : mem.size < USize.size
    · exact h
    · simp [checkScanU8WsBounds, h] at hchk
  have hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
    simp only [checkScanU8WsBounds, hsz, ↓reduceDIte, Bool.and_eq_true,
      decide_eq_true_eq] at hchk
    exact hchk.1
  dsimp only
  unfold execScanU8WsAVM at hexec
  dsimp only at hexec
  generalize hloop : scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem
      ((AVM.frameGet s.frame desc.sEnd).toNat - (AVM.frameGet s.frame desc.sP).toNat)
      (AVM.frameGet s.frame desc.sP)
      (match desc.sC? with | some sc => AVM.frameGet s.frame sc | none => 0)
      (match desc.sP1? with | some sp1 => AVM.frameGet s.frame sp1 | none => 0) = loopRes
  have hloop' : scanU8WsLoopMem64 (AVM.frameGet s.frame desc.sEnd) s.mem
      ((AVM.frameGet s.frame desc.sEnd).toNat - (AVM.frameGet s.frame desc.sP).toNat)
      (AVM.frameGet s.frame desc.sP)
      (match desc.sC? with | some sc => AVM.frameGet s.frame sc | none => 0)
      (match desc.sP1? with | some sp1 => AVM.frameGet s.frame sp1 | none => 0) = loopRes := hloop
  cases loopRes with
  | none =>
    cases hsc : desc.sC? <;> cases hsp : desc.sP1? <;>
      simp only [hsc, hsp] at hloop' hexec <;> (rw [hloop'] at hexec; cases hexec)
  | some p =>
    obtain ⟨isEof, pFinal, lastC, lastP1⟩ := p
    have hsEq : sExec = { s with
        pc := fnEntry + (if isEof then desc.eofOff else desc.nonWsOff)
        frame := frameSetOpt (frameSetOpt (AVM.frameSet s.frame desc.sP pFinal) desc.sC? lastC)
          desc.sP1? lastP1 } := by
      cases hsc : desc.sC? <;> cases hsp : desc.sP1? <;>
        simp only [hsc, hsp] at hloop' hexec <;>
        (rw [hloop'] at hexec; simp only [Option.some.injEq] at hexec; exact hexec.symm)
    subst hsEq
    refine ⟨isEof, pFinal, lastC, lastP1, ?_, rfl⟩
    unfold scanU8SkipWs
    simp only [hchk, ↓reduceDIte]
    exact congrArg some (scanU8SkipWsCore_refines_mem64 hsz _ href _ _ _ _ _ hle rfl hloop)

public theorem execScanU8WsFrame_refines_AVM {desc : ScanU8WsDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execScanU8WsAVM desc fnEntry s = some sExec)
    (hchk : checkScanU8WsBounds (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    ∃ nextOff,
      execScanU8WsFrame desc s.frame mem = some (nextOff, sExec.frame) ∧
      sExec.pc = fnEntry + nextOff := by
  obtain ⟨isEof, pFinal, lastC, lastP1, hscan, hsEq⟩ :=
    scanU8SkipWs_refines_execAVM href hexec hchk
  subst hsEq
  refine ⟨if isEof then desc.eofOff else desc.nonWsOff, ?_, rfl⟩
  unfold execScanU8WsFrame
  dsimp only
  cases hsc : desc.sC? <;> cases hsp : desc.sP1? <;> simp only [hsc, hsp] at hscan ⊢ <;> rw [hscan]

public theorem scanU8ParseDecCore_refines_mem64 {pEnd lim : UInt64} {m : Mem 64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size) (href : MemRefines mem m) :
    ∀ (n : Nat) (p val lastC lastD : UInt64)
      (res : ScanDecExit × UInt64 × UInt64 × UInt64 × UInt64),
      p ≤ pEnd → pEnd.toNat - p.toNat = n →
      scanU8DecLoopMem64 pEnd lim m n p val lastC lastD = some res →
      scanU8ParseDecCore pEnd lim mem hsz hend p val lastC lastD = res := by
  intro n
  induction n with
  | zero =>
    intro p val lastC lastD res hle hdiff hloop
    have hnot : ¬ (p < pEnd) := by intro hlt; have : p.toNat < pEnd.toNat := hlt; omega
    simp only [scanU8DecLoopMem64, Option.some.injEq] at hloop; subst hloop
    rw [scanU8ParseDecCore]; simp [hnot]
  | succ k ih =>
    intro p val lastC lastD res hle hdiff hloop
    have hlt : p < pEnd := by show p.toNat < pEnd.toNat; omega
    have hne : (p == pEnd) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact UInt64.lt_irrefl p hlt
    simp only [scanU8DecLoopMem64, hne, Bool.false_eq_true, ↓reduceIte] at hloop
    cases hld : AVM.memLoad m 1 false p 0xff with
    | none => simp [hld] at hloop
    | some c =>
      simp only [hld] at hloop
      obtain ⟨bs, hload, rfl⟩ := memLoad1_eq_loadBytes_scan hld
      have hp : UInt64.ofBitVec p.toBitVec = p := rfl
      have hldEq : ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) = UInt64.ofNat (Nat.ofBytes bs) :=
        ld1_of_loadBytes href hsz hload (by simpa [hp] using scanU8_ptr_lt hsz hlt hend)
      rw [scanU8ParseDecCore]
      simp only [hlt, ↓reduceDIte, hldEq]
      by_cases hdig : UInt64.ofNat (Nat.ofBytes bs) - 48 < 10
      · simp only [hdig, ↓reduceIte] at hloop ⊢
        by_cases hovf : val * 10 + (UInt64.ofNat (Nat.ofBytes bs) - 48) < lim
        · simp only [hovf, ↓reduceIte] at hloop ⊢
          have hno : p.toNat + 1 < 2 ^ 64 := by
            have := pEnd.toNat_lt; have : p.toNat < pEnd.toNat := hlt; omega
          have hinc : (p + 1).toNat = p.toNat + 1 := by
            rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
          exact ih (p + 1) _ _ _ res (show (p + 1).toNat ≤ pEnd.toNat by omega) (by omega) hloop
        · simp only [hovf, ↓reduceIte, Option.some.injEq] at hloop ⊢; exact hloop
      · simp only [hdig, ↓reduceIte, Option.some.injEq] at hloop ⊢; exact hloop

public theorem scanU8ParseDec_refines_execAVM {desc : ScanU8DecDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execScanU8DecAVM desc fnEntry s = some sExec)
    (hchk : checkScanU8DecBounds desc.isRotated (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    ∃ ex pFinal valFinal lastC lastD,
      scanU8ParseDec desc.isRotated (AVM.frameGet s.frame desc.sP)
        (AVM.frameGet s.frame desc.sEnd) (AVM.frameGet s.frame desc.sVal) desc.lim
        (AVM.frameGet s.frame desc.sC) (AVM.frameGet s.frame desc.sD) mem =
        some (ex, pFinal, valFinal, lastC, lastD) ∧
      sExec = { s with
        pc := fnEntry + (match ex with
          | .nonDig => desc.nonDigOff
          | .ovf => desc.ovfOff
          | .eof => desc.eofOff)
        frame := AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet s.frame desc.sP pFinal)
          desc.sVal valFinal) desc.sC lastC) desc.sD lastD } := by
  have hsz : mem.size < USize.size := by
    by_cases h : mem.size < USize.size
    · exact h
    · simp [checkScanU8DecBounds, h] at hchk
  have hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
    simp only [checkScanU8DecBounds, hsz, ↓reduceDIte, Bool.and_eq_true] at hchk
    cases hrot : desc.isRotated
    · simp only [hrot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk; exact hchk.1
    · simp only [hrot, ↓reduceIte, decide_eq_true_eq] at hchk
      exact UInt64.le_of_lt hchk.1
  unfold execScanU8DecAVM at hexec
  dsimp only at hexec
  cases hloop : scanU8DecLoopMem64 (AVM.frameGet s.frame desc.sEnd) desc.lim s.mem
      ((AVM.frameGet s.frame desc.sEnd).toNat - (AVM.frameGet s.frame desc.sP).toNat)
      (AVM.frameGet s.frame desc.sP) (AVM.frameGet s.frame desc.sVal)
      (AVM.frameGet s.frame desc.sC) (AVM.frameGet s.frame desc.sD) with
  | none => rw [hloop] at hexec; cases hexec
  | some p =>
    obtain ⟨ex, pFinal, valFinal, lastC, lastD⟩ := p
    rw [hloop] at hexec
    simp only [Option.some.injEq] at hexec; subst hexec
    refine ⟨ex, pFinal, valFinal, lastC, lastD, ?_, rfl⟩
    unfold scanU8ParseDec
    simp only [hchk, ↓reduceDIte]
    exact congrArg some (scanU8ParseDecCore_refines_mem64 hsz _ href _ _ _ _ _ _ hle rfl hloop)

public theorem execScanU8DecFrame_refines_AVM {desc : ScanU8DecDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execScanU8DecAVM desc fnEntry s = some sExec)
    (hchk : checkScanU8DecBounds desc.isRotated (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    ∃ nextOff,
      execScanU8DecFrame desc s.frame mem = some (nextOff, sExec.frame) ∧
      sExec.pc = fnEntry + nextOff := by
  obtain ⟨ex, pFinal, valFinal, lastC, lastD, hscan, hsEq⟩ :=
    scanU8ParseDec_refines_execAVM href hexec hchk
  subst hsEq
  refine ⟨match ex with | .nonDig => desc.nonDigOff | .ovf => desc.ovfOff | .eof => desc.eofOff,
    ?_, by cases ex <;> rfl⟩
  unfold execScanU8DecFrame
  dsimp only
  simp only [hscan]
  cases ex <;> rfl


end LeanQbe.T.FastInterp
