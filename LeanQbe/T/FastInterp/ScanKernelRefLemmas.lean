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
public import LeanQbe.T.FastInterp.IndirectScanKernel
public import LeanQbe.T.FastInterp.KernelProofBase

import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Concrete Refinement & `scanU64AndNz` Soundness (`LeanQbe.T.FastInterp.ScanKernelRefLemmas`)

Concrete `ByteArray` ↔ `Mem 64` refinement for v1 scan kernels (`scanU64AndNz`, `scanU8SkipWs`,
`scanU8ParseDec`), plus `checkScanU64AndNzAt_sound`, `checkScanU32EqRot_loop`, and strided
`checkScanU32AndNzAt_sound` (`<= std3`, `0` sorry, `0` warnings).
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
  apply UInt64.toNat.inj; rw [UInt64.toNat_and]
  change (x.toNat &&& (2 ^ 32 - 1)) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

public theorem stepScanIdx_eq_add1 {idx32 : Bool} {i lim : UInt64}
    (h : scanIdxNoWrap idx32 i lim) :
    stepScanIdx idx32 i = i + 1 ∧ (i + 1).toNat = i.toNat + 1 := by
  unfold scanIdxNoWrap at h; unfold stepScanIdx
  have h1 : (1 : UInt64).toNat = 1 := rfl
  cases idx32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hlt : i.toNat < 0xffffffffffffffff := h
    exact ⟨rfl, by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)⟩
  | true =>
    simp only [↓reduceIte] at h ⊢; have hlt : i.toNat < 0xffffffff := h.1
    exact ⟨u64_and_u32Max_of_lt (by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega),
      by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)⟩

public theorem scanIdxNoWrap_of_lt {idx32 : Bool} {i lim : UInt64}
    (hlim : idx32 = true → lim ≤ 0xffffffff) (hlt : i < lim) :
    scanIdxNoWrap idx32 i lim := by
  unfold scanIdxNoWrap; cases idx32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have : i.toNat < lim.toNat := hlt; have := lim.toNat_lt
    show i.toNat < 0xffffffffffffffff; omega
  | true =>
    simp only [↓reduceIte]; have hl := hlim rfl
    have : i.toNat < lim.toNat := hlt; have : lim.toNat ≤ 0xffffffff := hl
    exact ⟨show i.toNat < 0xffffffff by omega, hl⟩

public theorem scanIdxNoWrapB_iff (idx32 : Bool) (i0 lim : UInt64) :
    scanIdxNoWrapB idx32 i0 lim = true ↔ scanIdxNoWrap idx32 i0 lim := by
  unfold scanIdxNoWrapB scanIdxNoWrap; cases idx32 <;> simp

public theorem u64_beq_comm (a b : UInt64) : (a == b) = (b == a) := by
  by_cases h : a = b; · subst h; rfl
  simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

public theorem u64_bne_comm (a b : UInt64) : (a != b) = (b != a) := by simp [bne, u64_beq_comm]

public theorem isAsciiWs_or_evalCmp (sh1 sh2 : UInt8) (c : UInt64) :
    ((evalCmp 0 sh1 c 32 ||| evalCmp 2 sh2 (c - 9) 5) != 0) = isAsciiWs c ∧
    ((evalCmp 2 sh2 (c - 9) 5 ||| evalCmp 0 sh1 c 32) != 0) = isAsciiWs c := by
  unfold evalCmp evalCmpBool isAsciiWs; by_cases h1 : c == 32 <;> by_cases h2 : c - 9 < 5 <;>
    simp [h1, h2]

public theorem matchCommArg?_spec {a b key other : Slot}
    (h : matchCommArg? a b key = some other) :
    (a = key ∧ b = other ∧ other ≠ key) ∨ (b = key ∧ a = other ∧ other ≠ key) := by
  unfold matchCommArg? at h
  by_cases h1 : a == key && b != key
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1; exact Or.inl ⟨h1.1, h, h ▸ h1.2⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : b == key && a != key
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2; exact Or.inr ⟨h2.1, h, h ▸ h2.2⟩
    · simp [h2] at h

public theorem prog_code_eq_extractSlice_scan {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    ∀ k, k < (extractSlice P.code fn).size →
      P.code[fn.entry.toNat + k]? = (extractSlice P.code fn)[k]? := by
  have hfnOk : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size := by
    unfold Prog.wf at hwf; simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h := hwf.2 idx hidx; simp only [decide_eq_true_eq] at h; exact h.1.1.2
  intro k hk; have hk' : k < fn.codeLen.toNat := by simpa [extractSlice_size] using hk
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
    rw [scanU64AndNzCore_eq_unfold]; simp [hnot]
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
      rw [scanU64AndNzCore_eq_unfold]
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
    by_cases h : mem.size < USize.size; exact h; simp [checkScanU64Bounds, h] at hchk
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
    simp only [hld] at hexec; obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes_scan hld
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
      unfold scanU64AndNz; simp only [hchk, ↓reduceDIte, hld0, hnz, ↓reduceIte]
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
    rw [scanU8SkipWsCore_eq_unfold]; simp [hnot]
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
      rw [scanU8SkipWsCore_eq_unfold]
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
    rw [scanU8ParseDecCore_eq_unfold]; simp [hnot]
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
      rw [scanU8ParseDecCore_eq_unfold]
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
    by_cases h : mem.size < USize.size; exact h; simp [checkScanU8DecBounds, h] at hchk
  have hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
    simp only [checkScanU8DecBounds, hsz, ↓reduceDIte, Bool.and_eq_true] at hchk
    cases hrot : desc.isRotated
    · simp only [hrot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk; exact hchk.1
    · simp only [hrot, ↓reduceIte, decide_eq_true_eq] at hchk; exact UInt64.le_of_lt hchk.1
  unfold execScanU8DecAVM at hexec; dsimp only at hexec
  cases hloop : scanU8DecLoopMem64 (AVM.frameGet s.frame desc.sEnd) desc.lim s.mem
      ((AVM.frameGet s.frame desc.sEnd).toNat - (AVM.frameGet s.frame desc.sP).toNat)
      (AVM.frameGet s.frame desc.sP) (AVM.frameGet s.frame desc.sVal)
      (AVM.frameGet s.frame desc.sC) (AVM.frameGet s.frame desc.sD) with
  | none => rw [hloop] at hexec; cases hexec
  | some p =>
    obtain ⟨ex, pFinal, valFinal, lastC, lastD⟩ := p
    rw [hloop] at hexec; simp only [Option.some.injEq] at hexec; subst hexec
    refine ⟨ex, pFinal, valFinal, lastC, lastD, ?_, rfl⟩
    unfold scanU8ParseDec; simp only [hchk, ↓reduceDIte]
    exact congrArg some (scanU8ParseDecCore_refines_mem64 hsz _ href _ _ _ _ _ _ hle rfl hloop)

public theorem execScanU8DecFrame_refines_AVM {desc : ScanU8DecDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execScanU8DecAVM desc fnEntry s = some sExec)
    (hchk : checkScanU8DecBounds desc.isRotated (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    ∃ nextOff, execScanU8DecFrame desc s.frame mem = some (nextOff, sExec.frame) ∧
      sExec.pc = fnEntry + nextOff := by
  obtain ⟨ex, pFinal, valFinal, lastC, lastD, hscan, hsEq⟩ :=
    scanU8ParseDec_refines_execAVM href hexec hchk
  subst hsEq
  refine ⟨match ex with | .nonDig => desc.nonDigOff | .ovf => desc.ovfOff | .eof => desc.eofOff,
    ?_, by cases ex <;> rfl⟩
  unfold execScanU8DecFrame; dsimp only; simp only [hscan]; cases ex <;> rfl

/-! ## 3. Bytecode Soundness & Concrete Equivalence for `scanU64AndNz` -/

private structure ScanU64IterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : ScanU64AndNzDesc) : Prop where
  sIdxNeVal : desc.sIdx ≠ desc.sVal
  sIdxLt : desc.sIdx.toNat < fn.numSlots.toNat
  sValLt : desc.sVal.toNat < fn.numSlots.toNat
  foundLiveSz : (liveIn.getD desc.foundOff #[]).size = fn.numSlots.toNat
  exitLiveSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat
  iter : ∀ s : AVM.State,
    s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    match AVM.memLoad s.mem 8 false
        (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
        0xffffffffffffffff with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some w =>
      let v := w &&& AVM.frameGet s.frame desc.sMask
      if v != 0 then
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + desc.foundOff ∧
          s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
          s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sIdx = AVM.frameGet s.frame desc.sIdx ∧
          AVM.frameGet s1.frame desc.sVal = v ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ desc.sVal.toNat →
            (liveIn.getD desc.foundOff #[]).getD u false = true →
            s1.frame.getD u 0 = s.frame.getD u 0)
      else
        let i1 := stepScanIdx desc.idx32 (AVM.frameGet s.frame desc.sIdx)
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat +
            (if i1 < AVM.frameGet s.frame desc.sLim then desc.headerOff else desc.exitOff) ∧
          s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
          s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame desc.sIdx = i1 ∧
          AVM.frameGet s1.frame desc.sVal = 0 ∧
          AVM.frameGet s1.frame desc.sLim = AVM.frameGet s.frame desc.sLim ∧
          AVM.frameGet s1.frame desc.sBase = AVM.frameGet s.frame desc.sBase ∧
          AVM.frameGet s1.frame desc.sMask = AVM.frameGet s.frame desc.sMask ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ desc.sIdx.toNat → u ≠ desc.sVal.toNat →
            ((liveIn.getD desc.foundOff #[]).getD u false = true ∨
             (liveIn.getD desc.exitOff #[]).getD u false = true) →
            s1.frame.getD u 0 = s.frame.getD u 0)

private theorem sc_u64_mul8_eq_shl3 (x : UInt64) : x * (8 : UInt64) = x <<< (3 : UInt64) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mul, UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl,
    Nat.shiftLeft_eq]; rfl

private theorem scale_instr_eq {ins0 : Instr} {t0 sIdx0 : Slot}
    (hsc : (match ins0 with
      | .shlI t0 sIdx0 3 0xffffffffffffffff => some (t0, sIdx0)
      | .mulI t0 sIdx0 8 0xffffffffffffffff => some (t0, sIdx0)
      | _ => none) = some (t0, sIdx0)) :
    ins0 = .shlI t0 sIdx0 3 0xffffffffffffffff ∨ ins0 = .mulI t0 sIdx0 8 0xffffffffffffffff := by
  split at hsc <;> simp_all

private theorem br_instr_eq {ins4 : Instr} {c4 : Slot} {foundPc : UInt32}
    (hbr : (match ins4 with
      | .jnz c foundPc => some (c, foundPc)
      | .jneI c 0 foundPc => some (c, foundPc)
      | _ => none) = some (c4, foundPc)) :
    ins4 = .jnz c4 foundPc ∨ ins4 = .jneI c4 0 foundPc := by
  split at hbr <;> simp_all

private theorem checkScanU64AndNzAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU64AndNzDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkScanU64AndNzAt fn slice liveIn st = some desc) :
    ScanU64IterContract P fn liveIn desc := by
  unfold checkScanU64AndNzAt at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 7 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 7 ≥ slice.size) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    have hst7 : st + 7 < slice.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
    split at hchk <;> try cases hchk
    rename_i ins0 t1 a1 b1 t2 t1' t3 a3 b3 ins4 sIdx5d sIdx5s maskIdx sIdx6 sLim backPc
      h0 h1 h2 h3 h4 h5 h6
    split at hchk <;> try cases hchk
    rename_i t0 sIdx0 c4 foundPc idx32 hsc hbr hidx32
    split at hchk <;> try cases hchk
    rename_i sBase sMask hmBase hmMask
    split at hchk
    · rename_i heLe
      split at hchk
      · rename_i hcond
        simp only [Option.some.injEq] at hchk; subst hchk
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
          decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn,
          Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨⟨hPcs, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
        rcases hPcs with ⟨⟨⟨hFndLt, hBackPc⟩, hFndSz⟩, hExitSz⟩
        rcases hRegs with ⟨⟨⟨⟨heq5d, heq5s⟩, heq6⟩, heqt1'⟩, heqc4⟩
        subst sIdx5d; subst sIdx5s; subst sIdx6; subst t1'; subst c4
        rcases hBds with ⟨⟨⟨hIdxLt, ht3Lt⟩, hLimLt, hBaseLt, hMaskLt⟩, ht0Lt, ht1Lt, ht2Lt⟩
        rcases hDisj with ⟨⟨⟨⟨hILim, hIBase, hIMask⟩, ht3I⟩, ht3Lim, ht3Base, ht3Mask⟩,
          ⟨ht0I, ht0Lim, ht0Base, ht0Mask⟩, ⟨ht1I, ht1Lim, ht1Base, ht1Mask⟩,
          ⟨ht2I, ht2Lim, ht2Base, ht2Mask⟩⟩
        rcases hDead with ⟨ht0D, ht1D, ht2D⟩
        refine ⟨ht3I.symm, hIdxLt, ht3Lt, hFndSz, hExitSz, fun s hpc hlen => ?_⟩
        let offV := AVM.frameGet s.frame sIdx0 <<< 3
        let f1 := AVM.frameSet s.frame t0 offV
        let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
        have hs0 : AVM.step P s = .next s1 := by
          unfold AVM.step; rw [hpc, hcode st (by omega), h0]
          rcases scale_instr_eq hsc with rfl | rfl <;> dsimp only [Instr.sem, AVM.dstep] <;>
            simp [u64_and_allOnes_eq, sc_u64_mul8_eq_shl3, offV, f1, s1, hpc, Nat.add_assoc]
        let addrV := scanU64Addr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx0)
        let f2 := AVM.frameSet f1 t1 addrV
        let s2 : AVM.State := { s1 with pc := fn.entry.toNat + (st + 2), frame := f2 }
        have haddVal :
            (AVM.frameGet f1 a1 + AVM.frameGet f1 b1) &&& 0xffffffffffffffff = addrV := by
          rcases matchCommArg?_spec hmBase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
            rw [frameGet_frameSet_self _ (by rw [hlen]; exact ht0Lt),
              frameGet_set_ne _ ht0Base, u64_and_allOnes_eq]
          · rw [UInt64.add_comm]; rfl
          · rfl
        have hs1 : AVM.step P s1 = .next s2 := by
          unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
          dsimp only [Instr.sem, AVM.dstep]
          rw [haddVal, show fn.entry.toNat + (st + 1) + 1 = fn.entry.toNat + (st + 2) by omega]
        have hf2Addr : AVM.frameGet f2 t1 = addrV :=
          frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, ht1Lt])
        cases hld : AVM.memLoad s.mem 8 false addrV 0xffffffffffffffff with
        | none =>
          refine ⟨2, fun r => ?_⟩
          rw [show 2 + 1 + r = 1 + (1 + (1 + r)) by omega, Nat.add_comm 1 (1 + (1 + r))]
          dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hs1]
          rw [Nat.add_comm 1 r]; dsimp only [AVM.run]
          have htrap : AVM.step P s2 = .trap := by
            unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) (by omega), h2]
            dsimp only [Instr.sem, AVM.dstep]; rw [hf2Addr, hld]
          rw [htrap]
        | some w =>
          let f3 := AVM.frameSet f2 t2 w
          let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := f3 }
          have hs2 : AVM.step P s2 = .next s3 := by
            unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) (by omega), h2]
            dsimp only [Instr.sem, AVM.dstep]
            rw [hf2Addr, hld,
              show fn.entry.toNat + (st + 2) + 1 = fn.entry.toNat + (st + 3) by omega]
          let v := w &&& AVM.frameGet s.frame sMask
          let f4 := AVM.frameSet f3 t3 v
          let s4 : AVM.State := { s with pc := fn.entry.toNat + (st + 4), frame := f4 }
          have hf3Mask : AVM.frameGet f3 sMask = AVM.frameGet s.frame sMask := by
            rw [frameGet_set_ne _ ht2Mask, frameGet_set_ne _ ht1Mask, frameGet_set_ne _ ht0Mask]
          have handVal : (AVM.frameGet f3 a3 &&& AVM.frameGet f3 b3) = v := by
            rcases matchCommArg?_spec hmMask with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rw [frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, ht2Lt]), hf3Mask]
            · rw [frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, ht2Lt]), hf3Mask,
                UInt64.and_comm]
          have hs3 : AVM.step P s3 = .next s4 := by
            unfold AVM.step; dsimp only [s3]; rw [hcode (st + 3) (by omega), h3]
            dsimp only [Instr.sem, AVM.dstep]
            rw [handVal, show fn.entry.toNat + (st + 3) + 1 = fn.entry.toNat + (st + 4) by omega]
          have hf4v : AVM.frameGet f4 t3 = v :=
            frameGet_frameSet_self _ (by simp [f3, f2, f1, AVM.frameSet, hlen, ht3Lt])
          have hf4Idx : AVM.frameGet f4 sIdx0 = AVM.frameGet s.frame sIdx0 := by
            rw [frameGet_set_ne _ ht3I.symm, frameGet_set_ne _ ht2I.symm,
              frameGet_set_ne _ ht1I.symm, frameGet_set_ne _ ht0I.symm]
          have hpres4 : ∀ u, u ≠ t0.toNat → u ≠ t1.toNat → u ≠ t2.toNat → u ≠ t3.toNat →
              f4.getD u 0 = s.frame.getD u 0 := fun u hu0 hu1 hu2 hu3 => by
            simp only [f4, f3, f2, f1]
            rw [frameSet_getD_ne _ _ _ hu3, frameSet_getD_ne _ _ _ hu2,
              frameSet_getD_ne _ _ _ hu1, frameSet_getD_ne _ _ _ hu0]
          have hrun4 : ∀ r, AVM.run P (4 + r) s = AVM.run P r s4 := fun r => by
            rw [show 4 + r = 1 + (1 + (1 + (1 + r))) by omega,
              Nat.add_comm 1 (1 + (1 + (1 + r)))]
            dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (1 + r))]
            dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + r)]
            dsimp only [AVM.run]; rw [hs2, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs3]
          dsimp only
          by_cases hnz : (w &&& AVM.frameGet s.frame sMask != 0) = true
          · simp only [hnz, ↓reduceIte]
            let sFnd : AVM.State :=
              { s with pc := fn.entry.toNat + (foundPc.toNat - fn.entry.toNat), frame := f4 }
            have hs4 : AVM.step P s4 = .next sFnd := by
              unfold AVM.step; dsimp only [s4]; rw [hcode (st + 4) (by omega), h4]
              rcases br_instr_eq hbr with rfl | rfl <;>
                (dsimp only [Instr.sem, AVM.dstep]; rw [hf4v];
                 simp [v, hnz, sFnd, Nat.add_sub_of_le heLe])
            refine ⟨5, sFnd, by omega, fun r => ?_, rfl, rfl, rfl, rfl,
              by simp [sFnd, f4, f3, f2, f1, AVM.frameSet, hlen], hf4Idx, hf4v, ?_⟩
            · rw [show 5 + r = 4 + (1 + r) by omega, hrun4, Nat.add_comm 1 r]
              dsimp only [AVM.run]; rw [hs4]
            · intro u _ hu3 huLive
              have neOfT : ∀ t : Slot, (t = t3 ∨
                  (liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false ∧
                  (liveIn.getD (st + 7) #[]).getD t.toNat false = false) → u ≠ t.toNat := by
                intro t ht heq; rcases ht with rfl | ⟨hd, _⟩
                · exact hu3 heq
                · rw [heq, hd] at huLive; cases huLive
              exact hpres4 u (neOfT t0 ht0D) (neOfT t1 ht1D) (neOfT t2 ht2D) hu3
          · have hnzF : (w &&& AVM.frameGet s.frame sMask != 0) = false := Bool.eq_false_iff.mpr hnz
            have hv0 : v = 0 := by simpa [v, bne_eq_false_iff_eq] using hnzF
            simp only [hnzF, Bool.false_eq_true, ↓reduceIte]
            let s5 : AVM.State := { s with pc := fn.entry.toNat + (st + 5), frame := f4 }
            have hs4 : AVM.step P s4 = .next s5 := by
              unfold AVM.step; dsimp only [s4]; rw [hcode (st + 4) (by omega), h4]
              rcases br_instr_eq hbr with rfl | rfl <;>
                (dsimp only [Instr.sem, AVM.dstep]; rw [hf4v, hv0];
                 simp [s5, show fn.entry.toNat + (st + 4) + 1 = fn.entry.toNat + (st + 5) by omega])
            let i1 := stepScanIdx idx32 (AVM.frameGet s.frame sIdx0)
            have hmaskEq : (AVM.frameGet s.frame sIdx0 + 1) &&& maskIdx = i1 := by
              unfold i1 stepScanIdx; by_cases hm32 : maskIdx == 0xffffffff
              · simp only [hm32, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
                simp only [beq_iff_eq] at hm32; subst hm32; simp
              · simp only [hm32, Bool.false_eq_true, ↓reduceIte] at hidx32
                by_cases hm64 : maskIdx == 0xffffffffffffffff
                · simp only [hm64, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
                  simp only [beq_iff_eq] at hm64; subst hm64; simp [u64_and_allOnes_eq]
                · simp [hm64] at hidx32
            let f5 := AVM.frameSet f4 sIdx0 i1
            let s6 : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := f5 }
            have hs5 : AVM.step P s5 = .next s6 := by
              unfold AVM.step; dsimp only [s5]; rw [hcode (st + 5) (by omega), h5]
              dsimp only [Instr.sem, AVM.dstep]; rw [hf4Idx, hmaskEq]
              simp [f5, s6, show fn.entry.toNat + (st + 5) + 1 = fn.entry.toNat + (st + 6) by omega]
            have hf5Idx : AVM.frameGet f5 sIdx0 = i1 :=
              frameGet_frameSet_self _ (by simp [f4, f3, f2, f1, AVM.frameSet, hlen, hIdxLt])
            have hf5Lim : AVM.frameGet f5 sLim = AVM.frameGet s.frame sLim := by
              rw [frameGet_set_ne _ hILim]
              exact hpres4 _ (slot_toNat_ne_of_ne ht0Lim) (slot_toNat_ne_of_ne ht1Lim)
                (slot_toNat_ne_of_ne ht2Lim) (slot_toNat_ne_of_ne ht3Lim)
            let p7 := fn.entry.toNat + (if i1 < AVM.frameGet s.frame sLim then st else st + 7)
            let s7 : AVM.State := { s with pc := p7, frame := f5 }
            have hs6 : AVM.step P s6 = .next s7 := by
              unfold AVM.step; dsimp only [s6]; rw [hcode (st + 6) (by omega), h6]
              dsimp only [Instr.sem, AVM.dstep]; rw [hf5Idx, hf5Lim]
              by_cases hlt : i1 < AVM.frameGet s.frame sLim <;>
                simp [hlt, hBackPc, s7, p7,
                  show fn.entry.toNat + (st + 6) + 1 = fn.entry.toNat + (st + 7) by omega]
            refine ⟨7, s7, by omega, fun r => ?_, rfl, rfl, rfl, rfl,
              by simp [s7, f5, f4, f3, f2, f1, AVM.frameSet, hlen], hf5Idx, ?_, hf5Lim, ?_, ?_, ?_⟩
            · rw [show 7 + r = 4 + (1 + (1 + (1 + r))) by omega, hrun4,
                Nat.add_comm 1 (1 + (1 + r))]
              dsimp only [AVM.run]; rw [hs4, Nat.add_comm 1 (1 + r)]
              dsimp only [AVM.run]; rw [hs5, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs6]
            · rw [frameGet_set_ne _ ht3I, hf4v, hv0]
            · rw [frameGet_set_ne _ hIBase]
              exact hpres4 _ (slot_toNat_ne_of_ne ht0Base) (slot_toNat_ne_of_ne ht1Base)
                (slot_toNat_ne_of_ne ht2Base) (slot_toNat_ne_of_ne ht3Base)
            · rw [frameGet_set_ne _ hIMask]
              exact hpres4 _ (slot_toNat_ne_of_ne ht0Mask) (slot_toNat_ne_of_ne ht1Mask)
                (slot_toNat_ne_of_ne ht2Mask) (slot_toNat_ne_of_ne ht3Mask)
            · intro u _ huI huV huLive
              have neOfT : ∀ t : Slot, (t = t3 ∨
                  (liveIn.getD (foundPc.toNat - fn.entry.toNat) #[]).getD t.toNat false = false ∧
                  (liveIn.getD (st + 7) #[]).getD t.toNat false = false) → u ≠ t.toNat := by
                intro t ht heq; rcases ht with rfl | ⟨hd1, hd2⟩
                · exact huV heq
                · rcases huLive with hl1 | hl2 <;> simp_all
              rw [frameSet_getD_ne _ _ _ huI]
              exact hpres4 u (neOfT t0 ht0D) (neOfT t1 ht1D) (neOfT t2 ht2D) huV
      · cases hchk
    · cases hchk

private theorem scanU64_tail_equiv {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : ScanU64AndNzDesc} (hc : ScanU64IterContract P fn liveIn desc)
    (hlim32 : desc.idx32 = true → ∀ s : AVM.State,
      AVM.frameGet s.frame desc.sLim ≤ 0xffffffff → True) :
    ∀ n s, s.pc = fn.entry.toNat + desc.headerOff → s.frame.length = fn.numSlots.toNat →
      (desc.idx32 = true → AVM.frameGet s.frame desc.sLim ≤ 0xffffffff) →
      AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim →
      (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat = n →
      match scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
          (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem n
          (AVM.frameGet s.frame desc.sIdx) with
      | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
      | some (found, iFinal, vFinal) =>
        let exitOff := if found then desc.foundOff else desc.exitOff
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = fn.entry.toNat + exitOff ∧ s'.mem = s.mem ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[])
            (AVM.frameSet (AVM.frameSet s.frame desc.sIdx iFinal) desc.sVal vFinal) s'.frame := by
  let _ := hlim32; intro n; induction n with
  | zero =>
    intro s _ _ _ hlt hdiff
    have : (AVM.frameGet s.frame desc.sIdx).toNat < (AVM.frameGet s.frame desc.sLim).toNat := hlt
    omega
  | succ m ih =>
    intro s hpc hlen hlimB hlt hdiff
    have h1 := hc.iter s hpc hlen; unfold scanU64LoopMem64; simp only [hlt, ↓reduceIte]
    cases hld : AVM.memLoad s.mem 8 false
        (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
        0xffffffffffffffff with
    | none => simp only [hld] at h1 ⊢; exact h1
    | some w =>
      simp only [hld] at h1 ⊢
      by_cases hnz : (w &&& AVM.frameGet s.frame desc.sMask != 0) = true
      · simp only [hnz, ↓reduceIte] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1, hIdx1, hVal1, hLive1⟩ := h1
        refine ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
          by simp [AVM.frameSet, hlen], hlen1, hc.foundLiveSz, fun u huLt huLive => ?_⟩
        by_cases huV : u = desc.sVal.toNat
        · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
            frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
        · by_cases huI : u = desc.sIdx.toNat
          · rw [list_getD_eq_frameGet _ desc.sIdx huI, list_getD_eq_frameGet _ desc.sIdx huI,
              frameGet_set_ne _ hc.sIdxNeVal,
              frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1]
          · rw [frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
            exact (hLive1 u huLt huV huLive).symm
      · have hnzF : (w &&& AVM.frameGet s.frame desc.sMask != 0) = false :=
          Bool.eq_false_iff.mpr hnz
        simp only [hnzF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hIdx1, hVal1, hLim1, hBase1, hMask1, hLive1⟩ := h1
        obtain ⟨hstepEq, hinc⟩ := stepScanIdx_eq_add1 (scanIdxNoWrap_of_lt hlimB hlt)
        rw [hstepEq] at hpc1 hIdx1 ⊢
        cases m with
        | zero =>
          have hnot : ¬ (AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim) := by
            intro h; have : (AVM.frameGet s.frame desc.sIdx + 1).toNat <
              (AVM.frameGet s.frame desc.sLim).toNat := h; omega
          simp only [hnot, ↓reduceIte] at hpc1
          simp only [scanU64LoopMem64, Bool.false_eq_true, ↓reduceIte]
          refine ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
            by simp [AVM.frameSet, hlen], hlen1, hc.exitLiveSz, fun u huLt huLive => ?_⟩
          by_cases huV : u = desc.sVal.toNat
          · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
              frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
          · by_cases huI : u = desc.sIdx.toNat
            · rw [list_getD_eq_frameGet _ desc.sIdx huI, list_getD_eq_frameGet _ desc.sIdx huI,
                frameGet_set_ne _ hc.sIdxNeVal,
                frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1]
            · rw [frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
              exact (hLive1 u huLt huI huV (Or.inr huLive)).symm
        | succ m' =>
          have hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim := by
            show (AVM.frameGet s.frame desc.sIdx + 1).toNat <
              (AVM.frameGet s.frame desc.sLim).toNat; omega
          simp only [hlt1, ↓reduceIte] at hpc1
          have hih := ih s1 hpc1 hlen1 (fun h32 => hLim1.symm ▸ hlimB h32)
            (by rw [hIdx1, hLim1]; exact hlt1) (by rw [hLim1, hIdx1, hinc]; omega)
          rw [hBase1, hMask1, hLim1, hmem1, hIdx1] at hih
          cases hloop : scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
              (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem (m' + 1)
              (AVM.frameGet s.frame desc.sIdx + 1) with
          | none =>
            simp only [hloop] at hih ⊢
            obtain ⟨k2, hk2⟩ := hih
            refine ⟨k1 + k2, fun r => ?_⟩
            rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]; exact hk2 r
          | some p2 =>
            obtain ⟨found, iFinal, vFinal⟩ := p2
            simp only [hloop] at hih ⊢
            obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := hih
            refine ⟨k1 + k2, s', by omega, fun r => ?_, hpc2, hmem2,
              hstk2.trans hstk1, hrc2.trans hrc1,
              by simp [AVM.frameSet, hlen], hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
            · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
            · have h2u := hag2.2.2.2 u huLt huLive
              by_cases huV : u = desc.sVal.toNat
              · rw [← h2u, list_getD_eq_frameGet _ desc.sVal huV,
                  list_getD_eq_frameGet _ desc.sVal huV,
                  frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]),
                  frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sValLt])]
              · by_cases huI : u = desc.sIdx.toNat
                · rw [← h2u, list_getD_eq_frameGet _ desc.sIdx huI,
                    list_getD_eq_frameGet _ desc.sIdx huI,
                    frameGet_set_ne _ hc.sIdxNeVal, frameGet_set_ne _ hc.sIdxNeVal,
                    frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt),
                    frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sIdxLt)]
                · rw [← h2u, frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI,
                    frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
                  have hOr : (liveIn.getD desc.foundOff #[]).getD u false = true ∨
                      (liveIn.getD desc.exitOff #[]).getD u false = true := by
                    cases found
                    · exact Or.inr huLive
                    · exact Or.inl huLive
                  exact (hLive1 u huLt huI huV hOr).symm

/-- End-to-end bytecode soundness for `scanU64AndNz` (`checkScanU64AndNzAt_sound`, `<= std3`). -/
public theorem checkScanU64AndNzAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU64AndNzDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU64AndNzAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hnw : scanIdxNoWrap desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim)) :
    (execScanU64AVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execScanU64AVM desc fn.entry.toNat s = some sExec →
      ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        sExec.pc = fn.entry.toNat + exitOff ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice_scan hwf hfn
  have hc := checkScanU64AndNzAt_contract hcode hchk
  have hlimB : desc.idx32 = true → AVM.frameGet s.frame desc.sLim ≤ 0xffffffff := by
    intro h32; unfold scanIdxNoWrap at hnw; simp only [h32, ↓reduceIte] at hnw; exact hnw.2
  have h1 := hc.iter s hpc hlen
  unfold execScanU64AVM
  cases hld : AVM.memLoad s.mem 8 false
      (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
      0xffffffffffffffff with
  | none =>
    simp only [hld] at h1 ⊢
    exact ⟨fun _ => h1, fun _ h => by cases h⟩
  | some w0 =>
    simp only [hld] at h1 ⊢
    by_cases hnz : (w0 &&& AVM.frameGet s.frame desc.sMask != 0) = true
    · simp only [hnz, ↓reduceIte, Option.some.injEq] at h1 ⊢
      obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1, _, hVal1, hLive1⟩ := h1
      refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
      subst hsEq
      refine ⟨k1, s1, desc.foundOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
        by simp [AVM.frameSet, hlen], hlen1, hc.foundLiveSz, fun u huLt huLive => ?_⟩
      by_cases huV : u = desc.sVal.toNat
      · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
          frameGet_frameSet_self _ (by rw [hlen]; exact hc.sValLt), hVal1]
      · rw [frameSet_getD_ne _ _ _ huV]; exact (hLive1 u huLt huV huLive).symm
    · have hnzF : (w0 &&& AVM.frameGet s.frame desc.sMask != 0) = false :=
        Bool.eq_false_iff.mpr hnz
      simp only [hnzF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
        hIdx1, hVal1, hLim1, hBase1, hMask1, hLive1⟩ := h1
      obtain ⟨hstepEq, _⟩ := stepScanIdx_eq_add1 hnw
      rw [hstepEq] at hpc1 hIdx1 ⊢
      by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · simp only [hlt1, ↓reduceIte] at hpc1 ⊢
        have htail := scanU64_tail_equiv hc (fun _ _ _ => trivial)
          ((AVM.frameGet s1.frame desc.sLim).toNat - (AVM.frameGet s1.frame desc.sIdx).toNat)
          s1 hpc1 hlen1 (fun h32 => hLim1.symm ▸ hlimB h32)
          (by rw [hIdx1, hLim1]; exact hlt1) rfl
        rw [hBase1, hMask1, hLim1, hmem1, hIdx1] at htail
        cases hloop : scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
            (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem
            ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
            (AVM.frameGet s.frame desc.sIdx + 1) with
        | none =>
          simp only [hloop] at htail ⊢
          refine ⟨fun _ => ?_, fun _ h => by cases h⟩
          obtain ⟨k2, hk2⟩ := htail
          refine ⟨k1 + k2, fun r => ?_⟩
          rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]; exact hk2 r
        | some p2 =>
          obtain ⟨found, iFinal, vFinal⟩ := p2
          simp only [hloop, Option.some.injEq] at htail ⊢
          refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
          subst hsEq
          obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := htail
          refine ⟨k1 + k2, s', if found then desc.foundOff else desc.exitOff,
            by omega, fun r => ?_, rfl, hpc2, hmem2,
            hstk2.trans hstk1, hrc2.trans hrc1,
            by simp [AVM.frameSet, hlen], hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
          · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
          · have h2u := hag2.2.2.2 u huLt huLive
            by_cases huV : u = desc.sVal.toNat
            · rw [← h2u, list_getD_eq_frameGet _ desc.sVal huV,
                list_getD_eq_frameGet _ desc.sVal huV,
                frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]),
                frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sValLt])]
            · by_cases huI : u = desc.sIdx.toNat
              · rw [← h2u, list_getD_eq_frameGet _ desc.sIdx huI,
                  list_getD_eq_frameGet _ desc.sIdx huI,
                  frameGet_set_ne _ hc.sIdxNeVal, frameGet_set_ne _ hc.sIdxNeVal,
                  frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt),
                  frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sIdxLt)]
              · rw [← h2u, frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI,
                  frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
                have hOr : (liveIn.getD desc.foundOff #[]).getD u false = true ∨
                    (liveIn.getD desc.exitOff #[]).getD u false = true := by
                  cases found
                  · exact Or.inr huLive
                  · exact Or.inl huLive
                exact (hLive1 u huLt huI huV hOr).symm
      · simp only [hlt1, ↓reduceIte, Option.some.injEq] at hpc1 ⊢
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
        subst hsEq
        refine ⟨k1, s1, desc.exitOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
          by simp [AVM.frameSet, hlen], hlen1, hc.exitLiveSz, fun u huLt huLive => ?_⟩
        by_cases huV : u = desc.sVal.toNat
        · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
            frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sValLt]), hVal1]
        · by_cases huI : u = desc.sIdx.toNat
          · rw [list_getD_eq_frameGet _ desc.sIdx huI, list_getD_eq_frameGet _ desc.sIdx huI,
              frameGet_set_ne _ hc.sIdxNeVal,
              frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1]
          · rw [frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
            exact (hLive1 u huLt huI huV (Or.inr huLive)).symm

public theorem scanU64_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU64AndNzDesc}
    {s sExec : AVM.State} {mem : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU64AndNzAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem)
    (hexec : execScanU64AVM desc fn.entry.toNat s = some sExec)
    (hbds : checkScanU64Bounds desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) (AVM.frameGet s.frame desc.sBase) mem = true) :
    ∃ k s' exitOff, 0 < k ∧
      (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      execScanU64Frame desc s.frame mem = some (exitOff, sExec.frame) ∧
      s'.pc = fn.entry.toNat + exitOff ∧ s'.mem = s.mem ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame := by
  have hnw : scanIdxNoWrap desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) := by
    by_cases hsz : mem.size < USize.size
    · simp only [checkScanU64Bounds, hsz, ↓reduceDIte, Bool.and_eq_true] at hbds
      exact (scanIdxNoWrapB_iff ..).mp hbds.1.1
    · simp [checkScanU64Bounds, hsz] at hbds
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice_scan hwf hfn
  have hIdxLt : desc.sIdx.toNat < s.frame.length := by
    rw [hlen]; exact (checkScanU64AndNzAt_contract hcode hchk).sIdxLt
  obtain ⟨k, s', exitOff, hkPos, hrun, hpcE, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkScanU64AndNzAt_sound hwf hfn hslice hchk hpc hlen hnw).2 sExec hexec
  obtain ⟨nextOff, hfr, hpcF⟩ := execScanU64Frame_refines_AVM href hIdxLt hexec hbds
  have hoffEq : nextOff = exitOff := by omega
  subst hoffEq
  obtain ⟨_, _, _, _, _, hmemE, hstkE, hrcE, _⟩ := scanU64AndNz_refines_execAVM href hexec hbds
  exact ⟨k, s', nextOff, hkPos, hrun, hfr, hpc'.trans hpcE, hmem'.trans hmemE,
    hstk'.trans hstkE, hrc'.trans hrcE, hag⟩


/-! ## 4. Bytecode Soundness for `scanU8SkipWs` (`checkScanU8WsAt_sound`) -/


private theorem sk_usize_four : (4 : USize).toNat = 4 := by
  have := USize.le_size; change (USize.ofNat 4).toNat = 4
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]

private theorem sk_usize_rem_sub1 {rem : USize} (h0 : ¬ (rem == 0) = true) :
    0 < rem.toNat ∧ (rem - 1).toNat = rem.toNat - 1 := by
  have hpos : 0 < rem.toNat := Nat.pos_of_ne_zero fun hz => h0 (by
    rw [beq_iff_eq, ← @USize.ofNat_toNat rem, hz]; rfl)
  have h1 : (1 : USize).toNat = 1 := by
    have := USize.le_size; change (USize.ofNat 1).toNat = 1
    rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hpos, by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, h1]; exact hpos), h1]⟩

public theorem indWatchCopyLoop_getElem_outside (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfitD : dstOff.toNat + rem.toNat * 4 ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * 4 ≤ mem.size) (k : Nat)
    (hk1 : k < (indWatchCopyLoop dstOff srcOff rem mem hsz hfitD hfitS).size)
    (hk2 : k < mem.size) (hout : k < dstOff.toNat ∨ dstOff.toNat + rem.toNat * 4 ≤ k) :
    (indWatchCopyLoop dstOff srcOff rem mem hsz hfitD hfitS)[k]'hk1 = mem[k]'hk2 := by
  unfold indWatchCopyLoop at hk1 ⊢
  by_cases h0 : (rem == 0) = true
  · simp only [dite_eq_left h0]
  · simp only [dite_eq_right h0] at hk1 ⊢
    have ⟨hpos, hsub⟩ := sk_usize_rem_sub1 h0
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have haddD : (dstOff + 4).toNat = dstOff.toNat + 4 := by
      rw [USize.toNat_add, sk_usize_four, Nat.mod_eq_of_lt (by omega)]
    have haddS : (srcOff + 4).toNat = srcOff.toNat + 4 := by
      rw [USize.toNat_add, sk_usize_four, Nat.mod_eq_of_lt (by omega)]
    let mem1 := st4 mem dstOff (ld4 mem srcOff (by omega) hsz) (by omega) hsz
    have hms : mem1.size = mem.size := by unfold mem1 st4; exact ByteArray.size_usetUInt32LE ..
    have hrec := indWatchCopyLoop_getElem_outside (dstOff + 4) (srcOff + 4) (rem - 1) mem1
      (hms ▸ hsz) (by rw [haddD, hsub, hms]; omega) (by rw [haddS, hsub, hms]; omega)
      k hk1 (hms ▸ hk2) (by rw [haddD, hsub]; omega)
    have hst : mem1[k]'(hms ▸ hk2) = mem[k]'hk2 := by
      unfold mem1 st4; rw [ByteArray.getElem_usetUInt32LE]
      split
      · omega
      · rfl
    exact hrec.trans hst
termination_by rem.toNat
decreasing_by have := sk_usize_rem_sub1 h0; omega

public theorem indWatchDisj_outside {memSize : Nat} {wstk q0 endV a : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize)
    (hqe : q0 ≤ endV) (ha1 : indAddr1Ok memSize.toUInt64 a = true)
    (hdisj : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0) :
    a.toUSize.toNat < (indU32Addr wstk q0).toUSize.toNat ∨
    (indU32Addr wstk q0).toUSize.toNat + (endV - q0).toNat * 4 ≤ a.toUSize.toNat := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : memSize < 2 ^ System.Platform.numBits := hsz; have hqeN : q0.toNat ≤ endV.toNat := hqe
  have haLt : a.toNat < memSize := by
    have hszN : memSize.toUInt64.toNat = memSize := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have haU : a < memSize.toUInt64 := by simpa [indAddr1Ok] using ha1
    have : a.toNat < memSize.toUInt64.toNat := haU; omega
  have haU : a.toUSize.toNat = a.toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by omega)
  have hqShl : (q0 <<< 2).toNat = q0.toNat * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hwLoN : (indU32Addr wstk q0).toNat = wstk.toNat + q0.toNat * 4 := by
    unfold indU32Addr; rw [UInt64.toNat_add, hqShl]; exact Nat.mod_eq_of_lt (by omega)
  have hwLoU : (indU32Addr wstk q0).toUSize.toNat = wstk.toNat + q0.toNat * 4 := by
    rw [UInt64.toNat_toUSize, hwLoN]; exact Nat.mod_eq_of_lt (by omega)
  have hsubE : (endV - q0).toNat = endV.toNat - q0.toNat := UInt64.toNat_sub_of_le _ _ hqe
  have hwLenN : ((endV - q0) <<< 2).toNat = (endV.toNat - q0.toNat) * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq, hsubE]
    exact Nat.mod_eq_of_lt (by omega)
  rw [haU, hwLoU, hsubE]
  by_cases hlt : a.toNat < wstk.toNat + q0.toNat * 4
  · exact Or.inl hlt
  · right
    have hle : indU32Addr wstk q0 ≤ a := UInt64.le_iff_toNat_le.mpr (by rw [hwLoN]; omega)
    have hdiff : (a - indU32Addr wstk q0).toNat = a.toNat - (wstk.toNat + q0.toNat * 4) := by
      rw [UInt64.toNat_sub_of_le _ _ hle, hwLoN]
    have hdN : ((endV - q0) <<< 2).toNat ≤ (a - indU32Addr wstk q0).toNat := hdisj
    rw [hwLenN, hdiff] at hdN; omega

public theorem indWatchU32Off {memSize : Nat} {wstk endV x : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize) (hx : x ≤ endV) :
    (indU32Addr wstk x).toUSize.toNat = wstk.toNat + x.toNat * 4 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : memSize < 2 ^ System.Platform.numBits := hsz; have hxN : x.toNat ≤ endV.toNat := hx
  have hsh : (x <<< 2).toNat = x.toNat * 4 := by
    rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd : (indU32Addr wstk x).toNat = wstk.toNat + x.toNat * 4 := by
    unfold indU32Addr; rw [UInt64.toNat_add, hsh]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_toUSize, hadd]; exact Nat.mod_eq_of_lt (by omega)

public theorem indWatchStoreKl_getElem_outside {wstk q0 endV w0In crefIn : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < endV) (hq1 : q0 + 1 < endV)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size)
    (k : Nat) (hk : k < mem.size)
    (hout : k < wstk.toNat + q0.toNat * 4 ∨ wstk.toNat + (q0.toNat + 2) * 4 ≤ k) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
    m2.1[k]'(m2.2.symm ▸ hk) = mem[k]'hk := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hq0N : q0.toNat < endV.toNat := hq0
  have hq1N : (q0 + 1).toNat = q0.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hu0 := indWatchU32Off hsz hfit (UInt64.le_of_lt hq0)
  have hu1 := indWatchU32Off hsz hfit (UInt64.le_of_lt hq1)
  dsimp only [indWatchStoreKl, st4]
  rw [ByteArray.getElem_usetUInt32LE]
  split
  · exfalso; rw [hu1, hq1N] at *; omega
  · rw [ByteArray.getElem_usetUInt32LE]
    split
    · exfalso; rw [hu0] at *; omega
    · rfl

public theorem indWatchStoreKl_ld4_ge {wstk q0 endV w0In crefIn idx : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < endV) (hq1 : q0 + 1 < endV) (hge : q0.toNat + 2 ≤ idx.toNat) (hlt : idx < endV)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
    ld4 m2.1 (indU32Addr wstk idx).toUSize
      (m2.2.symm ▸ indWatchAddr4_ok hfit hsz hlt) (m2.2.symm ▸ hsz) =
      ld4 mem (indU32Addr wstk idx).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz := by
  have hiU := indWatchU32Off hsz hfit (UInt64.le_of_lt hlt)
  have hltN : idx.toNat < endV.toNat := hlt
  dsimp only; unfold ld4; congr 1
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
  have hb : ∀ (j : Nat) (_ : j < 4),
      (indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1).1[
          (indU32Addr wstk idx).toUSize.toNat + j]'(by
        rw [(indWatchStoreKl ..).2, hiU]; omega) =
      mem[(indU32Addr wstk idx).toUSize.toNat + j]'(by rw [hiU]; omega) := fun j hj =>
    indWatchStoreKl_getElem_outside hsz hfit hq0 hq1 h0 h1 _ (by rw [hiU]; omega)
      (Or.inr (by rw [hiU]; omega))
  have hb0 := hb 0 (by decide); simp only [Nat.add_zero] at hb0
  rw [hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

public theorem indWatchStoreKl_ld1_disj {wstk q0 endV w0In crefIn a : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < endV) (hq1 : q0 + 1 < endV) (hq2 : q0.toNat + 2 ≤ endV.toNat)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size)
    (ha1 : indAddr1Ok mem.size.toUInt64 a = true)
    (hdj : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0) :
    let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
    ld1 m2.1 a.toUSize (m2.2.symm ▸ indAddr1Ok_lt hsz ha1) =
      ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) ∧
    ((endV - (q0 + 2)) <<< 2) ≤ a - indU32Addr wstk (q0 + 2) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
  have hout := indWatchDisj_outside hsz hfit (UInt64.le_of_lt hq0) ha1 hdj
  have hu0 := indWatchU32Off hsz hfit (UInt64.le_of_lt hq0)
  have hq2N : (q0 + 2).toNat = q0.toNat + 2 := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hq2E : q0 + 2 ≤ endV := UInt64.le_iff_toNat_le.mpr (by omega)
  have haLt : a.toNat < mem.size := by
    have h1' : a < mem.size.toUInt64 := by unfold indAddr1Ok at ha1; exact decide_eq_true_eq.mp ha1
    have hms : mem.size.toUInt64.toNat = mem.size := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have : a.toNat < mem.size.toUInt64.toNat := h1'; omega
  have haU : a.toUSize.toNat = a.toNat := by
    rw [UInt64.toNat_toUSize]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · unfold ld1; congr 1
    exact indWatchStoreKl_getElem_outside hsz hfit hq0 hq1 h0 h1 _ (indAddr1Ok_lt hsz ha1)
      (by have hsubE : (endV - q0).toNat = endV.toNat - q0.toNat :=
            UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hq0)
          rw [hu0, hsubE] at hout; rcases hout with h | h; exact Or.inl h; exact Or.inr (by omega))
  · have hwLo2 : (indU32Addr wstk (q0 + 2)).toNat = wstk.toNat + (q0.toNat + 2) * 4 := by
      unfold indU32Addr
      have hsh : ((q0 + 2) <<< 2).toNat = (q0.toNat + 2) * 4 := by
        rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, hq2N,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_add, hsh]; exact Nat.mod_eq_of_lt (by omega)
    have hlen2 : ((endV - (q0 + 2)) <<< 2).toNat = (endV.toNat - (q0.toNat + 2)) * 4 := by
      have hsub : (endV - (q0 + 2)).toNat = endV.toNat - (q0.toNat + 2) := by
        rw [UInt64.toNat_sub_of_le _ _ hq2E, hq2N]
      rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, hsub,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.le_iff_toNat_le, hlen2]
    have hsubE : (endV - q0).toNat = endV.toNat - q0.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hq0)
    rw [hu0, haU, hsubE] at hout
    rcases hout with hltA | hgeA
    · have hsubA : (a - indU32Addr wstk (q0 + 2)).toNat =
          2 ^ 64 - (wstk.toNat + (q0.toNat + 2) * 4) + a.toNat := by
        rw [UInt64.toNat_sub, hwLo2]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsubA]; omega
    · have hsubA : (a - indU32Addr wstk (q0 + 2)).toNat =
          a.toNat - (wstk.toNat + (q0.toNat + 2) * 4) := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hwLo2]; omega)), hwLo2]
      rw [hsubA]; omega

public theorem indWatchSkipScanFast_mem2_eq
    {wstk vals q0 p0 endV binMask litMask w0In crefIn : UInt64}
    {mem : ByteArray} (hsz : mem.size < USize.size) (hszEq : mem.usize.toUInt64 = mem.size.toUInt64)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hq0 : q0 < p0) (hq1 : q0 + 1 < p0) (hpE : p0 ≤ endV)
    (h0 : (indU32Addr wstk q0).toUSize.toNat + 3 < mem.size)
    (h1 : (indU32Addr wstk (q0 + 1)).toUSize.toNat + 3 < mem.size) :
    ∀ (k : Nat) (p : UInt64) (_ : p0 ≤ p) (_ : endV.toNat - p.toNat ≤ k),
      let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
      let pF := indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit p
      pF ≠ 0xffffffffffffffff →
      pF = indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2) endV
        binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
        (ind_usize_toUInt64 (m2.2.symm ▸ hsz)) (m2.2.symm ▸ hfit) p ∧
      (∀ (hltF : pF < endV),
        let wF := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
        ((wF &&& binMask) != 0) = true →
        ((endV - q0) <<< 2) ≤ (vals + (wF &&& litMask)) - indU32Addr wstk q0) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hklB := indWatchKl_bounds hsz hfit hq0 hq1 hpE
  have hq0N : q0.toNat < p0.toNat := hq0
  have hq1N : (q0 + 1).toNat < p0.toNat := hq1
  have hpEN : p0.toNat ≤ endV.toNat := hpE
  have hq2LeP0 : q0.toNat + 2 ≤ p0.toNat := by
    have : (q0 + 1).toNat = q0.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    omega
  let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz h0 h1
  have hm2SzU : m2.1.usize.toUInt64 = mem.usize.toUInt64 := by
    simp [ByteArray.usize, m2.2]
  intro k
  induction k with
  | zero =>
    intro p hp0 hk; dsimp only; intro hne
    have hnotLt : ¬ p < endV := fun h => by have : p.toNat < endV.toNat := h; omega
    have hl : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit p = p := by
      conv => lhs; unfold indWatchSkipScanFast; simp only [hnotLt, ↓reduceDIte]
    have hr : indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2)
        endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
        (ind_usize_toUInt64 (m2.2.symm ▸ hsz)) (m2.2.symm ▸ hfit) p = p := by
      conv => lhs; unfold indWatchSkipScanFast; simp only [hnotLt, ↓reduceDIte]
    exact ⟨hl.trans hr.symm, fun hltF => absurd (hl ▸ hltF) hnotLt⟩
  | succ k ih =>
    intro p hp0 hk; dsimp only; intro hne
    by_cases hlt : p < endV
    · have hltN : p.toNat < endV.toNat := hlt
      have hp0N : p0.toNat ≤ p.toNat := hp0
      have hwEq : ld4 m2.1 (indU32Addr wstk p).toUSize (m2.2.symm ▸ indWatchAddr4_ok hfit hsz hlt)
          (m2.2.symm ▸ hsz) =
          ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz :=
        indWatchStoreKl_ld4_ge hsz hfit hklB.1 hklB.2.1 (by omega) hlt h0 h1
      have hUnfL : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
          binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit p =
          (if (ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz &&&
              binMask) != 0 then
            if h1' : indAddr1Ok mem.usize.toUInt64 (vals + (ld4 mem (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok hfit hsz hlt) hsz &&& litMask)) &&
                (!true || ((endV - q0) <<< 2) ≤ (vals + (ld4 mem (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok hfit hsz hlt) hsz &&& litMask)) - indU32Addr wstk q0) then
              if ld1 mem (vals + (ld4 mem (indU32Addr wstk p).toUSize
                  (indWatchAddr4_ok hfit hsz hlt) hsz &&& litMask)).toUSize
                  (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1').1)) - 1 < 0x7f then
                indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
                  binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit (p + 1)
              else p
            else 0xffffffffffffffff
          else if hlt1 : p + 1 < endV then
            if h1' : indAddr1Ok mem.usize.toUInt64 (vals + ld4 mem (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok hfit hsz hlt) hsz) &&
                (!true || ((endV - q0) <<< 2) ≤ (vals + ld4 mem (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok hfit hsz hlt) hsz) - indU32Addr wstk q0) then
              if ld1 mem (vals + ld4 mem (indU32Addr wstk p).toUSize
                  (indWatchAddr4_ok hfit hsz hlt) hsz).toUSize
                  (indAddr1Ok_lt hsz (hszEq ▸ (Bool.and_eq_true .. |>.mp h1').1)) - 1 < 0x7f then
                indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
                  binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit (p + 2)
              else p
            else 0xffffffffffffffff
          else 0xffffffffffffffff) := by
        conv => lhs; unfold indWatchSkipScanFast; simp only [hlt, ↓reduceDIte]
      have hszEq2 : m2.1.usize.toUInt64 = m2.1.size.toUInt64 := ind_usize_toUInt64 (m2.2.symm ▸ hsz)
      have hUnfR : indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2))
          ((endV - (q0 + 2)) <<< 2)
          endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
          hszEq2 (m2.2.symm ▸ hfit) p =
          (if (ld4 m2.1 (indU32Addr wstk p).toUSize
              (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz) &&&
              binMask) != 0 then
            if h1' : indAddr1Ok m2.1.usize.toUInt64 (vals + (ld4 m2.1 (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz) &&&
                litMask)) &&
                (!(q0 + 2 < p0) || ((endV - (q0 + 2)) <<< 2) ≤ (vals +
                  (ld4 m2.1 (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz) &&&
                litMask)) - indU32Addr wstk (q0 + 2)) then
              if ld1 m2.1 (vals + (ld4 m2.1 (indU32Addr wstk p).toUSize
                  (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz) &&&
                  litMask)).toUSize
                  (indAddr1Ok_lt (m2.2.symm ▸ hsz)
                    (hszEq2 ▸ (Bool.and_eq_true .. |>.mp h1').1)) - 1 < 0x7f then
                indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2)
                  endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
                  hszEq2 (m2.2.symm ▸ hfit) (p + 1)
              else p
            else 0xffffffffffffffff
          else if hlt1 : p + 1 < endV then
            if h1' : indAddr1Ok m2.1.usize.toUInt64 (vals + ld4 m2.1 (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz)) &&
                (!(q0 + 2 < p0) || ((endV - (q0 + 2)) <<< 2) ≤ (vals +
                  ld4 m2.1 (indU32Addr wstk p).toUSize
                (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt) (m2.2.symm ▸ hsz)) -
                indU32Addr wstk (q0 + 2)) then
              if ld1 m2.1 (vals + ld4 m2.1 (indU32Addr wstk p).toUSize
                  (indWatchAddr4_ok (m2.2.symm ▸ hfit) (m2.2.symm ▸ hsz) hlt)
                  (m2.2.symm ▸ hsz)).toUSize
                  (indAddr1Ok_lt (m2.2.symm ▸ hsz)
                    (hszEq2 ▸ (Bool.and_eq_true .. |>.mp h1').1)) - 1 < 0x7f then
                indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2)
                  endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
                  hszEq2 (m2.2.symm ▸ hfit) (p + 2)
              else p
            else 0xffffffffffffffff
          else 0xffffffffffffffff) := by
        conv => lhs; unfold indWatchSkipScanFast; simp only [hlt, ↓reduceDIte]
      rw [hwEq] at hUnfR
      let w0 := ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hlt) hsz
      by_cases hbin : ((w0 &&& binMask) != 0) = true
      · rw [ite_eq_left hbin] at hUnfL hUnfR
        let a := vals + (w0 &&& litMask)
        by_cases h1L : (indAddr1Ok mem.usize.toUInt64 a &&
            (!true || ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0)) = true
        · rw [dite_eq_left h1L] at hUnfL
          have h1P := Bool.and_eq_true .. |>.mp h1L
          have ha1 : indAddr1Ok mem.size.toUInt64 a = true := hszEq ▸ h1P.1
          have hdj : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0 := by simpa using h1P.2
          have ⟨hld1Eq, hdj2⟩ := indWatchStoreKl_ld1_disj (w0In := w0In) (crefIn := crefIn)
            hsz hfit hklB.1 hklB.2.1 (by omega) h0 h1 ha1 hdj
          have h1R : (indAddr1Ok m2.1.usize.toUInt64 a &&
              (!(q0 + 2 < p0) ||
                ((endV - (q0 + 2)) <<< 2) ≤ a - indU32Addr wstk (q0 + 2))) = true := by
            rw [hm2SzU]; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨h1P.1, Or.inr hdj2⟩
          rw [dite_eq_left h1R] at hUnfR
          have hbvEq : ld1 m2.1 a.toUSize
              (indAddr1Ok_lt (m2.2.symm ▸ hsz) (hszEq2 ▸ (Bool.and_eq_true .. |>.mp h1R).1)) =
              ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) := hld1Eq
          rw [hbvEq] at hUnfR
          by_cases hsat : ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) - 1 < 0x7f
          · rw [ite_eq_left hsat] at hUnfL hUnfR
            have hp1N : (p + 1).toNat = p.toNat + 1 := by
              rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
              exact Nat.mod_eq_of_lt (by omega)
            have hrec := ih (p + 1) (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega) (hUnfL ▸ hne)
            rw [hUnfL, hUnfR]; exact hrec
          · rw [ite_eq_right hsat] at hUnfL hUnfR
            rw [hUnfL, hUnfR]; exact ⟨rfl, fun _ _ => hdj⟩
        · rw [dite_eq_right h1L] at hUnfL; exact absurd hUnfL hne
      · rw [ite_eq_right hbin] at hUnfL hUnfR
        by_cases hlt1 : p + 1 < endV
        · rw [dite_eq_left hlt1] at hUnfL hUnfR
          let a := vals + w0
          by_cases h1L : (indAddr1Ok mem.usize.toUInt64 a &&
              (!true || ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0)) = true
          · rw [dite_eq_left h1L] at hUnfL
            have h1P := Bool.and_eq_true .. |>.mp h1L
            have ha1 : indAddr1Ok mem.size.toUInt64 a = true := hszEq ▸ h1P.1
            have hdj : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0 := by simpa using h1P.2
            have ⟨hld1Eq, hdj2⟩ := indWatchStoreKl_ld1_disj (w0In := w0In) (crefIn := crefIn)
              hsz hfit hklB.1 hklB.2.1 (by omega) h0 h1 ha1 hdj
            have h1R : (indAddr1Ok m2.1.usize.toUInt64 a &&
                (!(q0 + 2 < p0) ||
                  ((endV - (q0 + 2)) <<< 2) ≤ a - indU32Addr wstk (q0 + 2))) = true := by
              rw [hm2SzU]; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              exact ⟨h1P.1, Or.inr hdj2⟩
            rw [dite_eq_left h1R] at hUnfR
            have hlvEq : ld1 m2.1 a.toUSize
                (indAddr1Ok_lt (m2.2.symm ▸ hsz) (hszEq2 ▸ (Bool.and_eq_true .. |>.mp h1R).1)) =
                ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) := hld1Eq
            rw [hlvEq] at hUnfR
            by_cases hsat : ld1 mem a.toUSize (indAddr1Ok_lt hsz ha1) - 1 < 0x7f
            · rw [ite_eq_left hsat] at hUnfL hUnfR
              have hp2N : (p + 2).toNat = p.toNat + 2 := by
                rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              have hrec := ih (p + 2) (UInt64.le_iff_toNat_le.mpr (by omega))
                (by omega) (hUnfL ▸ hne)
              rw [hUnfL, hUnfR]; exact hrec
            · rw [ite_eq_right hsat] at hUnfL hUnfR
              rw [hUnfL, hUnfR]; exact ⟨rfl, fun _ h => absurd h hbin⟩
          · rw [dite_eq_right h1L] at hUnfL; exact absurd hUnfL hne
        · rw [dite_eq_right hlt1] at hUnfL; exact absurd hUnfL hne
    · have hl : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
          binMask litMask mem.usize.toUInt64 true mem hsz hszEq hfit p = p := by
        conv => lhs; unfold indWatchSkipScanFast; simp only [hlt, ↓reduceDIte]
      have hr : indWatchSkipScanFast wstk vals (indU32Addr wstk (q0 + 2)) ((endV - (q0 + 2)) <<< 2)
          endV binMask litMask m2.1.usize.toUInt64 (q0 + 2 < p0) m2.1 (m2.2.symm ▸ hsz)
          (ind_usize_toUInt64 (m2.2.symm ▸ hsz)) (m2.2.symm ▸ hfit) p = p := by
        conv => lhs; unfold indWatchSkipScanFast; simp only [hlt, ↓reduceDIte]
      exact ⟨hl.trans hr.symm, fun hltF => absurd (hl ▸ hltF) hlt⟩



public theorem indSlotNotIn_getElem {s : Slot} {xs : List Slot}
    (h : indSlotNotIn s xs = true) {j : Nat} (hj : j < xs.length) : s ≠ xs[j] := by
  induction xs generalizing j with
  | nil => cases hj
  | cons y ys ih =>
    simp only [indSlotNotIn, List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    cases j with
    | zero => exact h.1.symm
    | succ j' => exact ih (by simpa [indSlotNotIn] using h.2) (Nat.lt_of_succ_lt_succ hj)

public theorem indSlotsAllDistinct_ne {xs : List Slot} (h : indSlotsAllDistinct xs = true)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) : xs[i] ≠ xs[j] := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons y ys ih =>
    unfold indSlotsAllDistinct at h; have hP := Bool.and_eq_true .. |>.mp h
    cases i with
    | zero => cases j with
      | zero => exact absurd rfl hne
      | succ j' => exact indSlotNotIn_getElem hP.1 (Nat.lt_of_succ_lt_succ hj)
    | succ i' => cases j with
      | zero => exact (indSlotNotIn_getElem hP.1 (Nat.lt_of_succ_lt_succ hi)).symm
      | succ j' => exact ih hP.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

public theorem indWatchPQ_step {memSize : Nat} {wstk q0 p0 p q endV : UInt64}
    (hsz : memSize < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSize)
    (hqp0 : q0 ≤ p0) (hp0 : p0 ≤ p) (hlt : p < endV) (hqEq : q = q0 + (p - p0)) :
    (p + 1).toNat = p.toNat + 1 ∧ q < endV ∧ p0 ≤ p + 1 ∧ p + 1 ≤ endV ∧
      q + 1 = q0 + (p + 1 - p0) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have : q0.toNat ≤ p0.toNat := hqp0
  have : p0.toNat ≤ p.toNat := hp0; have : p.toNat < endV.toNat := hlt
  have hp1 : (p + 1).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hsub0 : (p - p0).toNat = p.toNat - p0.toNat := UInt64.toNat_sub_of_le _ _ hp0
  have hqN : q.toNat = q0.toNat + (p.toNat - p0.toNat) := by
    rw [hqEq, UInt64.toNat_add, hsub0]; exact Nat.mod_eq_of_lt (by omega)
  have hp01 : p0 ≤ p + 1 := UInt64.le_iff_toNat_le.mpr (by omega)
  have hsub1 : (p + 1 - p0).toNat = p.toNat + 1 - p0.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hp01, hp1]
  refine ⟨hp1, UInt64.lt_iff_toNat_lt.mpr (by omega), hp01, UInt64.le_iff_toNat_le.mpr (by omega),
    UInt64.toNat.inj ?_⟩
  rw [UInt64.toNat_add, hqN, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_add, hsub1, Nat.mod_eq_of_lt (by omega)]; omega

private theorem sk_shl0_u32_ld4 {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (ld4 mem off h hsz <<< (0 : UInt8).toUInt64) &&& 0xffffffff = ld4 mem off h hsz := by
  have h0 : (0 : UInt8).toUInt64 = 0 := rfl
  rw [h0, show ld4 mem off h hsz <<< (0 : UInt64) = ld4 mem off h hsz from by
    apply UInt64.toNat.inj; rw [UInt64.toNat_shiftLeft]
    simp [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]]
  unfold ld4; apply UInt64.toNat.inj
  have hlt : (mem.ugetUInt32LE off (by omega)).toNat < 2 ^ 32 := UInt32.toNat_lt _
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64]
  change _ &&& (2 ^ 32 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem sk_frameLiveAgree_of_getSlotD {ns : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hrow : row.size = ns.toNat)
    (hnsA : ns.toNat * 8 ≤ hiA.size) (hszA : hiA.size < USize.size)
    (hnsB : ns.toNat * 8 ≤ hiB.size) (hszB : hiB.size < USize.size)
    (hget : ∀ s : Slot, s.toNat < ns.toNat → row.getD s.toNat false = true →
      getSlotD hiA s = getSlotD hiB s) :
    FrameLiveAgree ns row hiA hiB :=
  ⟨hrow, hnsA, hszA, hnsB, hszB, fun s hs hlv hA hB hsA hsB => by
    have := hget s hs hlv
    rw [getSlotD_eq hA hsA, getSlotD_eq hB hsB] at this
    exact this.symm⟩

public theorem checkScanU32EqRot_loop {P : Prog} {fn : FnInfo}
    {liveIn : Array (Array Bool)} {st foundOff : Nat} {sIdx sLim sBase sTarget t0 : Slot}
    {idx32 postInc : Bool} {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + st)
    (hFndSz : (liveIn.getD foundOff #[]).size = fn.numSlots.toNat)
    (hExSz : (liveIn.getD (st + 4) #[]).size = fn.numSlots.toNat)
    (hIdxLt : sIdx.toNat < fn.numSlots.toNat) (hLimLt : sLim.toNat < fn.numSlots.toNat)
    (hBaseLt : sBase.toNat < fn.numSlots.toNat) (hTgtLt : sTarget.toNat < fn.numSlots.toNat)
    (ht0Fnd : (liveIn.getD foundOff #[]).getD t0.toNat false = false)
    (ht0Ex : (liveIn.getD (st + 4) #[]).getD t0.toNat false = false)
    (h1Iter : ∀ (pcC : USize) (hiC : ByteArray),
      hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
      scanIdxNoWrap idx32 (getSlotD hiC sIdx) (getSlotD hiC sLim) →
      ∀ (hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
        mem.size),
      let iC := getSlotD hiC sIdx
      let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
      ((vC == getSlotD hiC sTarget) = true →
        ∃ pcN hiN, pcN.toNat = fn.entry.toNat + foundOff ∧
          LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
          getSlotD hiN sIdx = (if postInc then iC + 1 else iC) ∧
          (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiN s = getSlotD hiC s)) ∧
      ((vC == getSlotD hiC sTarget) = false →
        ∃ pcN hiN, pcN.toNat = fn.entry.toNat + (if iC + 1 < getSlotD hiC sLim then st else st +
          4) ∧
          LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
          getSlotD hiN sIdx = iC + 1 ∧ getSlotD hiN sLim = getSlotD hiC sLim ∧
          getSlotD hiN sBase = getSlotD hiC sBase ∧ getSlotD hiN sTarget = getSlotD hiC sTarget ∧
          (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiN s = getSlotD hiC s)))
    (hexec : execScanU32ShlEqHi
      { sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sTarget,
        sh := 0, maskSh := 0xffffffff, idx32 := idx32, isRotated := true,
        headerOff := st, foundOff := foundOff, exitOff := st + 4, postInc := postInc }
      hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hOkIdx : sIdx.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hIdxLt
  have hOkLim : sLim.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hLimLt
  have hOkBase : sBase.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hBaseLt
  have hOkTgt : sTarget.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hTgtLt
  unfold execScanU32ShlEqHi execScanU32ShlEqStep at hexec
  dsimp only [ScanU32ShlEqDesc.isAndNz, ScanU32ShlEqDesc.isNeSent] at hexec
  have hnotAnd : (((0 : UInt8) &&& 0x80) != 0) = false := by decide
  have hnotNe : ((0 : UInt8) == 0x40) = false := by decide
  simp only [hOkIdx, hOkLim, hOkBase, hOkTgt, hnotAnd, hnotNe, Bool.false_eq_true, ↓reduceDIte,
    ↓reduceIte] at hexec
  cases hrun : scanU32ShlEq idx32 true 0 0xffffffff (Frame.get hi sIdx hOkIdx hhi)
      (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi)
      (Frame.get hi sTarget hOkTgt hhi) mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    obtain ⟨found, iFinal⟩ := res
    rw [hrun] at hexec; simp only [Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    unfold scanU32ShlEq at hrun
    split at hrun; rotate_left; cases hrun; rename_i hBdsChk
    simp only [↓reduceDIte] at hrun
    have hBdsParts : scanIdxNoWrapB idx32 (getSlotD hi sIdx) (getSlotD hi sLim) = true ∧
        scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)) =
          true ∧
        scanRange4OkU64 mem.size.toUInt64 (getSlotD hi sIdx + 1) (getSlotD hi sLim)
          (getSlotD hi sBase) = true := by
      simpa [checkScanU32ShlEqBounds, hsz, scanMemU64Size_eq_toUInt64 hsz,
        getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkBase hhi,
        Bool.and_eq_true, and_assoc] using hBdsChk
    have hnw0 := (scanIdxNoWrapB_iff ..).mp hBdsParts.1
    have hlim32 : idx32 = true → getSlotD hi sLim ≤ 0xffffffff := by
      intro h32; unfold scanIdxNoWrap at hnw0; simp only [h32, ↓reduceIte] at hnw0; exact hnw0.2
    let iOut := if found && postInc then iFinal + 1 else iFinal
    have hfinish : ∀ (pcEnd : USize) (hiEnd : ByteArray),
        pcEnd.toNat = fn.entry.toNat + (if found then foundOff else st + 4) →
        LocalSteps P pc hi mem pcEnd hiEnd mem → hiEnd.size = hi.size →
        getSlotD hiEnd sIdx = iOut →
        (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiEnd s = getSlotD hi s) →
        ∃ pcEnd hiEnd,
          pcEnd.toNat = fn.entry.toNat + (if found then foundOff else st + 4) ∧
          PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
          FrameLiveAgree fn.numSlots
            (liveIn.getD (if found then foundOff else st + 4) #[])
            hiEnd (Frame.set hi sIdx iOut hOkIdx hhi) := by
      intro pcEnd hiEnd hpcE hstE hszE hIE hPE
      have hszOut : (Frame.set hi sIdx iOut hOkIdx hhi).size = hi.size := Frame.set_size ..
      refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
        sk_frameLiveAgree_of_getSlotD (by cases found <;> assumption)
          (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [hszOut]; exact hns) (by rw [hszOut]; exact hhi) fun s _ hlv => ?_⟩
      by_cases hI : s = sIdx
      · subst hI; rw [hIE, getSlotD_set_same hOkIdx hhi]
      · rw [getSlotD_set_ne hOkIdx hhi hI]
        have h0 : s ≠ t0 := fun h => by
          subst h; cases found
          · simp only [Bool.false_eq_true, ↓reduceIte] at hlv; rw [ht0Ex] at hlv; cases hlv
          · simp only [↓reduceIte] at hlv; rw [ht0Fnd] at hlv; cases hlv
        exact hPE s hI h0
    have hfit0 : (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize.toNat + 3 <
        mem.size := scanAddr4OkU64_lt hsz hBdsParts.2.1
    have h0Iter := h1Iter pc hi rfl hpc hnw0 hfit0
    have hfit0' : (scanU32Addr (Frame.get hi sBase hOkBase hhi)
        (Frame.get hi sIdx hOkIdx hhi)).toUSize.toNat + 3 < mem.size := by
      rw [← getSlotD_eq hOkBase hhi, ← getSlotD_eq hOkIdx hhi]; exact hfit0
    have hld0Eq : ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize hfit0 hsz =
        ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz :=
      ld4_off_congr (by rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkIdx hhi]) hfit0 hfit0'
    rw [sk_shl0_u32_ld4] at hrun
    by_cases hhit0 : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize
        hfit0 hsz == getSlotD hi sTarget) = true
    · have hhit0' : (ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz == Frame.get hi sTarget hOkTgt hhi) =
          true := by simpa [hld0Eq, getSlotD_eq hOkTgt hhi] using hhit0
      simp only [hhit0', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨pcN, hiN, hpcN, hst0, hszN, hIN, hPN⟩ := h0Iter.1 hhit0
      exact hfinish pcN hiN hpcN hst0 hszN (by
        dsimp only [iOut]; rw [hIN, getSlotD_eq hOkIdx hhi]; simp) hPN
    · have hhit0F : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize
          hfit0 hsz == getSlotD hi sTarget) = false := Bool.eq_false_iff.mpr hhit0
      have hhit0F' : (ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz == Frame.get hi sTarget hOkTgt hhi) =
          false := by simpa [hld0Eq, getSlotD_eq hOkTgt hhi] using hhit0F
      simp only [hhit0F', Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨pc1, hi1, hpc1, hst0, hsz1, hI1, hL1, hB1, hT1, hP1⟩ := h0Iter.2 hhit0F
      by_cases hlt1 : Frame.get hi sIdx hOkIdx hhi + 1 < Frame.get hi sLim hOkLim hhi
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq] at hrun
        have hlt1' : getSlotD hi sIdx + 1 < getSlotD hi sLim := by
          rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]; exact hlt1
        simp only [hlt1', ↓reduceIte] at hpc1
        have hfitT : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size :=
          scanRange4OkU64_fit hsz hlt1' hBdsParts.2.2
        have hCore : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
            hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
            getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase = getSlotD hi sBase →
            getSlotD hiC sTarget = getSlotD hi sTarget → getSlotD hiC sIdx < getSlotD hi sLim →
            (getSlotD hi sLim).toNat - (getSlotD hiC sIdx).toNat = n →
            let res := scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
              (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hiC sIdx)
            ∃ pcEnd hiEnd,
              pcEnd.toNat = fn.entry.toNat +
                (if res.1 then foundOff else st + 4) ∧
              LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
              getSlotD hiEnd sIdx = (if res.1 && postInc then res.2 + 1 else res.2) ∧
              (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiEnd s = getSlotD hiC s) := by
          intro n; induction n with
          | zero => intro _ _ _ _ _ _ _ hltC hdiff; have := UInt64.lt_iff_toNat_lt.mp hltC; omega
          | succ m ih =>
            intro pcC hiC hszC hpcC hLimC hBaseC hTgtC hltC hdiff
            have hnwC := scanIdxNoWrap_of_lt (fun h => hLimC.symm ▸ hlim32 h) (hLimC.symm ▸ hltC)
            have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
                mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfitT hsz hltC
            have hcIt := h1Iter pcC hiC hszC hpcC hnwC hfitC
            have hldEq : ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                hfitC hsz = ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfitT hsz hltC) hsz := ld4_off_congr (by rw [hBaseC]) hfitC _
            have hUnf : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
                (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hiC sIdx) =
                if ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                    (scanRange4_addr_ok hfitT hsz hltC) hsz == getSlotD hi sTarget
                then (true, getSlotD hiC sIdx)
                else scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
                  (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hiC sIdx + 1) := by
              conv => lhs; rw [scanU32ShlEqCore_eq_unfold]
              simp only [hltC, ↓reduceDIte, sk_shl0_u32_ld4]
            dsimp only; rw [hUnf]
            by_cases hh : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfitT hsz hltC) hsz == getSlotD hi sTarget) = true
            · have hhC : (ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                  hfitC hsz == getSlotD hiC sTarget) = true := by simpa [hldEq, hTgtC] using hh
              simp only [hh, ↓reduceIte, Bool.true_and]; exact hcIt.1 hhC
            · have hhF : (ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                  (scanRange4_addr_ok hfitT hsz hltC) hsz == getSlotD hi sTarget) = false :=
                Bool.eq_false_iff.mpr hh
              have hhCF : (ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                  hfitC hsz == getSlotD hiC sTarget) = false := by simpa [hldEq, hTgtC] using hhF
              simp only [hhF, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hLN, hBN, hTN, hPN⟩ := hcIt.2 hhCF
              have hinc := (stepScanIdx_eq_add1 hnwC).2
              have hltNat := UInt64.lt_iff_toNat_lt.mp hltC
              cases m with
              | zero =>
                have heqL : getSlotD hiC sIdx + 1 = getSlotD hi sLim :=
                  UInt64.toNat_inj.mp (by rw [hinc]; omega)
                have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
                  rw [hLimC, heqL]; exact UInt64.lt_irrefl _
                simp only [hnlt, ↓reduceIte] at hpcN
                have hDone : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
                    (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hiC sIdx + 1) =
                    (false, getSlotD hiC sIdx + 1) := by
                  conv => lhs; rw [scanU32ShlEqCore_eq_unfold]
                  simp only [show ¬ (getSlotD hiC sIdx + 1 < getSlotD hi sLim) from by
                    rw [heqL]; exact UInt64.lt_irrefl _, ↓reduceDIte]
                rw [hDone]; exact ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hPN⟩
              | succ m' =>
                have hltN : getSlotD hiC sIdx + 1 < getSlotD hi sLim :=
                  UInt64.lt_iff_toNat_lt.mpr (by omega)
                have hltNC : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hltN
                simp only [hltNC, ↓reduceIte] at hpcN
                have hih := ih pcN hiN hszN hpcN (hLN.trans hLimC) (hBN.trans hBaseC)
                  (hTN.trans hTgtC) (hIN.symm ▸ hltN) (by rw [hIN, hinc]; omega)
                rw [hIN] at hih
                obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hPE⟩ := hih
                exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE,
                  fun s hI h0 => (hPE s hI h0).trans (hPN s hI h0)⟩
        have hmain := hCore _ pc1 hi1 hsz1 hpc1 hL1 hB1 hT1 (hI1.symm ▸ hlt1') rfl
        have hresEq : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
            (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hi1 sIdx) = (found, iFinal) := by
          rw [hI1]
          simp only [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
            getSlotD_eq hOkIdx hhi]
          exact hrun
        rw [hresEq] at hmain
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hPE⟩ := hmain
        exact hfinish pcE hiE hpcE (hst0.trans hst2) hszE hIE
          (fun s hI h0 => (hPE s hI h0).trans (hP1 s hI h0))
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        have hlt1' : ¬ (getSlotD hi sIdx + 1 < getSlotD hi sLim) := by
          rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]; exact hlt1
        simp only [hlt1', ↓reduceIte] at hpc1
        exact hfinish pc1 hi1 hpc1 hst0 hsz1 (by
          dsimp only [iOut]; rw [hI1, getSlotD_eq hOkIdx hhi]; simp) hP1

/-! ## 5. Strided `scanU32AndNz` (`ScanU32ShlEqDesc.isAndNz`) Soundness (`<= std3`) -/

public theorem sk_isAndNz_false_of_lt64 {d : ScanU32ShlEqDesc} (h : d.sh.toNat < 64) :
    d.isAndNz = false := by
  unfold ScanU32ShlEqDesc.isAndNz
  rw [bne_eq_false_iff_eq]; apply UInt8.toNat_inj.mp; rw [UInt8.toNat_and, UInt8.toNat_zero]
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k = 7
  · subst hk; rw [Nat.testBit_lt_two_pow (by omega : d.sh.toNat < 2 ^ 7), Bool.false_and]
  · have h128 : (UInt8.toNat 0x80).testBit k = false := by
      change (2 ^ 7).testBit k = false; rw [Nat.testBit_two_pow]; simp [Ne.symm hk]
    rw [h128, Bool.and_false]

public theorem sk_ld4_and_u32Max {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    ld4 mem off h hsz &&& 0xffffffff = ld4 mem off h hsz := by
  have := sk_shl0_u32_ld4 (mem := mem) h hsz
  have h0 : ld4 mem off h hsz <<< (0 : UInt8).toUInt64 = ld4 mem off h hsz := by
    apply UInt64.toNat.inj; rw [UInt64.toNat_shiftLeft]
    simp [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  rwa [h0] at this

private theorem sk_ld4_and_mask32 {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) (imm : UInt64) :
    ld4 mem off h hsz &&& (imm &&& 0xffffffff) = ld4 mem off h hsz &&& imm := by
  have h1 := congrArg UInt64.toBitVec (sk_ld4_and_u32Max (mem := mem) h hsz)
  simp only [UInt64.toBitVec_and] at h1
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_and]
  rw [← BitVec.and_assoc, BitVec.and_comm _ imm.toBitVec, BitVec.and_assoc, h1]

private theorem sk_andNz_sh_props {stride : UInt64} (h : stride ≤ 63) :
    (((0x80 : UInt8) ||| stride.toUInt8) &&& 0x80 != 0) = true ∧
    (((0x80 : UInt8) ||| stride.toUInt8) &&& 0x7f).toUInt64 = stride := by
  have hle : stride.toNat ≤ 63 := h
  have hu8 : stride.toUInt8.toNat = stride.toNat := by
    rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply bne_iff_ne.mpr; intro heq
    have ht := congrArg (fun x : UInt8 => x.toNat.testBit 7) heq
    simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or] at ht
    change ((true || _) && true) = false at ht; simp at ht
  · apply UInt64.toNat.inj
    rw [UInt8.toNat_toUInt64, UInt8.toNat_and, UInt8.toNat_or, hu8]
    apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and, Nat.testBit_or]
    by_cases hk7 : k < 7
    · have h128 : (UInt8.toNat 0x80).testBit k = false := by
        change (2 ^ 7).testBit k = false; rw [Nat.testBit_two_pow]; simp [show ¬ (7 = k) by omega]
      have h127 : (UInt8.toNat 0x7f).testBit k = true := by
        change (2 ^ 7 - 1).testBit k = true; rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk7
      rw [h128, h127, Bool.false_or, Bool.and_true]
    · have h127 : (UInt8.toNat 0x7f).testBit k = false := by
        change (2 ^ 7 - 1).testBit k = false; rw [Nat.testBit_two_pow_sub_one]; simp [hk7]
      have hst : stride.toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : stride.toNat < 2 ^ 7)
          (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ k)))
      rw [h127, hst, Bool.and_false]

private theorem sk_andNz_maskSh_props (imm : UInt64) (sVal : Slot) :
    let mask32 := imm &&& 0xffffffff
    let m := mask32 ||| (sVal.toUInt64 <<< 32)
    m &&& 0xffffffff = mask32 ∧ (m >>> 32).toUInt16 = sVal := by
  dsimp only
  have hm32Lt : (imm &&& 0xffffffff).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_and]; change (imm.toNat &&& (2 ^ 32 - 1)) < 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hsLt : sVal.toNat < 2 ^ 16 := sVal.toNat_lt
  have hshNat : (sVal.toUInt64 <<< 32).toNat = sVal.toNat <<< 32 := by
    rw [UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64]
    change (sVal.toNat <<< 32) % 2 ^ 64 = sVal.toNat <<< 32
    rw [Nat.shiftLeft_eq] at *; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · apply UInt64.toNat.inj
    rw [UInt64.toNat_and, UInt64.toNat_or, hshNat]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    by_cases hk : k < 32
    · have hlow : (sVal.toNat <<< 32).testBit k = false := by
        rw [Nat.testBit_shiftLeft]; simp [show ¬ 32 ≤ k by omega]
      have hones : (0xffffffff : UInt64).toNat.testBit k = true := by
        change (2 ^ 32 - 1).testBit k = true
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
      rw [hlow, hones, Bool.or_false, Bool.and_true]
    · have hones : (0xffffffff : UInt64).toNat.testBit k = false := by
        change (2 ^ 32 - 1).testBit k = false; rw [Nat.testBit_two_pow_sub_one]; simp [hk]
      have hm : (imm &&& 0xffffffff).toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm32Lt
          (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ k)))
      rw [hones, hm, Bool.and_false]
  · apply UInt16.toNat.inj
    rw [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, UInt64.toNat_or, hshNat]
    change (((imm &&& 0xffffffff).toNat ||| (sVal.toNat <<< 32)) >>> 32) % 2 ^ 16 = sVal.toNat
    have hshrEq : (((imm &&& 0xffffffff).toNat ||| (sVal.toNat <<< 32)) >>> 32) = sVal.toNat := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_shiftRight, Nat.testBit_or]
      have hm : (imm &&& 0xffffffff).toNat.testBit (32 + k) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm32Lt
          (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ 32 + k)))
      have hs : (sVal.toNat <<< 32).testBit (32 + k) = sVal.toNat.testBit k := by
        rw [Nat.testBit_shiftLeft]; simp
      rw [hm, hs, Bool.false_or]
    rw [hshrEq, Nat.mod_eq_of_lt hsLt]
public abbrev SkCode (P : Prog) (fn : FnInfo) (slice : Array Instr) : Prop :=
  ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧ P.code[fn.entry.toNat + k]? = slice[k]?
public theorem sk_step_ld4x {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d b i : Slot} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.ld4x d b i 0 0xffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (scanU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (scanU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize hfit hsz)
        hd hhi) mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  have haddrEq : Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< 2) + (0 : UInt64) =
      scanU32Addr (getSlotD hi b) (getSlotD hi i) := by
    rw [← getSlotD_eq hb hhi, ← getSlotD_eq hiOk hhi, UInt64.add_zero]; rfl
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, hb, hiOk, fun _ _ _ => by rw [haddrEq]; exact hfit⟩ ?_, ?_⟩
  · dsimp only [vmStep0, VM.stepSafeAux]
    rw [ld4_off_congr (congrArg UInt64.toUSize haddrEq)
      (by rw [haddrEq]; exact hfit) hfit (hsz := hsz), sk_ld4_and_u32Max]
  · rw [pc_add1_toNat hwf (by omega), hpc]; omega
private theorem sk_step_jtst {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {a : Slot} {imm : UInt64} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.jtst a imm tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if (getSlotD hi a &&& imm) != 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ha ?_, ?_⟩
  · dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]
  · rw [pc_add1_toNat hwf (by omega), hpc]; omega
private theorem sk_step_jntst {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {a : Slot} {imm : UInt64} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.jntst a imm tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if (getSlotD hi a &&& imm) == 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ha ?_, ?_⟩
  · dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]
  · rw [pc_add1_toNat hwf (by omega), hpc]; omega
private theorem sk_step_addI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a : Slot} {imm mask : UInt64} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.addI d a imm mask))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d ((getSlotD hi a + imm) &&& mask) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩ ?_, ?_⟩
  · dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]
  · rw [pc_add1_toNat hwf (by omega), hpc]; omega

public theorem sk_step_jult {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {a b : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.jult a b tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (if getSlotD hi a < getSlotD hi b then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨ha, hb⟩ ?_, ?_⟩
  · dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi]
  · rw [pc_add1_toNat hwf (by omega), hpc]; omega

public theorem sk_step_incjlt {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {i lim : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.incjlt i lim tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hiOk : Frame.SlotOk hi i) (hlim : Frame.SlotOk hi lim) (hne : i ≠ lim) :
    LocalSteps P pc hi mem
      (if getSlotD hi i + 1 < getSlotD hi lim then tgt.toUSize else pc + 1)
      (Frame.set hi i (getSlotD hi i + 1) hiOk hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hiOk, hlim⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [Frame.get_set_other hi i lim _ hne hiOk hlim hhi, ← getSlotD_eq hiOk hhi,
    ← getSlotD_eq hlim hhi]

private theorem sk_stride_mask_eq {idx32 : Bool} {maskIdx i stride : UInt64}
    (hm : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32)
    (hnw : i.toNat + stride.toNat < if idx32 then 2 ^ 32 else 2 ^ 64) :
    (i + stride) &&& maskIdx = i + stride := by
  by_cases h1 : maskIdx == 0xffffffff
  · have hEq : maskIdx = 0xffffffff := beq_iff_eq.mp h1
    simp only [h1, ↓reduceIte, Option.some.injEq] at hm; subst idx32; subst hEq
    simp only [↓reduceIte] at hnw
    have ha : (i + stride).toNat = i.toNat + stride.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact u64_and_u32Max_of_lt (by rw [ha]; exact hnw)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
    by_cases h2 : maskIdx == 0xffffffffffffffff
    · have hEq : maskIdx = 0xffffffffffffffff := beq_iff_eq.mp h2
      subst hEq; exact u64_and_allOnes_eq _
    · simp [h2] at hm

public theorem checkScanU32AndNzRot_loop {P : Prog} {fn : FnInfo}
    {liveIn : Array (Array Bool)} {st foundOff exitOff : Nat}
    {sIdx sLim sBase sVal : Slot} {stride imm : UInt64} {idx32 : Bool}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + st)
    (hStride : 1 ≤ stride ∧ stride ≤ 63)
    (hFndSz : (liveIn.getD foundOff #[]).size = fn.numSlots.toNat)
    (hExSz : (liveIn.getD exitOff #[]).size = fn.numSlots.toNat)
    (hIdxLt : sIdx.toNat < fn.numSlots.toNat) (hLimLt : sLim.toNat < fn.numSlots.toNat)
    (hBaseLt : sBase.toNat < fn.numSlots.toNat) (hValLt : sVal.toNat < fn.numSlots.toNat)
    (hIdxNeVal : sIdx ≠ sVal)
    (hValEx : (liveIn.getD exitOff #[]).getD sVal.toNat false = false)
    (h1Iter : ∀ (pcC : USize) (hiC : ByteArray),
      hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
      (getSlotD hiC sIdx).toNat + stride.toNat < (if idx32 then 2 ^ 32 else 2 ^ 64) →
      ∀ (hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
        mem.size),
      let iC := getSlotD hiC sIdx
      let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
      (((vC &&& imm) != 0) = true →
        ∃ pcN hiN, pcN.toNat = fn.entry.toNat + foundOff ∧
          LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
          getSlotD hiN sIdx = iC ∧ getSlotD hiN sVal = vC ∧
          (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiN s = getSlotD hiC s)) ∧
      (((vC &&& imm) != 0) = false →
        ∃ pcN hiN,
          pcN.toNat = fn.entry.toNat + (if iC + stride < getSlotD hiC sLim then st else exitOff) ∧
          LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
          getSlotD hiN sIdx = iC + stride ∧ getSlotD hiN sLim = getSlotD hiC sLim ∧
          getSlotD hiN sBase = getSlotD hiC sBase ∧
          (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiN s = getSlotD hiC s)))
    (hexec : execScanU32ShlEqHi
      { sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sIdx,
        sh := 0x80 ||| stride.toUInt8,
        maskSh := (imm &&& (0xffffffff : UInt64)) ||| (sVal.toUInt64 <<< 32),
        idx32 := idx32, isRotated := true,
        headerOff := st, foundOff := foundOff, exitOff := exitOff, postInc := false }
      hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hOkIdx : sIdx.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hIdxLt
  have hOkLim : sLim.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hLimLt
  have hOkBase : sBase.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hBaseLt
  have hOkVal : sVal.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hValLt
  have hshP := sk_andNz_sh_props hStride.2
  have hmsP := sk_andNz_maskSh_props imm sVal
  unfold execScanU32ShlEqHi execScanU32ShlEqStep at hexec
  dsimp only [ScanU32ShlEqDesc.isAndNz, ScanU32ShlEqDesc.andNzStride,
    ScanU32ShlEqDesc.andNzMask, ScanU32ShlEqDesc.andNzValSlot] at hexec
  have hOkVal' :
      ((((imm &&& (0xffffffff : UInt64)) ||| (sVal.toUInt64 <<< 32)) >>> 32).toUInt16).toNat *
        8 + 7 < hi.size := by rw [hmsP.2]; exact hOkVal
  simp only [hOkIdx, hOkLim, hOkBase, hOkVal', hshP.1, ↓reduceDIte, ↓reduceIte] at hexec
  rw [hshP.2, hmsP.1] at hexec
  have hsetValEq : ∀ (b : ByteArray) (hb : b.size = hi.size) (v : UInt64),
      (frameSetSzHi hi.size hhi b hb
        (((imm &&& (0xffffffff : UInt64)) ||| (sVal.toUInt64 <<< 32)) >>> 32).toUInt16
        v hOkVal').1 =
      (frameSetSzHi hi.size hhi b hb sVal v hOkVal).1 := by
    intro b hb v
    have : ∀ (s1 s2 : Slot) (hs : s1 = s2) (h1 : s1.toNat * 8 + 7 < hi.size)
        (h2 : s2.toNat * 8 + 7 < hi.size),
        (frameSetSzHi hi.size hhi b hb s1 v h1).1 = (frameSetSzHi hi.size hhi b hb s2 v h2).1 := by
      intro _ _ hs _ _; subst hs; rfl
    exact this _ _ hmsP.2 hOkVal' hOkVal
  let mask32 := imm &&& 0xffffffff
  cases hrun : scanU32AndNz idx32 stride mask32 (Frame.get hi sIdx hOkIdx hhi)
      (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi) mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    rcases res with ⟨found, iFinal, vFinal⟩
    rw [hrun] at hexec; dsimp only at hexec
    unfold scanU32AndNz at hrun
    split at hrun; rotate_left; cases hrun; rename_i hBdsChk
    have hBdsParts : scanStrideNoWrapB idx32 stride (getSlotD hi sIdx) (getSlotD hi sLim) = true ∧
        scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)) =
          true ∧
        scanRange4OkU64 mem.size.toUInt64 (getSlotD hi sIdx + stride) (getSlotD hi sLim)
          (getSlotD hi sBase) = true := by
      simpa [checkScanU32AndNzBounds, hsz, scanMemU64Size_eq_toUInt64 hsz,
        getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkBase hhi,
        Bool.and_eq_true, and_assoc] using hBdsChk
    have hsw := scanStrideNoWrapB_bounds hBdsParts.1
    have hnwOfLt : ∀ iC : UInt64, iC < getSlotD hi sLim →
        iC.toNat + stride.toNat < if idx32 then 2 ^ 32 else 2 ^ 64 := by
      intro iC hlt; have : iC.toNat < (getSlotD hi sLim).toNat := hlt
      by_cases h32 : idx32 = true <;> simp only [h32, Bool.false_eq_true, ↓reduceIte]
      · have := (hsw.2.2.2.2 h32).2; omega
      · have := hsw.2.2.2.1; omega
    have hnw0 : (getSlotD hi sIdx).toNat + stride.toNat < if idx32 then 2 ^ 32 else 2 ^ 64 := by
      cases h32 : idx32
      · exact hsw.2.2.1
      · exact (hsw.2.2.2.2 h32).1
    have hfinishFnd : ∀ (pcEnd : USize) (hiEnd : ByteArray),
        found = true → nextOff = foundOff →
        hi' = (frameSetSzHi hi.size hhi
          (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).1
          (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).2 sVal vFinal hOkVal).1 →
        pcEnd.toNat = fn.entry.toNat + foundOff →
        LocalSteps P pc hi mem pcEnd hiEnd mem → hiEnd.size = hi.size →
        getSlotD hiEnd sIdx = iFinal → getSlotD hiEnd sVal = vFinal →
        (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiEnd s = getSlotD hi s) →
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
          PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
          FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
      intro pcEnd hiEnd _ hnx hhi'Eq hpcE hstE hszE hIE hVE hPE
      subst hnx; subst hhi'Eq
      let r1 := frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx
      let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 sVal vFinal hOkVal
      refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
        sk_frameLiveAgree_of_getSlotD hFndSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r2.2]; exact hns) (by rw [r2.2]; exact hhi) fun s _ _ => ?_⟩
      have hsz1 := Frame.set_size hi sIdx iFinal hOkIdx hhi
      have hOkVal1 : Frame.SlotOk r1.1 sVal := by unfold Frame.SlotOk; rw [r1.2]; exact hOkVal
      have hhi1 : r1.1.size < USize.size := by rw [r1.2]; exact hhi
      change _ = getSlotD (Frame.set r1.1 sVal vFinal hOkVal1 hhi1) s
      by_cases hV : s = sVal
      · subst hV; rw [hVE, getSlotD_set_same hOkVal1 hhi1]
      · rw [getSlotD_set_ne hOkVal1 hhi1 hV]; dsimp only [r1, frameSetSzHi]
        by_cases hI : s = sIdx
        · subst hI; rw [hIE, getSlotD_set_same hOkIdx hhi]
        · rw [getSlotD_set_ne hOkIdx hhi hI]; exact hPE s hI hV
    have hfinishEx : ∀ (pcEnd : USize) (hiEnd : ByteArray),
        found = false → nextOff = exitOff →
        hi' = (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).1 →
        pcEnd.toNat = fn.entry.toNat + exitOff →
        LocalSteps P pc hi mem pcEnd hiEnd mem → hiEnd.size = hi.size →
        getSlotD hiEnd sIdx = iFinal →
        (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiEnd s = getSlotD hi s) →
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
          PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
          FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
      intro pcEnd hiEnd _ hnx hhi'Eq hpcE hstE hszE hIE hPE
      subst hnx; subst hhi'Eq
      let r1 := frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx
      refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
        sk_frameLiveAgree_of_getSlotD hExSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r1.2]; exact hns) (by rw [r1.2]; exact hhi) fun s _ hlv => ?_⟩
      dsimp only [r1, frameSetSzHi]
      by_cases hI : s = sIdx
      · subst hI; rw [hIE, getSlotD_set_same hOkIdx hhi]
      · rw [getSlotD_set_ne hOkIdx hhi hI]
        have hV : s ≠ sVal := fun h => by subst h; rw [hValEx] at hlv; cases hlv
        exact hPE s hI hV
    have hfit0 : (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize.toNat + 3 <
        mem.size := scanAddr4OkU64_lt hsz hBdsParts.2.1
    have h0Iter := h1Iter pc hi rfl hpc hnw0 hfit0
    have hfit0' : (scanU32Addr (Frame.get hi sBase hOkBase hhi)
        (Frame.get hi sIdx hOkIdx hhi)).toUSize.toNat + 3 < mem.size := by
      rw [← getSlotD_eq hOkBase hhi, ← getSlotD_eq hOkIdx hhi]; exact hfit0
    have hld0Eq : ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize hfit0 hsz =
        ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz :=
      ld4_off_congr (by rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkIdx hhi]) hfit0 hfit0'
    by_cases hhit0 : ((ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize
        hfit0 hsz &&& imm) != 0) = true
    · have hhit0' : ((ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz &&& mask32) != 0) = true := by
        dsimp only [mask32]; rw [sk_ld4_and_mask32, ← hld0Eq]; exact hhit0
      simp only [hhit0', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
      rcases hexec with ⟨hnext, hhiEq⟩
      rw [hsetValEq] at hhiEq
      obtain ⟨pcN, hiN, hpcN, hst0, hszN, hIN, hVN, hPN⟩ := h0Iter.1 hhit0
      exact hfinishFnd pcN hiN rfl hnext.symm hhiEq.symm hpcN hst0 hszN
        (by rw [hIN, getSlotD_eq hOkIdx hhi]) (by rw [hVN, hld0Eq]) hPN
    · have hhit0F : ((ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hi sIdx)).toUSize
          hfit0 hsz &&& imm) != 0) = false := Bool.eq_false_iff.mpr hhit0
      have hhit0F' : ((ld4 mem (scanU32Addr (Frame.get hi sBase hOkBase hhi)
          (Frame.get hi sIdx hOkIdx hhi)).toUSize hfit0' hsz &&& mask32) != 0) = false := by
        dsimp only [mask32]; rw [sk_ld4_and_mask32, ← hld0Eq]; exact hhit0F
      simp only [hhit0F', Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨pc1, hi1, hpc1, hst0, hsz1, hI1, hL1, hB1, hP1⟩ := h0Iter.2 hhit0F
      by_cases hlt1 : Frame.get hi sIdx hOkIdx hhi + stride < Frame.get hi sLim hOkLim hhi
      · simp only [hlt1, ↓reduceDIte] at hrun
        have hlt1' : getSlotD hi sIdx + stride < getSlotD hi sLim := by
          rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]; exact hlt1
        simp only [hlt1', ↓reduceIte] at hpc1
        have hfitT : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size :=
          scanRange4OkU64_fit hsz hlt1' hBdsParts.2.2
        have hCore : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
            hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
            getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase = getSlotD hi sBase →
            getSlotD hiC sIdx < getSlotD hi sLim →
            (getSlotD hi sLim).toNat - (getSlotD hiC sIdx).toNat ≤ n →
            let iF := scanU32AndNzIdxFast (getSlotD hi sBase) mask32 stride (getSlotD hi sLim)
              hsw.1 hsw.2.2.2.1 mem hsz hfitT (getSlotD hiC sIdx)
            ∃ pcEnd hiEnd,
              pcEnd.toNat = fn.entry.toNat + (if iF < getSlotD hi sLim then foundOff else exitOff) ∧
              LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
              getSlotD hiEnd sIdx = iF ∧
              (∀ hF : iF < getSlotD hi sLim,
                getSlotD hiEnd sVal = ld4 mem (scanU32Addr (getSlotD hi sBase) iF).toUSize
                  (scanRange4_addr_ok hfitT hsz hF) hsz) ∧
              (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiEnd s = getSlotD hiC s) := by
          intro n; induction n with
          | zero => intro _ _ _ _ _ _ hltC hle; have := UInt64.lt_iff_toNat_lt.mp hltC; omega
          | succ m ih =>
            intro pcC hiC hszC hpcC hLimC hBaseC hltC hle
            have hnwC := hnwOfLt (getSlotD hiC sIdx) hltC
            have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
                mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfitT hsz hltC
            have hcIt := h1Iter pcC hiC hszC hpcC hnwC hfitC
            have hldEq : ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                hfitC hsz = ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfitT hsz hltC) hsz := ld4_off_congr (by rw [hBaseC]) hfitC _
            dsimp only
            rw [scanU32AndNzIdxFast.eq_1]
            simp only [hltC, ↓reduceDIte]
            by_cases hh : ((ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                (scanRange4_addr_ok hfitT hsz hltC) hsz &&& mask32) != 0) = true
            · have hhC : ((ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                  hfitC hsz &&& imm) != 0) = true := by
                rw [hldEq]; dsimp only [mask32] at hh; rwa [sk_ld4_and_mask32] at hh
              simp only [hh, ↓reduceIte, hltC]
              obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hVN, hPN⟩ := hcIt.1 hhC
              exact ⟨pcN, hiN, hpcN, hst1, hszN, hIN, fun _ => hVN.trans hldEq, hPN⟩
            · have hhF : ((ld4 mem (scanU32Addr (getSlotD hi sBase) (getSlotD hiC sIdx)).toUSize
                  (scanRange4_addr_ok hfitT hsz hltC) hsz &&& mask32) != 0) = false :=
                Bool.eq_false_iff.mpr hh
              have hhCF : ((ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
                  hfitC hsz &&& imm) != 0) = false := by
                rw [hldEq]; dsimp only [mask32] at hhF; rwa [sk_ld4_and_mask32] at hhF
              simp only [hhF, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hLN, hBN, hPN⟩ := hcIt.2 hhCF
              have hltNat := UInt64.lt_iff_toNat_lt.mp hltC
              have hposS : 0 < stride.toNat := hsw.1
              have hnowS : (getSlotD hi sLim).toNat + stride.toNat < 2 ^ 64 := hsw.2.2.2.1
              have hinc : (getSlotD hiC sIdx + stride).toNat =
                  (getSlotD hiC sIdx).toNat + stride.toNat := by
                rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
              by_cases hNext : getSlotD hiC sIdx + stride < getSlotD hi sLim
              · have hNextC : getSlotD hiC sIdx + stride < getSlotD hiC sLim :=
                  hLimC.symm ▸ hNext
                simp only [hNextC, ↓reduceIte] at hpcN
                have hih := ih pcN hiN hszN hpcN (hLN.trans hLimC) (hBN.trans hBaseC)
                  (hIN.symm ▸ hNext) (by rw [hIN, hinc]; omega)
                dsimp only at hih; rw [hIN] at hih
                obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hVE, hPE⟩ := hih
                exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hVE,
                  fun s hI hV => (hPE s hI hV).trans (hPN s hI hV)⟩
              · have hNextC : ¬ (getSlotD hiC sIdx + stride < getSlotD hiC sLim) := by
                  rw [hLimC]; exact hNext
                simp only [hNextC, ↓reduceIte] at hpcN
                have hDone : scanU32AndNzIdxFast (getSlotD hi sBase) mask32 stride
                    (getSlotD hi sLim) hsw.1 hsw.2.2.2.1 mem hsz hfitT
                    (getSlotD hiC sIdx + stride) = getSlotD hiC sIdx + stride := by
                  rw [scanU32AndNzIdxFast.eq_1]; simp only [hNext, ↓reduceDIte]
                rw [hDone]; simp only [hNext, ↓reduceIte]
                exact ⟨pcN, hiN, hpcN, hst1, hszN, hIN, fun hF => False.elim hF, hPN⟩
        have hmain := hCore _ pc1 hi1 hsz1 hpc1 hL1 hB1 (hI1.symm ▸ hlt1') (Nat.le_refl _)
        dsimp only at hmain
        have hfastEq : ∀ p1 p2 pSz p3,
            scanU32AndNzIdxFast (Frame.get hi sBase hOkBase hhi) mask32 stride
              (Frame.get hi sLim hOkLim hhi) p1 p2 mem pSz p3
              (Frame.get hi sIdx hOkIdx hhi + stride) =
            scanU32AndNzIdxFast (getSlotD hi sBase) mask32 stride (getSlotD hi sLim)
              hsw.1 hsw.2.2.2.1 mem hsz hfitT (getSlotD hi1 sIdx) := by
          intro _ _ _ _; rw [hI1]
          simp only [getSlotD_eq hOkBase hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkIdx hhi]
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hVE, hPE⟩ := hmain
        split at hrun
        · rename_i hltF'
          have hltF : scanU32AndNzIdxFast (getSlotD hi sBase) mask32 stride (getSlotD hi sLim)
              hsw.1 hsw.2.2.2.1 mem hsz hfitT (getSlotD hi1 sIdx) < getSlotD hi sLim := by
            rw [hfastEq] at hltF'; rwa [← getSlotD_eq hOkLim hhi] at hltF'
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, hiFEq, hvEq⟩
          simp only [hltF, ↓reduceIte] at hpcE
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
          rcases hexec with ⟨hnext, hhiEq⟩; rw [hsetValEq] at hhiEq
          have hvEq' : getSlotD hiE sVal = vFinal := by
            rw [hVE hltF, ← hvEq]
            exact ld4_off_congr (by rw [hfastEq, ← getSlotD_eq hOkBase hhi]) _ _
          exact hfinishFnd pcE hiE rfl hnext.symm hhiEq.symm hpcE (hst0.trans hst2) hszE
            (hIE.trans ((hfastEq _ _ _ _).symm.trans hiFEq)) hvEq'
            (fun s hI hV => (hPE s hI hV).trans (hP1 s hI hV))
        · rename_i hltF'
          have hltF : ¬ (scanU32AndNzIdxFast (getSlotD hi sBase) mask32 stride (getSlotD hi sLim)
              hsw.1 hsw.2.2.2.1 mem hsz hfitT (getSlotD hi1 sIdx) < getSlotD hi sLim) := by
            rw [hfastEq] at hltF'; rwa [← getSlotD_eq hOkLim hhi] at hltF'
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, hiFEq, rfl⟩
          simp only [hltF, ↓reduceIte] at hpcE
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
          rcases hexec with ⟨hnext, hhiEq⟩
          exact hfinishEx pcE hiE rfl hnext.symm hhiEq.symm hpcE (hst0.trans hst2) hszE
            (hIE.trans ((hfastEq _ _ _ _).symm.trans hiFEq))
            (fun s hI hV => (hPE s hI hV).trans (hP1 s hI hV))
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
        rcases hexec with ⟨hnext, hhiEq⟩
        have hlt1' : ¬ (getSlotD hi sIdx + stride < getSlotD hi sLim) := by
          rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]; exact hlt1
        simp only [hlt1', ↓reduceIte] at hpc1
        exact hfinishEx pc1 hi1 rfl hnext.symm hhiEq.symm hpc1 hst0 hsz1
          (by rw [hI1, getSlotD_eq hOkIdx hhi]) hP1

private theorem mkScanU32AndNzDesc_unpack {ns sliceSz st : Nat} {liveIn : Array (Array Bool)}
    {sIdx sLim sBase sVal : Slot} {stride imm : UInt64} {idx32 : Bool}
    {foundOff exitOff : Nat} {desc : ScanU32ShlEqDesc}
    (h : mkScanU32AndNzDesc ns sliceSz liveIn st sIdx sLim sBase sVal stride imm idx32
      foundOff exitOff = some desc) :
    (1 ≤ stride ∧ stride ≤ 63) ∧ foundOff < sliceSz ∧ exitOff < sliceSz ∧
    (liveIn.getD foundOff #[]).size = ns ∧ (liveIn.getD exitOff #[]).size = ns ∧
    sIdx.toNat < ns ∧ sLim.toNat < ns ∧ sBase.toNat < ns ∧ sVal.toNat < ns ∧
    sIdx ≠ sLim ∧ sIdx ≠ sBase ∧ sIdx ≠ sVal ∧ sLim ≠ sBase ∧ sLim ≠ sVal ∧ sBase ≠ sVal ∧
    (liveIn.getD exitOff #[]).getD sVal.toNat false = false ∧
    desc = {
      sIdx := sIdx, sLim := sLim, sBase := sBase, sTarget := sIdx,
      sh := 0x80 ||| stride.toUInt8,
      maskSh := (imm &&& (0xffffffff : UInt64)) ||| (sVal.toUInt64 <<< 32),
      idx32 := idx32, isRotated := true,
      headerOff := st, foundOff := foundOff, exitOff := exitOff, postInc := false } := by
  unfold mkScanU32AndNzDesc at h; dsimp only at h
  split at h; rotate_left; cases h; rename_i hc; simp only [Option.some.injEq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at hc
  exact ⟨⟨hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2, h.symm⟩

private theorem sk_jntst_body {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st exitOff : Nat} {sIdx sLim sBase sVal : Slot} {stride imm : UInt64} {idx32 : Bool}
    {latchPc : UInt32} {hi : ByteArray} {mem : ByteArray}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hst2 : st + 2 < slice.size)
    (hs0 : slice[st]? = some (.ld4x sVal sBase sIdx 0 0xffffffff))
    (hs1 : slice[st + 1]? = some (.jntst sVal imm latchPc))
    (hLtLe : fn.entry.toNat ≤ latchPc.toNat)
    (hIdxLt : sIdx.toNat < fn.numSlots.toNat) (hBaseLt : sBase.toNat < fn.numSlots.toNat)
    (hValLt : sVal.toNat < fn.numSlots.toNat)
    (hIVal : sIdx ≠ sVal) (hLimVal : sLim ≠ sVal) (hBaseVal : sBase ≠ sVal)
    (hLatch : ∀ (hi1 : ByteArray), hi1.size = hi.size →
      (latchPc.toUSize).toNat = fn.entry.toNat + (latchPc.toNat - fn.entry.toNat) →
      (getSlotD hi1 sIdx).toNat + stride.toNat < (if idx32 then 2 ^ 32 else 2 ^ 64) →
      ∃ pcN hiN,
        pcN.toNat = fn.entry.toNat +
          (if getSlotD hi1 sIdx + stride < getSlotD hi1 sLim then st else exitOff) ∧
        LocalSteps P latchPc.toUSize hi1 mem pcN hiN mem ∧ hiN.size = hi.size ∧
        getSlotD hiN sIdx = getSlotD hi1 sIdx + stride ∧ getSlotD hiN sLim = getSlotD hi1 sLim ∧
        getSlotD hiN sBase = getSlotD hi1 sBase ∧
        (∀ s : Slot, s ≠ sIdx → getSlotD hiN s = getSlotD hi1 s))
    (pcC : USize) (hiC : ByteArray) (hszC : hiC.size = hi.size)
    (hpcC : pcC.toNat = fn.entry.toNat + st)
    (hnwC : (getSlotD hiC sIdx).toNat + stride.toNat < (if idx32 then 2 ^ 32 else 2 ^ 64))
    (hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
      mem.size) :
    let iC := getSlotD hiC sIdx
    let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
    (((vC &&& imm) != 0) = true →
      ∃ pcN hiN, pcN.toNat = fn.entry.toNat + (st + 2) ∧
        LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
        getSlotD hiN sIdx = iC ∧ getSlotD hiN sVal = vC ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiN s = getSlotD hiC s)) ∧
    (((vC &&& imm) != 0) = false →
      ∃ pcN hiN,
        pcN.toNat = fn.entry.toNat + (if iC + stride < getSlotD hiC sLim then st else exitOff) ∧
        LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hi.size ∧
        getSlotD hiN sIdx = iC + stride ∧ getSlotD hiN sLim = getSlotD hiC sLim ∧
        getSlotD hiN sBase = getSlotD hiC sBase ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiN s = getSlotD hiC s)) := by
  have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
  have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
  let iC := getSlotD hiC sIdx
  let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
  have okV := slotOk_of_lt hnsC hValLt
  obtain ⟨st0, hpc1⟩ := sk_step_ld4x hwf hcode hs0 hpcC (by omega) hsz hhiC
    okV (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
  let hi1 := Frame.set hiC sVal vC okV hhiC
  have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
  have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
  obtain ⟨st1, hpc2⟩ := sk_step_jntst hwf hcode hs1 hpc1 hst2 hsz hhi1 (slotOk_of_lt hns1 hValLt)
  rw [getSlotD_set_same okV hhiC] at st1
  constructor
  · intro hhit
    have hneZ : ((vC &&& imm) == 0) = false := by
      simp only [bne_iff_ne, ne_eq] at hhit; exact beq_false_of_ne hhit
    rw [hneZ] at st1; simp only [Bool.false_eq_true, ↓reduceIte] at st1
    exact ⟨pcC + 1 + 1, hi1, by omega, st0.trans st1, hsz1,
      getSlotD_set_ne okV hhiC hIVal, getSlotD_set_same okV hhiC,
      fun s _ hV => getSlotD_set_ne okV hhiC hV⟩
  · intro hhitF
    have heqZ : ((vC &&& imm) == 0) = true := by
      cases h : (vC &&& imm) == 0
      · exfalso; have := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h); rw [hhitF] at this; cases this
      · rfl
    rw [heqZ] at st1; simp only [↓reduceIte] at st1
    have hI1 : getSlotD hi1 sIdx = iC := getSlotD_set_ne okV hhiC hIVal
    have hL1 : getSlotD hi1 sLim = getSlotD hiC sLim := getSlotD_set_ne okV hhiC hLimVal
    have hB1 : getSlotD hi1 sBase = getSlotD hiC sBase := getSlotD_set_ne okV hhiC hBaseVal
    obtain ⟨pcN, hiN, hpcN, stL, hszN, hIN, hLN, hBN, hPN⟩ :=
      hLatch hi1 hsz1 (by rw [UInt32.toNat_toUSize]; omega) (by rw [hI1]; exact hnwC)
    exact ⟨pcN, hiN, by rwa [hI1, hL1] at hpcN, (st0.trans st1).trans stL, hszN,
      hIN.trans (by rw [hI1]), hLN.trans hL1, hBN.trans hB1,
      fun s hI hV => (hPN s hI).trans (getSlotD_set_ne okV hhiC hV)⟩

/-- Soundness of `checkScanU32AndNzAt` (`<= std3`). -/
public theorem checkScanU32AndNzAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hchk : checkScanU32AndNzAt fn slice liveIn st = some desc)
    (hexec : execScanU32ShlEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  unfold checkScanU32AndNzAt at hchk; dsimp only at hchk
  split at hchk
  · rename_i d3a hf3a
    simp only [Option.some.injEq] at hchk; subst d3a
    split at hf3a; rotate_left; cases hf3a; rename_i hst4
    split at hf3a <;> try cases hf3a
    rename_i sVal sBase sIdx sVal1 imm foundPc sIdx2d sIdx2s stride maskIdx sIdx3 sLim backPc
      hs0 hs1 hs2 hs3
    generalize hidxDef : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = idx32? at hf3a
    cases hidx32 : idx32? with
    | none => rw [hidx32] at hf3a; cases hf3a
    | some idx32 =>
      rw [hidx32] at hf3a; dsimp only at hf3a; have hidx32' := hidxDef.trans hidx32
      split at hf3a; rotate_left; cases hf3a; rename_i hr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
      rcases hr with ⟨⟨⟨⟨⟨hFndLe, heqV⟩, heq2d⟩, heq2s⟩, heq3⟩, hBackEq⟩
      subst sVal1; subst sIdx2d; subst sIdx2s; subst sIdx3
      obtain ⟨hStr, _, _, hFndSz, hExSz, hIdxLt, hLimLt, hBaseLt, hValLt,
        hILim, hIBase, hIVal, _, hLimVal, hBaseVal, hValEx, rfl⟩ := mkScanU32AndNzDesc_unpack hf3a
      refine checkScanU32AndNzRot_loop hsz hhi hns hbank hpc hStr hFndSz hExSz
        hIdxLt hLimLt hBaseLt hValLt hIVal hValEx (fun pcC hiC hszC hpcC hnwC hfitC => ?_) hexec
      have hhiC : hiC.size < USize.size := by rw [hszC]; exact hhi
      have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hszC]; exact hns
      let iC := getSlotD hiC sIdx
      let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
      have okV := slotOk_of_lt hnsC hValLt
      obtain ⟨st0, hpc1⟩ := sk_step_ld4x hwf hcode hs0 hpcC (by omega) hsz hhiC
        okV (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
      let hi1 := Frame.set hiC sVal vC okV hhiC
      have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
      obtain ⟨st1, hpc2⟩ := sk_step_jtst hwf hcode hs1 hpc1 (by omega) hsz hhi1
        (slotOk_of_lt hns1 hValLt)
      rw [getSlotD_set_same okV hhiC] at st1
      constructor
      · intro hhit; rw [hhit] at st1; simp only [↓reduceIte] at st1
        exact ⟨foundPc.toUSize, hi1, by rw [UInt32.toNat_toUSize]; omega, st0.trans st1, hsz1,
          getSlotD_set_ne okV hhiC hIVal, getSlotD_set_same okV hhiC,
          fun s _ hV => getSlotD_set_ne okV hhiC hV⟩
      · intro hhitF; rw [hhitF] at st1; simp only [Bool.false_eq_true, ↓reduceIte] at st1
        have okI1 := slotOk_of_lt hns1 hIdxLt
        obtain ⟨st2, hpc3⟩ := sk_step_addI hwf hcode hs2 hpc2 (by omega) hsz hhi1 okI1 okI1
        rw [getSlotD_set_ne okV hhiC hIVal, sk_stride_mask_eq hidx32' hnwC] at st2
        let hi2 := Frame.set hi1 sIdx (iC + stride) okI1 hhi1
        have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
        have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
        have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
        obtain ⟨st3, hpc4⟩ := sk_step_jult hwf hcode hs3 hpc3 (by omega) hsz hhi2
          (slotOk_of_lt hns2 hIdxLt) (slotOk_of_lt hns2 hLimLt)
        have h2I : getSlotD hi2 sIdx = iC + stride := getSlotD_set_same okI1 hhi1
        have hpres : ∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hi2 s = getSlotD hiC s :=
          fun s hI hV => by rw [getSlotD_set_ne okI1 hhi1 hI, getSlotD_set_ne okV hhiC hV]
        have h2L : getSlotD hi2 sLim = getSlotD hiC sLim := hpres sLim hILim.symm hLimVal
        rw [h2I, h2L] at st3
        refine ⟨if iC + stride < getSlotD hiC sLim then backPc.toUSize else pcC + 1 + 1 + 1 + 1,
          hi2, ?_, ((st0.trans st1).trans st2).trans st3, hsz2, h2I, h2L,
          hpres sBase hIBase.symm hBaseVal, hpres⟩
        by_cases hlt : iC + stride < getSlotD hiC sLim
        · simp [iC, hlt, UInt32.toNat_toUSize, hBackEq]
        · simp [iC, hlt, hpc4]
  · rename_i hnone3a; clear hnone3a
    split at hchk; rotate_left; cases hchk; rename_i hst2
    split at hchk <;> try cases hchk
    rename_i sVal sBase sIdx sVal1 imm latchPc hs0 hs1
    split at hchk; rotate_left; cases hchk; rename_i hltPre
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hltPre
    rcases hltPre with ⟨hLtLe, heqV⟩; subst sVal1
    split at hchk; rotate_left; cases hchk; rename_i hlt1Bound
    split at hchk <;> try cases hchk
    · rename_i sIdxL sLim backPc hsL
      split at hchk; rotate_left; cases hchk; rename_i hLchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hLchk
      rcases hLchk with ⟨heqL, hBackEq⟩; subst sIdxL
      obtain ⟨hStr, _, _, hFndSz, hExSz, hIdxLt, hLimLt, hBaseLt, hValLt,
        hILim, hIBase, hIVal, _, hLimVal, hBaseVal, hValEx, rfl⟩ := mkScanU32AndNzDesc_unpack hchk
      refine checkScanU32AndNzRot_loop hsz hhi hns hbank hpc hStr hFndSz hExSz
        hIdxLt hLimLt hBaseLt hValLt hIVal hValEx (fun pcC hiC hszC hpcC hnwC hfitC => ?_) hexec
      refine sk_jntst_body hwf hcode hsz hhi hns hst2 hs0 hs1 hLtLe hIdxLt hBaseLt hValLt
        hIVal hLimVal hBaseVal (fun hi1 hsz1 hpcL _ => ?_) pcC hiC hszC hpcC hnwC hfitC
      have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
      have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
      have okI1 := slotOk_of_lt hns1 hIdxLt
      obtain ⟨st2, hpc3⟩ := sk_step_incjlt hwf hcode hsL hpcL hlt1Bound hsz hhi1
        okI1 (slotOk_of_lt hns1 hLimLt) hILim
      refine ⟨if getSlotD hi1 sIdx + 1 < getSlotD hi1 sLim then backPc.toUSize
          else latchPc.toUSize + 1,
        Frame.set hi1 sIdx (getSlotD hi1 sIdx + 1) okI1 hhi1, ?_, st2,
        (Frame.set_size ..).trans hsz1, getSlotD_set_same okI1 hhi1,
        getSlotD_set_ne okI1 hhi1 hILim.symm, getSlotD_set_ne okI1 hhi1 hIBase.symm,
        fun s hI => getSlotD_set_ne okI1 hhi1 hI⟩
      by_cases hlt : getSlotD hi1 sIdx + 1 < getSlotD hi1 sLim
      · simp [hlt, UInt32.toNat_toUSize, hBackEq]
      · simp [hlt, hpc3]
    · rename_i sIdxLd sIdxLs stride maskIdx hsL
      split at hchk; rotate_left; cases hchk; rename_i hlt2Bound
      generalize hidxDef : (if maskIdx == 0xffffffff then some true
        else if maskIdx == 0xffffffffffffffff then some false else none) = idx32? at hchk
      cases hidx32 : idx32? with
      | none => rw [hidx32] at hchk; cases hchk
      | some idx32 =>
        have hidx32' := hidxDef.trans hidx32
        cases hsL1 : slice[latchPc.toNat - fn.entry.toNat + 1]? <;>
          rw [hidx32, hsL1] at hchk <;> try cases hchk
        rename_i ins1; cases ins1 <;> try cases hchk
        rename_i sIdxJ sLim backPc
        dsimp only at hchk
        split at hchk; rotate_left; cases hchk; rename_i hLchk
        simp only [Bool.and_eq_true, beq_iff_eq] at hLchk
        rcases hLchk with ⟨⟨⟨heqLd, heqLs⟩, heqJ⟩, hBackEq⟩
        subst sIdxLd; subst sIdxLs; subst sIdxJ
        obtain ⟨hStr, _, _, hFndSz, hExSz, hIdxLt, hLimLt, hBaseLt, hValLt,
          hILim, hIBase, hIVal, _, hLimVal, hBaseVal, hValEx, rfl⟩ := mkScanU32AndNzDesc_unpack hchk
        refine checkScanU32AndNzRot_loop hsz hhi hns hbank hpc hStr hFndSz hExSz
          hIdxLt hLimLt hBaseLt hValLt hIVal hValEx (fun pcC hiC hszC hpcC hnwC hfitC => ?_) hexec
        refine sk_jntst_body hwf hcode hsz hhi hns hst2 hs0 hs1 hLtLe hIdxLt hBaseLt hValLt
          hIVal hLimVal hBaseVal (fun hi1 hsz1 hpcL hnw1 => ?_) pcC hiC hszC hpcC hnwC hfitC
        have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
        have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
        have okI1 := slotOk_of_lt hns1 hIdxLt
        obtain ⟨st2, hpc3⟩ := sk_step_addI hwf hcode hsL hpcL (by omega) hsz hhi1 okI1 okI1
        rw [sk_stride_mask_eq hidx32' hnw1] at st2
        let hi2 := Frame.set hi1 sIdx (getSlotD hi1 sIdx + stride) okI1 hhi1
        have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
        have hhi2 : hi2.size < USize.size := by rw [hsz2]; exact hhi
        have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
        obtain ⟨st3, hpc4⟩ := sk_step_jult hwf hcode hsL1 hpc3 hlt2Bound hsz hhi2
          (slotOk_of_lt hns2 hIdxLt) (slotOk_of_lt hns2 hLimLt)
        have h2I : getSlotD hi2 sIdx = getSlotD hi1 sIdx + stride := getSlotD_set_same okI1 hhi1
        have h2L : getSlotD hi2 sLim = getSlotD hi1 sLim := getSlotD_set_ne okI1 hhi1 hILim.symm
        rw [h2I, h2L] at st3
        refine ⟨if getSlotD hi1 sIdx + stride < getSlotD hi1 sLim then backPc.toUSize
            else latchPc.toUSize + 1 + 1,
          hi2, ?_, st2.trans st3, hsz2, h2I, h2L,
          getSlotD_set_ne okI1 hhi1 hIBase.symm, fun s hI => getSlotD_set_ne okI1 hhi1 hI⟩
        by_cases hlt : getSlotD hi1 sIdx + stride < getSlotD hi1 sLim
        · simp [hlt, UInt32.toNat_toUSize, hBackEq]
        · simp [hlt, hpc4]
end LeanQbe.T.FastInterp
