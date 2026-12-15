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
public import LeanQbe.T.FastInterp.ScanKernelWatchLemmas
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
private theorem sk_lt_of_sub_succ {a b k : Nat} (h : b - a = k + 1) : a < b :=
  Nat.lt_of_sub_pos (h ▸ Nat.succ_pos k)
private theorem sk_not_lt_of_sub_zero {a b : Nat} (h : b - a = 0) : ¬ a < b :=
  Nat.not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp h)
private theorem sk_sub_succ_eq {a b k : Nat} (h : b - a = k + 1) : b - (a + 1) = k := by
  rw [← Nat.sub_sub, h, Nat.add_sub_cancel]
private theorem sk_u64_add1_toNat {a b : UInt64} (h : a < b) :
    (a + 1).toNat = a.toNat + 1 ∧ (a + 1).toNat ≤ b.toNat := by
  have h1 : a.toNat + 1 ≤ b.toNat := h; have hadd : (a + 1).toNat = a.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 b.toNat_lt)
  exact ⟨hadd, hadd ▸ h1⟩
private theorem sk_lt_add {st k n sz : Nat} (h : st + n < sz) (hk : k ≤ n) : st + k < sz :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hk st) h
private theorem sk_lt_add1 {st k n sz : Nat} (h : st + n < sz) (hk : k + 1 ≤ n) :
    st + k + 1 < sz :=
  Nat.lt_of_le_of_lt (Nat.add_assoc st k 1 ▸ Nat.add_le_add_left hk st) h
private theorem sk_dite_some_elim {P : Prop} [Decidable P] {α : Type} {x : α} {t : P → Option α}
    (h : (if hp : P then t hp else none) = some x) : ∃ hp : P, t hp = some x := by
  by_cases hp : P
  · exact ⟨hp, by rwa [dite_eq_left hp] at h⟩
  · rw [dite_eq_right hp] at h; cases h
private theorem sk_ite_some_elim {P : Prop} [Decidable P] {α : Type} {x : α} {t : Option α}
    (h : (if P then t else none) = some x) : P ∧ t = some x := by
  by_cases hp : P
  · exact ⟨hp, by rwa [ite_eq_left hp] at h⟩
  · rw [ite_eq_right hp] at h; cases h
private theorem sk_ba2 {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R :=
  let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb
private theorem sk_ba4 {a b c d : Bool} {R : Prop} (h : (a && b && c && d) = true)
    (k : a = true → b = true → c = true → d = true → R) : R :=
  sk_ba2 h fun h1 hd => sk_ba2 h1 fun h2 hc => sk_ba2 h2 fun ha hb => k ha hb hc hd
private theorem sk_ba6 {a b c d e f : Bool} {R : Prop} (h : (a && b && c && d && e && f) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → R) : R :=
  sk_ba2 h fun h1 hf => sk_ba2 h1 fun h2 he => sk_ba4 h2 fun ha hb hc hd => k ha hb hc hd he hf
private theorem sk_not_false {b : Bool} (h : (!b) = true) : b = false := by cases b; rfl; cases h
private theorem memLoad8_eq_loadBytes_scan {m : Mem 64} {addr v : UInt64}
    (h : AVM.memLoad m 8 false addr 0xffffffffffffffff = some v) :
    ∃ bs : List UInt8, m.loadBytes addr.toBitVec 8 = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) := by
  unfold AVM.memLoad at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, rfl⟩ := h; rw [mem_loadInt_def, Option.map_eq_some_iff] at hz
  obtain ⟨bs, hbs, rfl⟩ := hz; refine ⟨bs, hbs, ?_⟩
  rw [u64_and_allOnes_eq, int_ofBytes_eq_nat_ofBytes, Int.toNat_natCast]
private theorem memLoad1_eq_loadBytes_scan {m : Mem 64} {addr v : UInt64}
    (h : AVM.memLoad m 1 false addr 0xff = some v) :
    ∃ bs : List UInt8, m.loadBytes addr.toBitVec 1 = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) := by
  unfold AVM.memLoad at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, rfl⟩ := h; rw [mem_loadInt_def, Option.map_eq_some_iff] at hz
  obtain ⟨bs, hbs, rfl⟩ := hz; refine ⟨bs, hbs, ?_⟩
  rw [int_ofBytes_eq_nat_ofBytes, Int.toNat_natCast]; have hlen : bs.length = 1 := by
    rw [mem_loadBytes_def] at hbs
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      BitVec.add_zero, List.mapM_cons, List.mapM_nil, id,
      Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hbs
    obtain ⟨b, _, a, rfl, rfl⟩ := hbs; rfl
  have hlt : Nat.ofBytes bs < 256 := by
    rcases List.length_eq_one_iff.mp hlen with ⟨b, rfl⟩
    simp [Nat.ofBytes]; exact b.toNat_lt
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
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
  unfold scanIdxNoWrap at h; unfold stepScanIdx; have h1 : (1 : UInt64).toNat = 1 := rfl
  cases idx32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hno : i.toNat + 1 < 2 ^ 64 := Nat.add_lt_of_lt_sub (show i.toNat < 2 ^ 64 - 1 from h)
    exact ⟨rfl, by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt hno⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    have hlt32 : i.toNat + 1 < 2 ^ 32 := Nat.add_lt_of_lt_sub (show i.toNat < 2 ^ 32 - 1 from h.1)
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide))
    exact ⟨u64_and_u32Max_of_lt (hadd.symm ▸ hlt32), hadd⟩
public theorem scanIdxNoWrap_of_lt {idx32 : Bool} {i lim : UInt64}
    (hlim : idx32 = true → lim ≤ 0xffffffff) (hlt : i < lim) :
    scanIdxNoWrap idx32 i lim := by
  unfold scanIdxNoWrap; cases idx32 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt lim.toNat_lt)
  | true =>
    simp only [↓reduceIte]; have hl := hlim rfl; exact ⟨Nat.lt_of_lt_of_le hlt hl, hl⟩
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
  dsimp only [evalCmp, evalCmpBool, isAsciiWs]
  by_cases h1 : (c == 32) = true <;> by_cases h2 : c - 9 < 5 <;> simp [h1, h2]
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
  have hltC : fn.entry.toNat + k < P.code.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk' _) hfnOk
  rw [Array.getElem?_eq_getElem hk, extractSlice_get hk', Array.getElem?_eq_getElem hltC]
  simp [Array.getD, hltC]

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
    intro i res hdiff hloop; have hnot : ¬ (i < lim) := sk_not_lt_of_sub_zero hdiff
    dsimp only [scanU64LoopMem64] at hloop; rw [Option.some.injEq] at hloop; subst hloop
    rw [scanU64AndNzCore_eq_unfold, dite_eq_right hnot]
  | succ k ih =>
    intro i res hdiff hloop; have hlt : i < lim := sk_lt_of_sub_succ hdiff
    dsimp only [scanU64LoopMem64] at hloop; rw [ite_eq_left hlt] at hloop
    cases hld : AVM.memLoad m 8 false (scanU64Addr base i) 0xffffffffffffffff with
    | none => rw [hld] at hloop; cases hloop
    | some w =>
      rw [hld] at hloop; dsimp only at hloop
      obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes_scan hld
      have hadr : UInt64.ofBitVec (scanU64Addr base i).toBitVec = scanU64Addr base i := rfl
      have hldEq : ld8 mem (scanU64Addr base i).toUSize (scanRange8_addr_ok hfit hsz hlt) hsz =
          UInt64.ofNat (Nat.ofBytes bs) :=
        ld8_of_loadBytes href hsz hload (by simpa [hadr] using scanRange8_addr_ok hfit hsz hlt)
      rw [scanU64AndNzCore_eq_unfold, dite_eq_left hlt]; dsimp only; rw [hldEq]
      by_cases hnz : (UInt64.ofNat (Nat.ofBytes bs) &&& mask != 0) = true
      · rw [ite_eq_left hnz] at hloop ⊢; exact Option.some.inj hloop
      · rw [ite_eq_right hnz] at hloop ⊢
        obtain ⟨hstepEq, hstepNat⟩ := stepScanIdx_eq_add1 (scanIdxNoWrap_of_lt hlim hlt)
        rw [hstepEq] at hloop; exact ih (i + 1) res (hstepNat.symm ▸ sk_sub_succ_eq hdiff) hloop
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
  unfold execScanU64Frame; simp only [hscan, Option.some.injEq, Prod.mk.injEq, true_and]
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
    have hnot : ¬ (p < pEnd) := sk_not_lt_of_sub_zero hdiff
    dsimp only [scanU8WsLoopMem64] at hloop; rw [Option.some.injEq] at hloop; subst hloop
    rw [scanU8SkipWsCore_eq_unfold, dite_eq_right hnot]
  | succ k ih =>
    intro p lastC lastP1 res hle hdiff hloop; have hlt : p < pEnd := sk_lt_of_sub_succ hdiff
    have hne : (p == pEnd) = false :=
      beq_false_of_ne fun heq => UInt64.lt_irrefl p (heq ▸ hlt)
    dsimp only [scanU8WsLoopMem64] at hloop; rw [hne, ite_eq_right Bool.false_ne_true] at hloop
    cases hld : AVM.memLoad m 1 false p 0xff with
    | none => rw [hld] at hloop; cases hloop
    | some c =>
      rw [hld] at hloop; dsimp only at hloop
      obtain ⟨bs, hload, rfl⟩ := memLoad1_eq_loadBytes_scan hld
      have hp : UInt64.ofBitVec p.toBitVec = p := rfl
      have hldEq : ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) = UInt64.ofNat (Nat.ofBytes bs) :=
        ld1_of_loadBytes href hsz hload (by simpa [hp] using scanU8_ptr_lt hsz hlt hend)
      rw [scanU8SkipWsCore_eq_unfold, dite_eq_left hlt, hldEq]
      by_cases hws : isAsciiWs (UInt64.ofNat (Nat.ofBytes bs)) = true
      · rw [ite_eq_left hws] at hloop ⊢
        obtain ⟨hinc, hle1⟩ := sk_u64_add1_toNat hlt
        exact ih (p + 1) _ _ res hle1 (hinc.symm ▸ sk_sub_succ_eq hdiff) hloop
      · rw [ite_eq_right hws] at hloop ⊢; exact Option.some.inj hloop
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
  unfold execScanU8WsAVM at hexec; dsimp only at hexec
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
    obtain ⟨isEof, pFinal, lastC, lastP1⟩ := p; have hsEq : sExec = { s with
        pc := fnEntry + (if isEof then desc.eofOff else desc.nonWsOff)
        frame := frameSetOpt (frameSetOpt (AVM.frameSet s.frame desc.sP pFinal) desc.sC? lastC)
          desc.sP1? lastP1 } := by
      cases hsc : desc.sC? <;> cases hsp : desc.sP1? <;>
        simp only [hsc, hsp] at hloop' hexec <;>
        (rw [hloop'] at hexec; simp only [Option.some.injEq] at hexec; exact hexec.symm)
    subst hsEq; refine ⟨isEof, pFinal, lastC, lastP1, ?_, rfl⟩
    unfold scanU8SkipWs; simp only [hchk, ↓reduceDIte]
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
  subst hsEq; refine ⟨if isEof then desc.eofOff else desc.nonWsOff, ?_, rfl⟩
  unfold execScanU8WsFrame; dsimp only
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
    have hnot : ¬ (p < pEnd) := sk_not_lt_of_sub_zero hdiff
    dsimp only [scanU8DecLoopMem64] at hloop; rw [Option.some.injEq] at hloop; subst hloop
    rw [scanU8ParseDecCore_eq_unfold, dite_eq_right hnot]
  | succ k ih =>
    intro p val lastC lastD res hle hdiff hloop; have hlt : p < pEnd := sk_lt_of_sub_succ hdiff
    have hne : (p == pEnd) = false :=
      beq_false_of_ne fun heq => UInt64.lt_irrefl p (heq ▸ hlt)
    dsimp only [scanU8DecLoopMem64] at hloop; rw [hne, ite_eq_right Bool.false_ne_true] at hloop
    cases hld : AVM.memLoad m 1 false p 0xff with
    | none => rw [hld] at hloop; cases hloop
    | some c =>
      rw [hld] at hloop; dsimp only at hloop
      obtain ⟨bs, hload, rfl⟩ := memLoad1_eq_loadBytes_scan hld
      have hp : UInt64.ofBitVec p.toBitVec = p := rfl
      have hldEq : ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) = UInt64.ofNat (Nat.ofBytes bs) :=
        ld1_of_loadBytes href hsz hload (by simpa [hp] using scanU8_ptr_lt hsz hlt hend)
      rw [scanU8ParseDecCore_eq_unfold, dite_eq_left hlt, hldEq]
      by_cases hdig : UInt64.ofNat (Nat.ofBytes bs) - 48 < 10
      · rw [ite_eq_left hdig] at hloop ⊢
        by_cases hovf : val * 10 + (UInt64.ofNat (Nat.ofBytes bs) - 48) < lim
        · rw [ite_eq_left hovf] at hloop ⊢
          obtain ⟨hinc, hle1⟩ := sk_u64_add1_toNat hlt
          exact ih (p + 1) _ _ _ res hle1 (hinc.symm ▸ sk_sub_succ_eq hdiff) hloop
        · rw [ite_eq_right hovf] at hloop ⊢; exact Option.some.inj hloop
      · rw [ite_eq_right hdig] at hloop ⊢; exact Option.some.inj hloop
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
private def ScanU64IterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : ScanU64AndNzDesc) : Prop :=
  desc.sIdx ≠ desc.sVal ∧
  desc.sIdx.toNat < fn.numSlots.toNat ∧
  desc.sVal.toNat < fn.numSlots.toNat ∧
  (liveIn.getD desc.foundOff #[]).size = fn.numSlots.toNat ∧
  (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat ∧
  ∀ s : AVM.State,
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
private theorem frameAgree_set2_scanU64 {ns : Nat} {row : Array Bool} {f0 f1 : List UInt64}
    {sIdx sVal : Slot} {vI vV : UInt64}
    (hne : sIdx ≠ sVal) (hIdxLt : sIdx.toNat < ns) (hValLt : sVal.toNat < ns)
    (hlen0 : f0.length = ns) (hlen1 : f1.length = ns) (hrow : row.size = ns)
    (hI : AVM.frameGet f1 sIdx = vI) (hV : AVM.frameGet f1 sVal = vV)
    (hPres : ∀ u, u < ns → u ≠ sIdx.toNat → u ≠ sVal.toNat → row.getD u false = true →
      f1.getD u 0 = f0.getD u 0) :
    FrameAgree ns row (AVM.frameSet (AVM.frameSet f0 sIdx vI) sVal vV) f1 := by
  refine ⟨by simp [AVM.frameSet, hlen0], hlen1, hrow, fun u huLt huLive => ?_⟩
  by_cases huV : u = sVal.toNat
  · rw [list_getD_eq_frameGet _ sVal huV, list_getD_eq_frameGet _ sVal huV,
      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen0, hValLt]), hV]
  · by_cases huI : u = sIdx.toNat
    · rw [list_getD_eq_frameGet _ sIdx huI, list_getD_eq_frameGet _ sIdx huI,
        frameGet_set_ne _ hne, frameGet_frameSet_self _ (hlen0.symm ▸ hIdxLt), hI]
    · rw [frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
      exact (hPres u huLt huI huV huLive).symm
private theorem frameAgree_set2_trans_scanU64 {ns : Nat} {row : Array Bool}
    {f0 f1 f2 : List UInt64} {sIdx sVal : Slot} {vI vV : UInt64}
    (hne : sIdx ≠ sVal) (hIdxLt : sIdx.toNat < ns) (hValLt : sVal.toNat < ns)
    (hlen0 : f0.length = ns) (hlen1 : f1.length = ns)
    (hag2 : FrameAgree ns row (AVM.frameSet (AVM.frameSet f1 sIdx vI) sVal vV) f2)
    (hPres : ∀ u, u < ns → u ≠ sIdx.toNat → u ≠ sVal.toNat → row.getD u false = true →
      f1.getD u 0 = f0.getD u 0) :
    FrameAgree ns row (AVM.frameSet (AVM.frameSet f0 sIdx vI) sVal vV) f2 := by
  refine ⟨by simp [AVM.frameSet, hlen0], hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
  have h2u := hag2.2.2.2 u huLt huLive
  by_cases huV : u = sVal.toNat
  · rw [← h2u, list_getD_eq_frameGet _ sVal huV, list_getD_eq_frameGet _ sVal huV,
      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen0, hValLt]),
      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hValLt])]
  · by_cases huI : u = sIdx.toNat
    · rw [← h2u, list_getD_eq_frameGet _ sIdx huI, list_getD_eq_frameGet _ sIdx huI,
        frameGet_set_ne _ hne, frameGet_set_ne _ hne,
        frameGet_frameSet_self _ (hlen0.symm ▸ hIdxLt),
        frameGet_frameSet_self _ (hlen1.symm ▸ hIdxLt)]
    · rw [← h2u, frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI,
        frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huI]
      exact (hPres u huLt huI huV huLive).symm
private theorem avm_run_add2 {P : Prog} {s s1 s2 : AVM.State} {r : Nat}
    (h0 : AVM.step P s = .next s1) (h1 : AVM.step P s1 = .next s2) :
    AVM.run P (2 + r) s = AVM.run P r s2 := by
  rw [show 2 + r = (r + 1) + 1 from Nat.add_comm 2 r]; dsimp only [AVM.run]
  rw [h0]; dsimp only [AVM.run]; rw [h1]
private theorem avm_run_add3 {P : Prog} {s s1 s2 s3 : AVM.State} {r : Nat}
    (h0 : AVM.step P s = .next s1) (h1 : AVM.step P s1 = .next s2)
    (h2 : AVM.step P s2 = .next s3) :
    AVM.run P (3 + r) s = AVM.run P r s3 := by
  rw [show 3 + r = ((r + 1) + 1) + 1 from Nat.add_comm 3 r]; dsimp only [AVM.run]
  rw [h0]; dsimp only [AVM.run]; rw [h1]; dsimp only [AVM.run]; rw [h2]
private theorem avm_run_trap3 {P : Prog} {s s1 s2 : AVM.State} {r : Nat}
    (h0 : AVM.step P s = .next s1) (h1 : AVM.step P s1 = .next s2)
    (h2 : AVM.step P s2 = .trap) :
    AVM.run P (2 + 1 + r) s = .trap := by
  rw [show 2 + 1 + r = ((r + 1) + 1) + 1 from Nat.add_comm 3 r]; dsimp only [AVM.run]
  rw [h0]; dsimp only [AVM.run]; rw [h1]; dsimp only [AVM.run]; rw [h2]
private theorem sc_u64_mul8_eq_shl3 (x : UInt64) : x * (8 : UInt64) = x <<< (3 : UInt64) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mul, UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl,
    Nat.shiftLeft_eq]; rfl
private theorem step_scanU64_load {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st andOff : Nat} {sBase sIdx t2 : Slot} {temps : List Slot} {s : AVM.State}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hpc : s.pc = fn.entry.toNat + st) (hlen : s.frame.length = fn.numSlots.toNat)
    (htLs : ∀ t ∈ temps, t.toNat < fn.numSlots.toNat)
    (htDisjB : ∀ t ∈ temps, t ≠ sBase)
    (hLoad :
      (st + 1 < slice.size ∧ andOff = st + 1 ∧ temps = [t2] ∧
        slice[st]? = some (.ld8x t2 sBase sIdx 0 0xffffffffffffffff)) ∨
      (∃ t0 t1 a1 b1, st + 3 < slice.size ∧ andOff = st + 3 ∧ temps = [t0, t1, t2] ∧
        (slice[st]? = some (.shlI t0 sIdx 3 0xffffffffffffffff) ∨
          slice[st]? = some (.mulI t0 sIdx 8 0xffffffffffffffff)) ∧
        slice[st + 1]? = some (.addM t1 a1 b1 0xffffffffffffffff) ∧
        matchCommArg? a1 b1 t0 = some sBase ∧
        slice[st + 2]? = some (.ld8 t2 t1 0xffffffffffffffff))) :
    match AVM.memLoad s.mem 8 false
        (scanU64Addr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx))
        0xffffffffffffffff with
    | none => ∃ kL, ∀ r, AVM.run P (kL + 1 + r) s = .trap
    | some w =>
      ∃ kL fL, 0 < kL ∧
        (∀ r, AVM.run P (kL + r) s =
          AVM.run P r { s with pc := fn.entry.toNat + andOff, frame := fL }) ∧
        fL.length = fn.numSlots.toNat ∧ AVM.frameGet fL t2 = w ∧
        (∀ u, (∀ t ∈ temps, u ≠ t.toNat) → fL.getD u 0 = s.frame.getD u 0) := by
  let addrV := scanU64Addr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx)
  rcases hLoad with ⟨hst1, rfl, rfl, h0⟩ | ⟨t0, t1, a1, b1, hst3, rfl, rfl, h0, h1, hmB, h2⟩
  · have ht2Lt : t2.toNat < fn.numSlots.toNat := htLs t2 (by simp)
    have haddr0 :
        AVM.frameGet s.frame sBase + (AVM.frameGet s.frame sIdx <<< 3) + 0 = addrV := by
      rw [UInt64.add_zero]; rfl
    cases hld : AVM.memLoad s.mem 8 false addrV 0xffffffffffffffff with
    | none =>
      refine ⟨0, fun r => ?_⟩
      rw [Nat.zero_add, Nat.add_comm 1 r]; dsimp only [AVM.run]
      have htrap : AVM.step P s = .trap := by
        unfold AVM.step; rw [hpc, hcode st (Nat.lt_of_succ_lt hst1), h0]
        dsimp only [Instr.sem, AVM.dstep]; rw [haddr0, hld]
      rw [htrap]
    | some w =>
      let f1 := AVM.frameSet s.frame t2 w
      have hs0 : AVM.step P s = .next { s with pc := fn.entry.toNat + (st + 1), frame := f1 } := by
        unfold AVM.step; rw [hpc, hcode st (Nat.lt_of_succ_lt hst1), h0]
        dsimp only [Instr.sem, AVM.dstep]; rw [haddr0, hld]; simp [f1, hpc, Nat.add_assoc]
      refine ⟨1, f1, Nat.one_pos, fun r => ?_, by simp [f1, AVM.frameSet, hlen],
        frameGet_frameSet_self _ (hlen.symm ▸ ht2Lt),
        fun u hu => frameSet_getD_ne _ _ _ (hu t2 (by simp))⟩
      rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs0]
  · have ht0Lt : t0.toNat < fn.numSlots.toNat := htLs t0 (by simp)
    have ht1Lt : t1.toNat < fn.numSlots.toNat := htLs t1 (by simp)
    have ht2Lt : t2.toNat < fn.numSlots.toNat := htLs t2 (by simp)
    have ht0Base : t0 ≠ sBase := htDisjB t0 (by simp)
    let offV := AVM.frameGet s.frame sIdx <<< 3
    let f1 := AVM.frameSet s.frame t0 offV
    let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
    have hs0 : AVM.step P s = .next s1 := by
      unfold AVM.step; rw [hpc, hcode st (Nat.lt_of_le_of_lt (Nat.le_add_right st 3) hst3)]
      rcases h0 with h0 | h0 <;> rw [h0] <;> dsimp only [Instr.sem, AVM.dstep] <;>
        simp [u64_and_allOnes_eq, sc_u64_mul8_eq_shl3, offV, f1, s1, hpc, Nat.add_assoc]
    let f2 := AVM.frameSet f1 t1 addrV
    let s2 : AVM.State := { s1 with pc := fn.entry.toNat + (st + 2), frame := f2 }
    have haddVal :
        (AVM.frameGet f1 a1 + AVM.frameGet f1 b1) &&& 0xffffffffffffffff = addrV := by
      rcases matchCommArg?_spec hmB with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        rw [frameGet_frameSet_self _ (hlen.symm ▸ ht0Lt),
          frameGet_set_ne _ ht0Base.symm, u64_and_allOnes_eq]
      · rw [UInt64.add_comm]; rfl
      · rfl
    have hs1 : AVM.step P s1 = .next s2 := by
      unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (sk_lt_add hst3 (by decide)), h1]
      dsimp only [Instr.sem, AVM.dstep]
      rw [haddVal, Nat.add_assoc fn.entry.toNat (st + 1) 1, Nat.add_assoc st 1 1]
    have hf2Addr : AVM.frameGet f2 t1 = addrV :=
      frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, ht1Lt])
    cases hld : AVM.memLoad s.mem 8 false addrV 0xffffffffffffffff with
    | none =>
      refine ⟨2, fun r => avm_run_trap3 hs0 hs1 ?_⟩
      unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) (sk_lt_add hst3 (by decide)), h2]
      dsimp only [Instr.sem, AVM.dstep]; rw [hf2Addr, hld]
    | some w =>
      let f3 := AVM.frameSet f2 t2 w
      let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := f3 }
      have hs2 : AVM.step P s2 = .next s3 := by
        unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) (sk_lt_add hst3 (by decide)), h2]
        dsimp only [Instr.sem, AVM.dstep]
        rw [hf2Addr, hld, Nat.add_assoc fn.entry.toNat (st + 2) 1, Nat.add_assoc st 2 1]
      exact ⟨3, f3, by decide, fun _ => avm_run_add3 hs0 hs1 hs2,
        by simp [f3, f2, f1, AVM.frameSet, hlen],
        frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, ht2Lt]),
        fun u hu => by
          simp only [f3, f2, f1]; rw [frameSet_getD_ne _ _ _ (hu t2 (by simp)),
            frameSet_getD_ne _ _ _ (hu t1 (by simp)),
            frameSet_getD_ne _ _ _ (hu t0 (by simp))]⟩
private theorem step_scanU64_latch {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st latchOff exitOff : Nat} {sIdx sLim : Slot} {idx32 : Bool}
    {s : AVM.State} {fAnd : List UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hlenAnd : fAnd.length = fn.numSlots.toNat)
    (hIdxLt : sIdx.toNat < fn.numSlots.toNat) (hIdxNeLim : sIdx ≠ sLim)
    (hLatch :
      (∃ maskIdx backPc, latchOff + 2 < slice.size ∧ exitOff = latchOff + 2 ∧
        slice[latchOff]? = some (.addI sIdx sIdx 1 maskIdx) ∧
        ((idx32 = true ∧ maskIdx = 0xffffffff) ∨
          (idx32 = false ∧ maskIdx = 0xffffffffffffffff)) ∧
        slice[latchOff + 1]? = some (.jult sIdx sLim backPc) ∧
        backPc.toNat = fn.entry.toNat + st) ∨
      (∃ backPc, latchOff + 1 < slice.size ∧ exitOff = latchOff + 1 ∧ idx32 = false ∧
        slice[latchOff]? = some (.incjlt sIdx sLim backPc) ∧
        backPc.toNat = fn.entry.toNat + st)) :
    let i1 := stepScanIdx idx32 (AVM.frameGet fAnd sIdx)
    let fOut := AVM.frameSet fAnd sIdx i1
    let nextOff := if i1 < AVM.frameGet fAnd sLim then st else exitOff
    ∃ kD, 0 < kD ∧
      ∀ r, AVM.run P (kD + r) { s with pc := fn.entry.toNat + latchOff, frame := fAnd } =
        AVM.run P r { s with pc := fn.entry.toNat + nextOff, frame := fOut } := by
  dsimp only
  rcases hLatch with ⟨maskIdx, backPc, hlt2, rfl, hL0, hMask, hL1, hBack⟩ |
      ⟨backPc, hlt1, rfl, rfl, hL0, hBack⟩
  · have hmaskEq : (AVM.frameGet fAnd sIdx + 1) &&& maskIdx =
        stepScanIdx idx32 (AVM.frameGet fAnd sIdx) := by
      rcases hMask with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp [stepScanIdx, u64_and_allOnes_eq]
    let i1 := stepScanIdx idx32 (AVM.frameGet fAnd sIdx)
    let fOut := AVM.frameSet fAnd sIdx i1
    let sL1 : AVM.State := { s with pc := fn.entry.toNat + (latchOff + 1), frame := fOut }
    have hsL0 : AVM.step P { s with pc := fn.entry.toNat + latchOff, frame := fAnd } =
        .next sL1 := by
      unfold AVM.step; dsimp only
      rw [hcode latchOff (Nat.lt_of_le_of_lt (Nat.le_add_right latchOff 2) hlt2), hL0]
      dsimp only [Instr.sem, AVM.dstep]; rw [hmaskEq]; simp [i1, fOut, sL1, Nat.add_assoc]
    have hfIdx : AVM.frameGet fOut sIdx = i1 :=
      frameGet_frameSet_self _ (hlenAnd.symm ▸ hIdxLt)
    have hfLim : AVM.frameGet fOut sLim = AVM.frameGet fAnd sLim :=
      frameGet_set_ne fAnd hIdxNeLim.symm i1
    let nextOff := if i1 < AVM.frameGet fAnd sLim then st else latchOff + 2
    have hsL1 : AVM.step P sL1 =
        .next { s with pc := fn.entry.toNat + nextOff, frame := fOut } := by
      unfold AVM.step; dsimp only [sL1]
      rw [hcode (latchOff + 1) (sk_lt_add hlt2 (by decide)), hL1]
      dsimp only [Instr.sem, AVM.dstep]; rw [hfIdx, hfLim]
      by_cases hlt : i1 < AVM.frameGet fAnd sLim <;>
        simp [hlt, hBack, nextOff, Nat.add_assoc]
    exact ⟨2, by decide, fun _ => avm_run_add2 hsL0 hsL1⟩
  · let i1 := AVM.frameGet fAnd sIdx + 1
    let fOut := AVM.frameSet fAnd sIdx i1
    have hfLim : AVM.frameGet fOut sLim = AVM.frameGet fAnd sLim :=
      frameGet_set_ne fAnd hIdxNeLim.symm i1
    let nextOff := if i1 < AVM.frameGet fAnd sLim then st else latchOff + 1
    have hsL0 : AVM.step P { s with pc := fn.entry.toNat + latchOff, frame := fAnd } =
        .next { s with pc := fn.entry.toNat + nextOff, frame := fOut } := by
      unfold AVM.step; dsimp only; rw [hcode latchOff (Nat.lt_of_succ_lt hlt1), hL0]
      dsimp only [Instr.sem, AVM.dstep]; rw [hfLim]
      by_cases hlt : i1 < AVM.frameGet fAnd sLim <;>
        simp [i1, fOut, hlt, hBack, nextOff, Nat.add_assoc]
    refine ⟨1, Nat.one_pos, fun r => ?_⟩
    rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsL0]; rfl
private theorem checkScanU64AndNzAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU64AndNzDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkScanU64AndNzAt fn slice liveIn st = some desc) :
    ScanU64IterContract P fn liveIn desc := by
  obtain ⟨t2, a3, b3, temps, andOff, latchOff, hHdr, hAnd1, hLoad, hAnd, hmMask, hBr, hLatch,
    _, _, hFndSz, hExitSz, hIdxLt, hValLt, hLimLt, hBaseLt, hMaskLt, hTempsLt,
    hILim, hIBase, hIMask, hValI, hValLim, hValBase, hValMask, hTempsDisj, hDead⟩ :=
    checkScanU64AndNzAt_spec hchk
  refine ⟨hValI.symm, hIdxLt, hValLt, hFndSz, hExitSz, fun s hpc hlen => ?_⟩
  rw [hHdr] at hpc; have hL := step_scanU64_load hcode hpc hlen hTempsLt
    (fun t ht => (hTempsDisj t ht).2.2.1) hLoad
  cases hld : AVM.memLoad s.mem 8 false
      (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
      0xffffffffffffffff with
  | none => rw [hld] at hL; exact hL
  | some w =>
    rw [hld] at hL; obtain ⟨kL, fL, hkLPos, hrunL, hlenL, hfLt2, hpresL⟩ := hL
    have hnotTemps : ∀ slot : Slot, (∀ t ∈ temps, t ≠ slot) →
        AVM.frameGet fL slot = AVM.frameGet s.frame slot := fun slot hne => by
      unfold AVM.frameGet
      exact hpresL slot.toNat fun t ht hEq => hne t ht (UInt16.toNat.inj hEq.symm)
    have hfLMask : AVM.frameGet fL desc.sMask = AVM.frameGet s.frame desc.sMask :=
      hnotTemps desc.sMask fun t ht => (hTempsDisj t ht).2.2.2
    let v := w &&& AVM.frameGet s.frame desc.sMask
    let fAnd := AVM.frameSet fL desc.sVal v
    have handVal : (AVM.frameGet fL a3 &&& AVM.frameGet fL b3) = v := by
      rcases matchCommArg?_spec hmMask with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [hfLt2, hfLMask]
      · rw [hfLt2, hfLMask, UInt64.and_comm]
    let sAnd : AVM.State := { s with pc := fn.entry.toNat + (andOff + 1), frame := fAnd }
    have hsAnd : AVM.step P { s with pc := fn.entry.toNat + andOff, frame := fL } =
        .next sAnd := by
      unfold AVM.step; dsimp only; rw [hcode andOff (Nat.lt_of_succ_lt hAnd1), hAnd]
      dsimp only [Instr.sem, AVM.dstep]; rw [handVal, Nat.add_assoc fn.entry.toNat andOff 1]
    have hlenAnd : fAnd.length = fn.numSlots.toNat := by simp [fAnd, AVM.frameSet, hlenL]
    have hfAndV : AVM.frameGet fAnd desc.sVal = v :=
      frameGet_frameSet_self _ (by rw [hlenL]; exact hValLt)
    have hfAndIdx : AVM.frameGet fAnd desc.sIdx = AVM.frameGet s.frame desc.sIdx := by
      rw [frameGet_set_ne _ hValI.symm]; exact hnotTemps desc.sIdx fun t ht => (hTempsDisj t ht).1
    have hfAndLim : AVM.frameGet fAnd desc.sLim = AVM.frameGet s.frame desc.sLim := by
      rw [frameGet_set_ne _ hValLim.symm]
      exact hnotTemps desc.sLim fun t ht => (hTempsDisj t ht).2.1
    have hfAndBase : AVM.frameGet fAnd desc.sBase = AVM.frameGet s.frame desc.sBase := by
      rw [frameGet_set_ne _ hValBase.symm]
      exact hnotTemps desc.sBase fun t ht => (hTempsDisj t ht).2.2.1
    have hfAndMask : AVM.frameGet fAnd desc.sMask = AVM.frameGet s.frame desc.sMask := by
      rw [frameGet_set_ne _ hValMask.symm]; exact hfLMask
    dsimp only
    by_cases hnz : (w &&& AVM.frameGet s.frame desc.sMask != 0) = true
    · simp only [hnz, ↓reduceIte]
      let sFnd : AVM.State := { s with pc := fn.entry.toNat + desc.foundOff, frame := fAnd }
      have hsBr : AVM.step P sAnd = .next sFnd := by
        unfold AVM.step; dsimp only [sAnd]; rw [hcode (andOff + 1) hAnd1]
        rcases hBr with ⟨foundPc, hJ, heLe, hFndEq, _⟩ | ⟨latchPc, hJ, _, hFndEq, _⟩
        · rcases hJ with hJ | hJ <;>
            (rw [hJ]; dsimp only [Instr.sem, AVM.dstep]; rw [hfAndV];
             simp [v, hnz, sFnd, hFndEq, Nat.add_sub_of_le heLe])
        · rw [hJ]; dsimp only [Instr.sem, AVM.dstep]; rw [hfAndV]
          have hveqF : (v == 0) = false :=
            beq_false_of_ne (bne_iff_ne.mp hnz)
          simp [hveqF, sFnd, hFndEq, Nat.add_assoc]
      refine ⟨kL + 2, sFnd, Nat.add_pos_right kL (by decide), fun r => ?_, rfl, rfl, rfl, rfl,
        hlenAnd, hfAndIdx, hfAndV, fun u _ huV huLive => ?_⟩
      · rw [Nat.add_assoc kL 2 r, hrunL]; exact avm_run_add2 hsAnd hsBr
      · rw [frameSet_getD_ne _ _ _ huV]
        refine hpresL u fun t ht hEq => ?_
        rcases hDead t ht with rfl | ⟨hdF, _⟩
        · exact huV hEq
        · rw [hEq, hdF] at huLive; cases huLive
    · have hnzF : (w &&& AVM.frameGet s.frame desc.sMask != 0) = false :=
        Bool.eq_false_iff.mpr hnz
      have hv0 : v = 0 := by simpa [v, bne_eq_false_iff_eq] using hnzF
      simp only [hnzF, Bool.false_eq_true, ↓reduceIte]
      let sLt : AVM.State := { s with pc := fn.entry.toNat + latchOff, frame := fAnd }
      have hsBr : AVM.step P sAnd = .next sLt := by
        unfold AVM.step; dsimp only [sAnd]; rw [hcode (andOff + 1) hAnd1]
        rcases hBr with ⟨foundPc, hJ, _, _, hLtEq⟩ | ⟨latchPc, hJ, heLe, _, hLtEq⟩
        · rcases hJ with hJ | hJ <;>
            (rw [hJ]; dsimp only [Instr.sem, AVM.dstep]; rw [hfAndV, hv0];
             simp [sLt, hLtEq, Nat.add_assoc])
        · rw [hJ]; dsimp only [Instr.sem, AVM.dstep]; rw [hfAndV, hv0]
          simp [sLt, hLtEq, Nat.add_sub_of_le heLe]
      obtain ⟨kD, hkDPos, hrunD⟩ :=
        step_scanU64_latch hcode hlenAnd hIdxLt hILim hLatch (s := s)
      rw [hfAndIdx, hfAndLim] at hrunD
      let i1 := stepScanIdx desc.idx32 (AVM.frameGet s.frame desc.sIdx)
      let fOut := AVM.frameSet fAnd desc.sIdx i1
      let nextOff := if i1 < AVM.frameGet s.frame desc.sLim then desc.headerOff else desc.exitOff
      have hnextEq : (if i1 < AVM.frameGet s.frame desc.sLim then st else desc.exitOff) =
          nextOff := by rw [← hHdr]
      rw [hnextEq] at hrunD
      let sOut : AVM.State := { s with pc := fn.entry.toNat + nextOff, frame := fOut }
      refine ⟨kL + 2 + kD, sOut, Nat.add_pos_right _ hkDPos, fun r => ?_, rfl, rfl, rfl, rfl,
        by simp [sOut, fOut, AVM.frameSet, hlenAnd],
        frameGet_frameSet_self _ (hlenAnd.symm ▸ hIdxLt),
        by dsimp only [sOut, fOut]; rw [frameGet_set_ne _ hValI, hfAndV, hv0],
        by dsimp only [sOut, fOut]; rw [frameGet_set_ne _ hILim.symm, hfAndLim],
        by dsimp only [sOut, fOut]; rw [frameGet_set_ne _ hIBase.symm, hfAndBase],
        by dsimp only [sOut, fOut]; rw [frameGet_set_ne _ hIMask.symm, hfAndMask],
        fun u _ huI huV huLive => ?_⟩
      · rw [Nat.add_assoc (kL + 2) kD r, Nat.add_assoc kL 2 (kD + r), hrunL,
          avm_run_add2 hsAnd hsBr]
        exact hrunD r
      · rw [frameSet_getD_ne _ _ _ huI, frameSet_getD_ne _ _ _ huV]
        refine hpresL u fun t ht hEq => ?_
        rcases hDead t ht with rfl | ⟨hdF, hdE⟩
        · exact huV hEq
        · rcases huLive with hl | hl
          · rw [hEq, hdF] at hl; cases hl
          · rw [hEq, hdE] at hl; cases hl
private theorem scanU64_tail_equiv {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : ScanU64AndNzDesc} (hc : ScanU64IterContract P fn liveIn desc) :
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
  obtain ⟨hNe, hIdxLt, hValLt, hFndSz, hExitSz, hIter⟩ := hc
  intro n; induction n with
  | zero => intro s _ _ _ hlt hdiff; exact absurd hlt (sk_not_lt_of_sub_zero hdiff)
  | succ m ih =>
    intro s hpc hlen hlimB hlt hdiff
    have h1 := hIter s hpc hlen; dsimp only [scanU64LoopMem64]; rw [ite_eq_left hlt]
    cases hld : AVM.memLoad s.mem 8 false
        (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
        0xffffffffffffffff with
    | none => simp only [hld] at h1 ⊢; exact h1
    | some w =>
      simp only [hld] at h1 ⊢
      by_cases hnz : (w &&& AVM.frameGet s.frame desc.sMask != 0) = true
      · simp only [hnz, ↓reduceIte] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1, hIdx1, hVal1, hLive1⟩ := h1
        exact ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
          frameAgree_set2_scanU64 hNe hIdxLt hValLt hlen hlen1 hFndSz hIdx1 hVal1
            fun u huLt _ huV huLive => hLive1 u huLt huV huLive⟩
      · have hnzF : (w &&& AVM.frameGet s.frame desc.sMask != 0) = false :=
          Bool.eq_false_iff.mpr hnz
        simp only [hnzF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hIdx1, hVal1, hLim1, hBase1, hMask1, hLive1⟩ := h1
        obtain ⟨hstepEq, hinc⟩ := stepScanIdx_eq_add1 (scanIdxNoWrap_of_lt hlimB hlt)
        rw [hstepEq] at hpc1 hIdx1 ⊢; have hsubM : (AVM.frameGet s.frame desc.sLim).toNat -
            (AVM.frameGet s.frame desc.sIdx + 1).toNat = m :=
          hinc.symm ▸ sk_sub_succ_eq hdiff
        cases m with
        | zero =>
          have hnot : ¬ (AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim) :=
            sk_not_lt_of_sub_zero hsubM
          rw [ite_eq_right hnot] at hpc1; dsimp only [scanU64LoopMem64]
          exact ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
            frameAgree_set2_scanU64 hNe hIdxLt hValLt hlen hlen1 hExitSz hIdx1 hVal1
              fun u huLt huI huV huLive => hLive1 u huLt huI huV (Or.inr huLive)⟩
        | succ m' =>
          have hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim :=
            sk_lt_of_sub_succ hsubM
          rw [ite_eq_left hlt1] at hpc1
          have hih := ih s1 hpc1 hlen1 (fun h32 => hLim1.symm ▸ hlimB h32)
            (by rw [hIdx1, hLim1]; exact hlt1) (by rw [hLim1, hIdx1]; exact hsubM)
          rw [hBase1, hMask1, hLim1, hmem1, hIdx1] at hih
          cases hloop : scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
              (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem (m' + 1)
              (AVM.frameGet s.frame desc.sIdx + 1) with
          | none =>
            simp only [hloop] at hih ⊢; obtain ⟨k2, hk2⟩ := hih
            exact ⟨k1 + k2, fun r => by
              rw [Nat.add_assoc (k1 + k2) 1 r, Nat.add_assoc k1 k2 (1 + r), ← Nat.add_assoc k2 1 r,
                hrun1]; exact hk2 r⟩
          | some p2 =>
            obtain ⟨found, iFinal, vFinal⟩ := p2; simp only [hloop] at hih ⊢
            obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := hih
            exact ⟨k1 + k2, s', Nat.add_pos_left hk1Pos k2,
              fun r => by rw [Nat.add_assoc, hrun1, hrun2],
              hpc2, hmem2, hstk2.trans hstk1, hrc2.trans hrc1,
              frameAgree_set2_trans_scanU64 hNe hIdxLt hValLt hlen hlen1 hag2
                fun u huLt huI huV huLive =>
                  hLive1 u huLt huI huV (by cases found; exact Or.inr huLive; exact Or.inl huLive)⟩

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
  have ⟨hNe, hIdxLt, hValLt, hFndSz, hExitSz, hIter⟩ := hc
  have hlimB : desc.idx32 = true → AVM.frameGet s.frame desc.sLim ≤ 0xffffffff := by
    intro h32; unfold scanIdxNoWrap at hnw; simp only [h32, ↓reduceIte] at hnw; exact hnw.2
  have h1 := hIter s hpc hlen
  unfold execScanU64AVM
  cases hld : AVM.memLoad s.mem 8 false
      (scanU64Addr (AVM.frameGet s.frame desc.sBase) (AVM.frameGet s.frame desc.sIdx))
      0xffffffffffffffff with
  | none =>
    simp only [hld] at h1 ⊢; exact ⟨fun _ => h1, fun _ h => by cases h⟩
  | some w0 =>
    simp only [hld] at h1 ⊢
    by_cases hnz : (w0 &&& AVM.frameGet s.frame desc.sMask != 0) = true
    · simp only [hnz, ↓reduceIte, Option.some.injEq] at h1 ⊢
      obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1, _, hVal1, hLive1⟩ := h1
      refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
      subst hsEq; refine ⟨k1, s1, desc.foundOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
        by simp [AVM.frameSet, hlen], hlen1, hFndSz, fun u huLt huLive => ?_⟩
      by_cases huV : u = desc.sVal.toNat
      · rw [list_getD_eq_frameGet _ desc.sVal huV, list_getD_eq_frameGet _ desc.sVal huV,
          frameGet_frameSet_self _ (hlen.symm ▸ hValLt), hVal1]
      · rw [frameSet_getD_ne _ _ _ huV]; exact (hLive1 u huLt huV huLive).symm
    · have hnzF : (w0 &&& AVM.frameGet s.frame desc.sMask != 0) = false :=
        Bool.eq_false_iff.mpr hnz
      simp only [hnzF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
        hIdx1, hVal1, hLim1, hBase1, hMask1, hLive1⟩ := h1
      obtain ⟨hstepEq, _⟩ := stepScanIdx_eq_add1 hnw; rw [hstepEq] at hpc1 hIdx1 ⊢
      by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · simp only [hlt1, ↓reduceIte] at hpc1 ⊢
        have htail := scanU64_tail_equiv hc
          ((AVM.frameGet s1.frame desc.sLim).toNat - (AVM.frameGet s1.frame desc.sIdx).toNat)
          s1 hpc1 hlen1 (fun h32 => hLim1.symm ▸ hlimB h32)
          (by rw [hIdx1, hLim1]; exact hlt1) rfl
        rw [hBase1, hMask1, hLim1, hmem1, hIdx1] at htail
        cases hloop : scanU64LoopMem64 desc.idx32 (AVM.frameGet s.frame desc.sBase)
            (AVM.frameGet s.frame desc.sMask) (AVM.frameGet s.frame desc.sLim) s.mem
            ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
            (AVM.frameGet s.frame desc.sIdx + 1) with
        | none =>
          simp only [hloop] at htail ⊢; refine ⟨fun _ => ?_, fun _ h => by cases h⟩
          obtain ⟨k2, hk2⟩ := htail; exact ⟨k1 + k2, fun r => by
            rw [Nat.add_assoc (k1 + k2) 1 r, Nat.add_assoc k1 k2 (1 + r), ← Nat.add_assoc k2 1 r,
              hrun1]; exact hk2 r⟩
        | some p2 =>
          obtain ⟨found, iFinal, vFinal⟩ := p2; simp only [hloop, Option.some.injEq] at htail ⊢
          refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
          subst hsEq; obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := htail
          exact ⟨k1 + k2, s', if found then desc.foundOff else desc.exitOff,
            Nat.add_pos_left hk1Pos k2, fun r => by rw [Nat.add_assoc, hrun1, hrun2],
            rfl, hpc2, hmem2, hstk2.trans hstk1, hrc2.trans hrc1,
            frameAgree_set2_trans_scanU64 hNe hIdxLt hValLt hlen hlen1 hag2
              fun u huLt huI huV huLive =>
                hLive1 u huLt huI huV (by cases found; exact Or.inr huLive; exact Or.inl huLive)⟩
      · simp only [hlt1, ↓reduceIte, Option.some.injEq] at hpc1 ⊢
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
        subst hsEq; exact ⟨k1, s1, desc.exitOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
          frameAgree_set2_scanU64 hNe hIdxLt hValLt hlen hlen1 hExitSz hIdx1 hVal1
            fun u huLt huI huV huLive => hLive1 u huLt huI huV (Or.inr huLive)⟩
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
  have hIdxLt : desc.sIdx.toNat < s.frame.length :=
    hlen.symm ▸ (checkScanU64AndNzAt_contract hcode hchk).2.1
  obtain ⟨k, s', exitOff, hkPos, hrun, hpcE, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkScanU64AndNzAt_sound hwf hfn hslice hchk hpc hlen hnw).2 sExec hexec
  obtain ⟨nextOff, hfr, hpcF⟩ := execScanU64Frame_refines_AVM href hIdxLt hexec hbds
  have hoffEq : nextOff = exitOff := Nat.add_left_cancel (hpcF.symm.trans hpcE); subst hoffEq
  obtain ⟨_, _, _, _, _, hmemE, hstkE, hrcE, _⟩ := scanU64AndNz_refines_execAVM href hexec hbds
  exact ⟨k, s', nextOff, hkPos, hrun, hfr, hpc'.trans hpcE, hmem'.trans hmemE,
    hstk'.trans hstkE, hrc'.trans hrcE, hag⟩

/-! ## 4. Shared `scanU32EqRot` Loop Soundness (`<= std3`) -/
private theorem sk_shl0_u32_ld4 {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (ld4 mem off h hsz <<< (0 : UInt8).toUInt64) &&& 0xffffffff = ld4 mem off h hsz := by
  have h0 : (0 : UInt8).toUInt64 = 0 := rfl
  rw [h0, show ld4 mem off h hsz <<< (0 : UInt64) = ld4 mem off h hsz from by
    apply UInt64.toNat.inj; rw [UInt64.toNat_shiftLeft]
    simp [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]]
  unfold ld4; apply UInt64.toNat.inj
  have hlt : (mem.ugetUInt32LE off h).toNat < 2 ^ 32 := UInt32.toNat_lt _
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64]
  change _ &&& (2 ^ 32 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
private abbrev sk_frameLiveAgree_of_getSlotD := @frameLiveAgree_of_getSlotD
private def SkEqRotCoreOut (P : Prog) (fn : FnInfo) (sIdx t0 : Slot) (postInc : Bool)
    (foundOff exitOff : Nat) (pcC : USize) (hiC mem : ByteArray) (res : Bool × UInt64) : Prop :=
  ∃ pcEnd hiEnd,
    pcEnd.toNat = fn.entry.toNat + (if res.1 then foundOff else exitOff) ∧
    LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hiC.size ∧
    getSlotD hiEnd sIdx = (if res.1 && postInc then res.2 + 1 else res.2) ∧
    (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiEnd s = getSlotD hiC s)
private def SkEqRot1Iter (P : Prog) (fn : FnInfo) (st foundOff hiSz : Nat)
    (sIdx sLim sBase sTarget t0 : Slot) (idx32 postInc : Bool) (mem : ByteArray)
    (hsz : mem.size < USize.size) : Prop :=
  ∀ (pcC : USize) (hiC : ByteArray),
    hiC.size = hiSz → pcC.toNat = fn.entry.toNat + st →
    scanIdxNoWrap idx32 (getSlotD hiC sIdx) (getSlotD hiC sLim) →
    ∀ (hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 < mem.size),
    let iC := getSlotD hiC sIdx
    let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
    ((vC == getSlotD hiC sTarget) = true →
      ∃ pcN hiN, pcN.toNat = fn.entry.toNat + foundOff ∧ LocalSteps P pcC hiC mem pcN hiN mem ∧
        hiN.size = hiSz ∧ getSlotD hiN sIdx = (if postInc then iC + 1 else iC) ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiN s = getSlotD hiC s)) ∧
    ((vC == getSlotD hiC sTarget) = false →
      ∃ pcN hiN, pcN.toNat = fn.entry.toNat + (if iC + 1 < getSlotD hiC sLim then st else st + 4) ∧
        LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hiSz ∧
        getSlotD hiN sIdx = iC + 1 ∧ getSlotD hiN sLim = getSlotD hiC sLim ∧
        getSlotD hiN sBase = getSlotD hiC sBase ∧ getSlotD hiN sTarget = getSlotD hiC sTarget ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ t0 → getSlotD hiN s = getSlotD hiC s))
private theorem checkScanU32EqRot_core {P : Prog} {fn : FnInfo} {st foundOff : Nat}
    {sIdx sLim sBase sTarget t0 : Slot} {idx32 postInc : Bool} {hiSz : Nat} {mem : ByteArray}
    {vLim vBase vTgt : UInt64} (hsz : mem.size < USize.size)
    (hfitT : vBase.toNat + vLim.toNat * 4 ≤ mem.size)
    (hlim32 : idx32 = true → vLim ≤ 0xffffffff)
    (h1Iter : SkEqRot1Iter P fn st foundOff hiSz sIdx sLim sBase sTarget t0 idx32 postInc mem hsz) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
      hiC.size = hiSz → pcC.toNat = fn.entry.toNat + st →
      getSlotD hiC sLim = vLim → getSlotD hiC sBase = vBase → getSlotD hiC sTarget = vTgt →
      getSlotD hiC sIdx < vLim → vLim.toNat - (getSlotD hiC sIdx).toNat = n →
      SkEqRotCoreOut P fn sIdx t0 postInc foundOff (st + 4) pcC hiC mem
        (scanU32ShlEqCore vBase vTgt 0xffffffff vLim 0 mem hsz hfitT (getSlotD hiC sIdx)) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ hltC hdiff; exact absurd hltC (sk_not_lt_of_sub_zero hdiff)
  | succ m ih =>
    intro pcC hiC hszC hpcC hLimC hBaseC hTgtC hltC hdiff
    have hnwC := scanIdxNoWrap_of_lt (fun h => hLimC.symm ▸ hlim32 h) (hLimC.symm ▸ hltC)
    have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
        mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfitT hsz hltC
    have hcIt := h1Iter pcC hiC hszC hpcC hnwC hfitC
    have hldEq : ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
        hfitC hsz = ld4 mem (scanU32Addr vBase (getSlotD hiC sIdx)).toUSize
        (scanRange4_addr_ok hfitT hsz hltC) hsz := ld4_off_congr (by rw [hBaseC]) hfitC _
    unfold SkEqRotCoreOut; rw [scanU32ShlEqCore_eq_unfold]
    simp only [hltC, ↓reduceDIte, sk_shl0_u32_ld4]
    by_cases hh : (ld4 mem (scanU32Addr vBase (getSlotD hiC sIdx)).toUSize
        (scanRange4_addr_ok hfitT hsz hltC) hsz == vTgt) = true
    · have hhC : (ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
          hfitC hsz == getSlotD hiC sTarget) = true := by simpa [hldEq, hTgtC] using hh
      simp only [hh, ↓reduceIte, Bool.true_and]
      obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hPN⟩ := hcIt.1 hhC
      exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC.symm, hIN, hPN⟩
    · have hhF : (ld4 mem (scanU32Addr vBase (getSlotD hiC sIdx)).toUSize
          (scanRange4_addr_ok hfitT hsz hltC) hsz == vTgt) = false := Bool.eq_false_iff.mpr hh
      have hhCF : (ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
          hfitC hsz == getSlotD hiC sTarget) = false := by simpa [hldEq, hTgtC] using hhF
      simp only [hhF, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hLN, hBN, hTN, hPN⟩ := hcIt.2 hhCF
      have hinc := (stepScanIdx_eq_add1 hnwC).2
      have hsubM : vLim.toNat - (getSlotD hiC sIdx + 1).toNat = m :=
        hinc.symm ▸ sk_sub_succ_eq hdiff
      cases m with
      | zero =>
        have heqL : getSlotD hiC sIdx + 1 = vLim :=
          UInt64.toNat_inj.mp (Nat.le_antisymm (hinc ▸ hltC) (Nat.sub_eq_zero_iff_le.mp hsubM))
        have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hiC sLim) := by
          rw [hLimC, heqL]; exact UInt64.lt_irrefl _
        simp only [hnlt, ↓reduceIte] at hpcN; rw [scanU32ShlEqCore_eq_unfold]
        simp only [show ¬ (getSlotD hiC sIdx + 1 < vLim) from by
          rw [heqL]; exact UInt64.lt_irrefl _, ↓reduceDIte]
        exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC.symm, hIN, hPN⟩
      | succ m' =>
        have hltN : getSlotD hiC sIdx + 1 < vLim := sk_lt_of_sub_succ hsubM
        have hltNC : getSlotD hiC sIdx + 1 < getSlotD hiC sLim := hLimC.symm ▸ hltN
        simp only [hltNC, ↓reduceIte] at hpcN
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hPE⟩ := ih pcN hiN hszN hpcN (hLN.trans hLimC)
          (hBN.trans hBaseC) (hTN.trans hTgtC) (hIN.symm ▸ hltN) (hIN.symm ▸ hsubM)
        rw [hIN] at hpcE hIE
        exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE.trans (hszN.trans hszC.symm), hIE,
          fun s hI h0 => (hPE s hI h0).trans (hPN s hI h0)⟩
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
    unfold scanU32ShlEq at hrun; obtain ⟨hBdsChk, hrun⟩ := sk_dite_some_elim hrun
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
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (if found then foundOff else st + 4) ∧
          PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
          FrameLiveAgree fn.numSlots (liveIn.getD (if found then foundOff else st + 4) #[])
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
        exact hPE s hI fun h => by
          subst h; cases found <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlv
          · rw [ht0Ex] at hlv; cases hlv
          · rw [ht0Fnd] at hlv; cases hlv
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
      obtain ⟨rfl, rfl⟩ := hrun; obtain ⟨pcN, hiN, hpcN, hst0, hszN, hIN, hPN⟩ := h0Iter.1 hhit0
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
        have hfitT := scanRange4OkU64_fit hsz hlt1' hBdsParts.2.2
        have hmain := checkScanU32EqRot_core hsz hfitT hlim32 h1Iter _ pc1 hi1 hsz1 hpc1 hL1 hB1 hT1
          (hI1.symm ▸ hlt1') rfl
        have hresEq : scanU32ShlEqCore (getSlotD hi sBase) (getSlotD hi sTarget) 0xffffffff
            (getSlotD hi sLim) 0 mem hsz hfitT (getSlotD hi1 sIdx) = (found, iFinal) := by
          rw [hI1]
          simp only [getSlotD_eq hOkBase hhi, getSlotD_eq hOkTgt hhi, getSlotD_eq hOkLim hhi,
            getSlotD_eq hOkIdx hhi]
          exact hrun
        rw [hresEq] at hmain
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hPE⟩ := hmain
        exact hfinish pcE hiE hpcE (hst0.trans hst2) (hszE.trans hsz1) hIE
          (fun s hI h0 => (hPE s hI h0).trans (hP1 s hI h0))
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq] at hrun; obtain ⟨rfl, rfl⟩ := hrun
        have hlt1' : ¬ (getSlotD hi sIdx + 1 < getSlotD hi sLim) := by
          rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]; exact hlt1
        simp only [hlt1', ↓reduceIte] at hpc1; exact hfinish pc1 hi1 hpc1 hst0 hsz1 (by
          dsimp only [iOut]; rw [hI1, getSlotD_eq hOkIdx hhi]; simp) hP1

/-! ## 5. Strided `scanU32AndNz` (`ScanU32ShlEqDesc.isAndNz`) Soundness (`<= std3`) -/
public theorem sk_isAndNz_false_of_lt64 {d : ScanU32ShlEqDesc} (h : d.sh.toNat < 64) :
    d.isAndNz = false := by
  unfold ScanU32ShlEqDesc.isAndNz
  rw [bne_eq_false_iff_eq]; apply UInt8.toNat_inj.mp; rw [UInt8.toNat_and, UInt8.toNat_zero]
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k = 7
  · subst hk
    rw [Nat.testBit_lt_two_pow (Nat.lt_trans h (by decide : 64 < 2 ^ 7)), Bool.false_and]
  · have h128 : (UInt8.toNat 0x80).testBit k = false := by
      change (2 ^ 7).testBit k = false; rw [Nat.testBit_two_pow]; simp [Ne.symm hk]
    rw [h128, Bool.and_false]
public abbrev sk_ld4_and_u32Max := @ld4_and_u32Max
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
  have hlt128 : stride.toNat < 2 ^ 7 := Nat.lt_of_le_of_lt h (by decide)
  have hu8 : stride.toUInt8.toNat = stride.toNat := by
    rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (Nat.lt_trans hlt128 (by decide))]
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
        change (2 ^ 7).testBit k = false
        rw [Nat.testBit_two_pow, decide_eq_false (Nat.ne_of_gt hk7)]
      have h127 : (UInt8.toNat 0x7f).testBit k = true := by
        change (2 ^ 7 - 1).testBit k = true; rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk7
      rw [h128, h127, Bool.false_or, Bool.and_true]
    · have h127 : (UInt8.toNat 0x7f).testBit k = false := by
        change (2 ^ 7 - 1).testBit k = false; rw [Nat.testBit_two_pow_sub_one]; simp [hk7]
      have hst : stride.toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt128
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk7)))
      rw [h127, hst, Bool.and_false]
private theorem sk_andNz_maskSh_props (imm : UInt64) (sVal : Slot) :
    let mask32 := imm &&& 0xffffffff
    let m := mask32 ||| (sVal.toUInt64 <<< 32)
    m &&& 0xffffffff = mask32 ∧ (m >>> 32).toUInt16 = sVal := by
  dsimp only; have hm32Lt : (imm &&& 0xffffffff).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_and]; change (imm.toNat &&& (2 ^ 32 - 1)) < 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hsLt : sVal.toNat < 2 ^ 16 := sVal.toNat_lt
  have hshNat : (sVal.toUInt64 <<< 32).toNat = sVal.toNat <<< 32 := by
    rw [UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64]
    change (sVal.toNat <<< 32) % 2 ^ 64 = sVal.toNat <<< 32
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hsLt (by decide : 0 < 2 ^ 32)) (by decide))
  constructor
  · apply UInt64.toNat.inj
    rw [UInt64.toNat_and, UInt64.toNat_or, hshNat]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    by_cases hk : k < 32
    · have hlow : (sVal.toNat <<< 32).testBit k = false := by
        rw [Nat.testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hk), Bool.false_and]
      have hones : (0xffffffff : UInt64).toNat.testBit k = true := by
        change (2 ^ 32 - 1).testBit k = true
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
      rw [hlow, hones, Bool.or_false, Bool.and_true]
    · have hones : (0xffffffff : UInt64).toNat.testBit k = false := by
        change (2 ^ 32 - 1).testBit k = false; rw [Nat.testBit_two_pow_sub_one]; simp [hk]
      have hm : (imm &&& 0xffffffff).toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm32Lt
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
      rw [hones, hm, Bool.and_false]
  · apply UInt16.toNat.inj
    rw [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, UInt64.toNat_or, hshNat]
    change (((imm &&& 0xffffffff).toNat ||| (sVal.toNat <<< 32)) >>> 32) % 2 ^ 16 = sVal.toNat
    have hshrEq : (((imm &&& 0xffffffff).toNat ||| (sVal.toNat <<< 32)) >>> 32) = sVal.toNat := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_shiftRight, Nat.testBit_or]
      have hm : (imm &&& 0xffffffff).toNat.testBit (32 + k) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm32Lt
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 32 k)))
      have hs : (sVal.toNat <<< 32).testBit (32 + k) = sVal.toNat.testBit k := by
        rw [Nat.testBit_shiftLeft]; simp
      rw [hm, hs, Bool.false_or]
    rw [hshrEq, Nat.mod_eq_of_lt hsLt]
public abbrev SkCode := SliceCode
public abbrev sk_step_ld4x := @kp_step_ld4x0
private abbrev sk_step_jtst := @kp_step_jtst
private abbrev sk_step_addI := @kp_step_addI
public abbrev sk_step_jult := @kp_step_jult
public abbrev sk_step_incjlt := @kp_step_incjlt
private theorem sk_step_jntst {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {a : Slot} {imm : UInt64} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.jntst a imm tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if (getSlotD hi a &&& imm) == 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_br hwf hcode hins hpc hnext hsz hhi rfl ha
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi])
private theorem sk_stride_mask_eq {idx32 : Bool} {maskIdx i stride : UInt64}
    (hm : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32)
    (hnw : i.toNat + stride.toNat < if idx32 then 2 ^ 32 else 2 ^ 64) :
    (i + stride) &&& maskIdx = i + stride := by
  by_cases h1 : maskIdx == 0xffffffff
  · have hEq : maskIdx = 0xffffffff := beq_iff_eq.mp h1
    simp only [h1, ↓reduceIte, Option.some.injEq] at hm; subst idx32; subst hEq
    simp only [↓reduceIte] at hnw; have ha : (i + stride).toNat = i.toNat + stride.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hnw (by decide))]
    exact u64_and_u32Max_of_lt (ha.symm ▸ hnw)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
    by_cases h2 : maskIdx == 0xffffffffffffffff
    · have hEq : maskIdx = 0xffffffffffffffff := beq_iff_eq.mp h2
      subst hEq; exact u64_and_allOnes_eq _
    · simp [h2] at hm
private def SkAndNzCoreOut (P : Prog) (fn : FnInfo) (sIdx sVal : Slot) (foundOff exitOff : Nat)
    (vBase vLim : UInt64) (pcC : USize) (hiC mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitT : vBase.toNat + vLim.toNat * 4 ≤ mem.size) (iF : UInt64) : Prop :=
  ∃ pcEnd hiEnd,
    pcEnd.toNat = fn.entry.toNat + (if iF < vLim then foundOff else exitOff) ∧
    LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hiC.size ∧
    getSlotD hiEnd sIdx = iF ∧
    (∀ hF : iF < vLim, getSlotD hiEnd sVal =
      ld4 mem (scanU32Addr vBase iF).toUSize (scanRange4_addr_ok hfitT hsz hF) hsz) ∧
    (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiEnd s = getSlotD hiC s)
private def SkAndNz1Iter (P : Prog) (fn : FnInfo) (st foundOff exitOff hiSz : Nat)
    (sIdx sLim sBase sVal : Slot) (stride imm : UInt64) (idx32 : Bool) (mem : ByteArray)
    (hsz : mem.size < USize.size) : Prop :=
  ∀ (pcC : USize) (hiC : ByteArray),
    hiC.size = hiSz → pcC.toNat = fn.entry.toNat + st →
    (getSlotD hiC sIdx).toNat + stride.toNat < (if idx32 then 2 ^ 32 else 2 ^ 64) →
    ∀ (hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 < mem.size),
    let iC := getSlotD hiC sIdx
    let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
    (((vC &&& imm) != 0) = true →
      ∃ pcN hiN, pcN.toNat = fn.entry.toNat + foundOff ∧ LocalSteps P pcC hiC mem pcN hiN mem ∧
        hiN.size = hiSz ∧ getSlotD hiN sIdx = iC ∧ getSlotD hiN sVal = vC ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiN s = getSlotD hiC s)) ∧
    (((vC &&& imm) != 0) = false →
      ∃ pcN hiN,
        pcN.toNat = fn.entry.toNat + (if iC + stride < getSlotD hiC sLim then st else exitOff) ∧
        LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hiSz ∧
        getSlotD hiN sIdx = iC + stride ∧ getSlotD hiN sLim = getSlotD hiC sLim ∧
        getSlotD hiN sBase = getSlotD hiC sBase ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiN s = getSlotD hiC s))
private theorem checkScanU32AndNzRot_core {P : Prog} {fn : FnInfo} {st foundOff exitOff : Nat}
    {sIdx sLim sBase sVal : Slot} {stride imm : UInt64} {idx32 : Bool} {hiSz : Nat}
    {mem : ByteArray} {vLim vBase : UInt64}
    (hsz : mem.size < USize.size) (hfitT : vBase.toNat + vLim.toNat * 4 ≤ mem.size)
    (hStrPos : 0 < stride.toNat) (hLimAdd : vLim.toNat + stride.toNat < 2 ^ 64)
    (hnwOfLt : ∀ iC : UInt64, iC < vLim →
      iC.toNat + stride.toNat < if idx32 then 2 ^ 32 else 2 ^ 64)
    (h1Iter : SkAndNz1Iter P fn st foundOff exitOff hiSz sIdx sLim sBase sVal stride imm idx32 mem
      hsz) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
      hiC.size = hiSz → pcC.toNat = fn.entry.toNat + st →
      getSlotD hiC sLim = vLim → getSlotD hiC sBase = vBase →
      getSlotD hiC sIdx < vLim → vLim.toNat - (getSlotD hiC sIdx).toNat ≤ n →
      SkAndNzCoreOut P fn sIdx sVal foundOff exitOff vBase vLim pcC hiC mem hsz hfitT
        (scanU32AndNzIdxFast vBase (imm &&& 0xffffffff) stride vLim hStrPos hLimAdd mem hsz hfitT
          (getSlotD hiC sIdx)) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ hltC hle
            exact absurd hltC (sk_not_lt_of_sub_zero (Nat.le_zero.mp hle))
  | succ m ih =>
    intro pcC hiC hszC hpcC hLimC hBaseC hltC hle
    have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
        mem.size := by rw [hBaseC]; exact scanRange4_addr_ok hfitT hsz hltC
    have hcIt := h1Iter pcC hiC hszC hpcC (hnwOfLt _ hltC) hfitC
    have hldEq : ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
        hfitC hsz = ld4 mem (scanU32Addr vBase (getSlotD hiC sIdx)).toUSize
        (scanRange4_addr_ok hfitT hsz hltC) hsz := ld4_off_congr (by rw [hBaseC]) hfitC _
    unfold SkAndNzCoreOut; rw [scanU32AndNzIdxFast.eq_1]; simp only [hltC, ↓reduceDIte]
    by_cases hh : ((ld4 mem (scanU32Addr vBase (getSlotD hiC sIdx)).toUSize
        (scanRange4_addr_ok hfitT hsz hltC) hsz &&& (imm &&& 0xffffffff)) != 0) = true
    · have hhC : ((ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
          hfitC hsz &&& imm) != 0) = true := by rw [hldEq]; rwa [sk_ld4_and_mask32] at hh
      simp only [hh, ↓reduceIte, hltC]
      obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hVN, hPN⟩ := hcIt.1 hhC
      exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC.symm, hIN, fun _ => hVN.trans hldEq, hPN⟩
    · have hhF : ((ld4 mem (scanU32Addr vBase (getSlotD hiC sIdx)).toUSize
          (scanRange4_addr_ok hfitT hsz hltC) hsz &&& (imm &&& 0xffffffff)) != 0) = false :=
        Bool.eq_false_iff.mpr hh
      have hhCF : ((ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
          hfitC hsz &&& imm) != 0) = false := by rw [hldEq]; rwa [sk_ld4_and_mask32] at hhF
      simp only [hhF, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hLN, hBN, hPN⟩ := hcIt.2 hhCF
      have hinc : (getSlotD hiC sIdx + stride).toNat =
          (getSlotD hiC sIdx).toNat + stride.toNat := by
        rw [UInt64.toNat_add]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hltC _) hLimAdd)
      by_cases hNext : getSlotD hiC sIdx + stride < vLim
      · have hNextC : getSlotD hiC sIdx + stride < getSlotD hiC sLim := hLimC.symm ▸ hNext
        simp only [hNextC, ↓reduceIte] at hpcN
        have hdec : vLim.toNat - (getSlotD hiN sIdx).toNat ≤ m := by
          rw [hIN, hinc, ← Nat.sub_sub]; exact Nat.le_of_lt_succ
            (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt hltC) hStrPos) hle)
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hVE, hPE⟩ := ih pcN hiN hszN hpcN
          (hLN.trans hLimC) (hBN.trans hBaseC) (hIN.symm ▸ hNext) hdec
        rw [hIN] at hpcE hIE hVE
        exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE.trans (hszN.trans hszC.symm), hIE, hVE,
          fun s hI hV => (hPE s hI hV).trans (hPN s hI hV)⟩
      · have hNextC : ¬ (getSlotD hiC sIdx + stride < getSlotD hiC sLim) := by
          rw [hLimC]; exact hNext
        simp only [hNextC, ↓reduceIte] at hpcN
        rw [scanU32AndNzIdxFast.eq_1]; simp only [hNext, ↓reduceDIte, ↓reduceIte]
        exact ⟨pcN, hiN, hpcN, hst1, hszN.trans hszC.symm, hIN, fun hF => False.elim hF, hPN⟩
private theorem checkScanU32AndNzRot_loop {P : Prog} {fn : FnInfo}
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
    (h1Iter : SkAndNz1Iter P fn st foundOff exitOff hi.size sIdx sLim sBase sVal stride imm idx32
      mem hsz)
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
  have hshP := sk_andNz_sh_props hStride.2; have hmsP := sk_andNz_maskSh_props imm sVal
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
    intro b hb v; have hEq : ∀ (s1 s2 : Slot) (hs : s1 = s2) (h1 : s1.toNat * 8 + 7 < hi.size)
        (h2 : s2.toNat * 8 + 7 < hi.size),
        (frameSetSzHi hi.size hhi b hb s1 v h1).1 = (frameSetSzHi hi.size hhi b hb s2 v h2).1 :=
      fun _ _ hs _ _ => by subst hs; rfl
    exact hEq _ _ hmsP.2 hOkVal' hOkVal
  let mask32 := imm &&& 0xffffffff
  cases hrun : scanU32AndNz idx32 stride mask32 (Frame.get hi sIdx hOkIdx hhi)
      (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi) mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    rcases res with ⟨found, iFinal, vFinal⟩
    rw [hrun] at hexec; dsimp only at hexec; unfold scanU32AndNz at hrun
    obtain ⟨hBdsChk, hrun⟩ := sk_dite_some_elim hrun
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
        iC.toNat + stride.toNat < if idx32 then 2 ^ 32 else 2 ^ 64 := fun iC hlt => by
      by_cases h32 : idx32 = true <;> simp only [h32, Bool.false_eq_true, ↓reduceIte]
      · exact Nat.lt_trans (Nat.add_lt_add_right hlt _) (hsw.2.2.2.2 h32).2
      · exact Nat.lt_trans (Nat.add_lt_add_right hlt _) hsw.2.2.2.1
    have hnw0 : (getSlotD hi sIdx).toNat + stride.toNat < if idx32 then 2 ^ 32 else 2 ^ 64 := by
      cases h32 : idx32; exact hsw.2.2.1; exact (hsw.2.2.2.2 h32).1
    have hfinishFnd : ∀ (pcEnd : USize) (hiEnd : ByteArray),
        nextOff = foundOff →
        hi' = (frameSetSzHi hi.size hhi
          (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).1
          (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).2 sVal vFinal hOkVal).1 →
        pcEnd.toNat = fn.entry.toNat + foundOff → LocalSteps P pc hi mem pcEnd hiEnd mem →
        hiEnd.size = hi.size → getSlotD hiEnd sIdx = iFinal → getSlotD hiEnd sVal = vFinal →
        (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiEnd s = getSlotD hi s) →
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
          PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
          FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
      intro pcEnd hiEnd hnx hhi'Eq hpcE hstE hszE hIE hVE hPE; subst hnx; subst hhi'Eq
      let r1 := frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx
      let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 sVal vFinal hOkVal
      refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
        sk_frameLiveAgree_of_getSlotD hFndSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r2.2]; exact hns) (by rw [r2.2]; exact hhi) fun s _ _ => ?_⟩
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
        nextOff = exitOff → hi' = (frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx).1 →
        pcEnd.toNat = fn.entry.toNat + exitOff → LocalSteps P pc hi mem pcEnd hiEnd mem →
        hiEnd.size = hi.size → getSlotD hiEnd sIdx = iFinal →
        (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiEnd s = getSlotD hi s) →
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
          PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
          FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
      intro pcEnd hiEnd hnx hhi'Eq hpcE hstE hszE hIE hPE; subst hnx; subst hhi'Eq
      let r1 := frameSetSzHi hi.size hhi hi rfl sIdx iFinal hOkIdx
      refine ⟨pcEnd, hiEnd, hpcE, hstE.toPackedStepRel hbank,
        sk_frameLiveAgree_of_getSlotD hExSz (by rw [hszE]; exact hns) (by rw [hszE]; exact hhi)
          (by rw [r1.2]; exact hns) (by rw [r1.2]; exact hhi) fun s _ hlv => ?_⟩
      dsimp only [r1, frameSetSzHi]
      by_cases hI : s = sIdx
      · subst hI; rw [hIE, getSlotD_set_same hOkIdx hhi]
      · rw [getSlotD_set_ne hOkIdx hhi hI]
        exact hPE s hI fun h => by subst h; rw [hValEx] at hlv; cases hlv
    have hfit0 := scanAddr4OkU64_lt hsz hBdsParts.2.1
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
      rcases hexec with ⟨hnext, hhiEq⟩; rw [hsetValEq] at hhiEq
      obtain ⟨pcN, hiN, hpcN, hst0, hszN, hIN, hVN, hPN⟩ := h0Iter.1 hhit0
      exact hfinishFnd pcN hiN hnext.symm hhiEq.symm hpcN hst0 hszN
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
        have hfitT := scanRange4OkU64_fit hsz hlt1' hBdsParts.2.2
        have hmain := checkScanU32AndNzRot_core hsz hfitT hsw.1 hsw.2.2.2.1 hnwOfLt h1Iter
          _ pc1 hi1 hsz1 hpc1 hL1 hB1 (hI1.symm ▸ hlt1') (Nat.le_refl _)
        have hfastEq : ∀ p1 p2 pSz p3,
            scanU32AndNzIdxFast (Frame.get hi sBase hOkBase hhi) mask32 stride
              (Frame.get hi sLim hOkLim hhi) p1 p2 mem pSz p3
              (Frame.get hi sIdx hOkIdx hhi + stride) =
            scanU32AndNzIdxFast (getSlotD hi sBase) mask32 stride (getSlotD hi sLim)
              hsw.1 hsw.2.2.2.1 mem hsz hfitT (getSlotD hi1 sIdx) := by
          intro _ _ _ _; rw [hI1]
          simp only [getSlotD_eq hOkBase hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkIdx hhi]
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hVE, hPE⟩ := hmain
        have hltF_iff : ∀ p1 p2 pSz p3,
            (scanU32AndNzIdxFast (Frame.get hi sBase hOkBase hhi) mask32 stride
              (Frame.get hi sLim hOkLim hhi) p1 p2 mem pSz p3
              (Frame.get hi sIdx hOkIdx hhi + stride) < Frame.get hi sLim hOkLim hhi) ↔
            (scanU32AndNzIdxFast (getSlotD hi sBase) mask32 stride (getSlotD hi sLim)
              hsw.1 hsw.2.2.2.1 mem hsz hfitT (getSlotD hi1 sIdx) < getSlotD hi sLim) := by
          intro p1 p2 pSz p3; rw [hfastEq p1 p2 pSz p3, ← getSlotD_eq hOkLim hhi]
        by_cases hltF : scanU32AndNzIdxFast (getSlotD hi sBase) mask32 stride (getSlotD hi sLim)
            hsw.1 hsw.2.2.2.1 mem hsz hfitT (getSlotD hi1 sIdx) < getSlotD hi sLim
        · have hltF' : ∀ p1 p2 pSz p3,
              scanU32AndNzIdxFast (Frame.get hi sBase hOkBase hhi) mask32 stride
                (Frame.get hi sLim hOkLim hhi) p1 p2 mem pSz p3
                (Frame.get hi sIdx hOkIdx hhi + stride) < Frame.get hi sLim hOkLim hhi :=
            fun p1 p2 pSz p3 => (hltF_iff p1 p2 pSz p3).mpr hltF
          simp only [hltF', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, hiFEq, hvEq⟩
          dsimp only [mask32] at hltF; simp only [hltF, ↓reduceIte] at hpcE
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
          rcases hexec with ⟨hnext, hhiEq⟩; rw [hsetValEq] at hhiEq
          have hvEq' : getSlotD hiE sVal = vFinal := by
            rw [hVE hltF, ← hvEq]
            exact ld4_off_congr (by rw [hfastEq, ← getSlotD_eq hOkBase hhi]) _ _
          exact hfinishFnd pcE hiE hnext.symm hhiEq.symm hpcE (hst0.trans hst2) (hszE.trans hsz1)
            (hIE.trans ((hfastEq _ _ _ _).symm.trans hiFEq)) hvEq'
            (fun s hI hV => (hPE s hI hV).trans (hP1 s hI hV))
        · have hltF' : ∀ p1 p2 pSz p3,
              ¬ (scanU32AndNzIdxFast (Frame.get hi sBase hOkBase hhi) mask32 stride
                (Frame.get hi sLim hOkLim hhi) p1 p2 mem pSz p3
                (Frame.get hi sIdx hOkIdx hhi + stride) < Frame.get hi sLim hOkLim hhi) :=
            fun p1 p2 pSz p3 => mt (hltF_iff p1 p2 pSz p3).mp hltF
          simp only [hltF', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, hiFEq, rfl⟩
          dsimp only [mask32] at hltF; simp only [hltF, ↓reduceIte] at hpcE
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
          rcases hexec with ⟨hnext, hhiEq⟩
          exact hfinishEx pcE hiE hnext.symm hhiEq.symm hpcE (hst0.trans hst2) (hszE.trans hsz1)
            (hIE.trans ((hfastEq _ _ _ _).symm.trans hiFEq))
            (fun s hI hV => (hPE s hI hV).trans (hP1 s hI hV))
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hexec
        rcases hexec with ⟨hnext, hhiEq⟩
        have hlt1' : ¬ (getSlotD hi sIdx + stride < getSlotD hi sLim) := by
          rw [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]; exact hlt1
        simp only [hlt1', ↓reduceIte] at hpc1
        exact hfinishEx pc1 hi1 hnext.symm hhiEq.symm hpc1 hst0 hsz1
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
  unfold mkScanU32AndNzDesc at h; dsimp only at h; obtain ⟨hc, h⟩ := sk_ite_some_elim h
  have hd := Option.some.inj h; exact sk_ba6 hc fun h1 h13 h14 h15 h16 h17 =>
    sk_ba6 h1 fun h2 h8 h9 h10 h11 h12 =>
    sk_ba6 h2 fun h3 h4 h5 h6 h7 h7b =>
    sk_ba2 h3 fun h3' _ => sk_ba2 h3' fun h0 h1' =>
    ⟨⟨of_decide_eq_true h0, of_decide_eq_true h1'⟩,
      of_decide_eq_true h4, of_decide_eq_true h5,
      beq_iff_eq.mp h6, beq_iff_eq.mp h7,
      of_decide_eq_true h7b, of_decide_eq_true h8, of_decide_eq_true h9, of_decide_eq_true h10,
      bne_iff_ne.mp h11, bne_iff_ne.mp h12, bne_iff_ne.mp h13,
      bne_iff_ne.mp h14, bne_iff_ne.mp h15, bne_iff_ne.mp h16,
      sk_not_false h17, hd.symm⟩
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
  have hhiC : hiC.size < USize.size := hszC.symm ▸ hhi
  have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hszC.symm ▸ hns
  let iC := getSlotD hiC sIdx
  let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
  have okV := slotOk_of_lt hnsC hValLt
  obtain ⟨st0, hpc1⟩ := sk_step_ld4x hwf hcode hs0 hpcC (sk_lt_add hst2 (by decide)) hsz hhiC
    okV (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
  let hi1 := Frame.set hiC sVal vC okV hhiC
  have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
  have hhi1 : hi1.size < USize.size := hsz1.symm ▸ hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
  obtain ⟨st1, hpc2⟩ := sk_step_jntst hwf hcode hs1 hpc1 hst2 hsz hhi1 (slotOk_of_lt hns1 hValLt)
  rw [getSlotD_set_same okV hhiC] at st1
  constructor
  · intro hhit
    have hneZ : ((vC &&& imm) == 0) = false := beq_false_of_ne (bne_iff_ne.mp hhit)
    rw [hneZ, ite_eq_right Bool.false_ne_true] at st1
    exact ⟨pcC + 1 + 1, hi1, hpc2, st0.trans st1, hsz1,
      getSlotD_set_ne okV hhiC hIVal, getSlotD_set_same okV hhiC,
      fun s _ hV => getSlotD_set_ne okV hhiC hV⟩
  · intro hhitF
    have heqZ : ((vC &&& imm) == 0) = true := by
      cases h : (vC &&& imm) == 0
      · exfalso; have h1 := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp h); rw [hhitF] at h1; cases h1
      · rfl
    rw [heqZ, ite_eq_left rfl] at st1
    have hI1 : getSlotD hi1 sIdx = iC := getSlotD_set_ne okV hhiC hIVal
    have hL1 : getSlotD hi1 sLim = getSlotD hiC sLim := getSlotD_set_ne okV hhiC hLimVal
    have hB1 : getSlotD hi1 sBase = getSlotD hiC sBase := getSlotD_set_ne okV hhiC hBaseVal
    obtain ⟨pcN, hiN, hpcN, stL, hszN, hIN, hLN, hBN, hPN⟩ :=
      hLatch hi1 hsz1 (by rw [UInt32.toNat_toUSize, Nat.add_sub_of_le hLtLe]) (hI1.symm ▸ hnwC)
    exact ⟨pcN, hiN, by rwa [hI1, hL1] at hpcN, (st0.trans st1).trans stL, hszN,
      hIN.trans (congrArg (· + stride) hI1), hLN.trans hL1, hBN.trans hB1,
      fun s hI hV => (hPN s hI).trans (getSlotD_set_ne okV hhiC hV)⟩
private theorem sp_ld4x_some {α : Type} {x : Option Instr} {y : α}
    {f : Slot → Slot → Slot → UInt64 → UInt64 → Option α}
    (h : skU64Ld8x0._sparseCasesOn_1 (motive := fun _ => Option α) x
      (fun v => checkScanU32OrEqAt._sparseCasesOn_3 (motive := fun _ => Option α) v f
        (fun _ => none)) (fun _ => none) = some y) :
    ∃ d b i disp m, x = some (.ld4x d b i disp m) ∧ f d b i disp m = some y := by
  cases x with | none => cases h | some v =>
  exact checkScanU32OrEqAt._sparseCasesOn_3 (motive := fun v =>
    checkScanU32OrEqAt._sparseCasesOn_3 (motive := fun _ => Option α) v f (fun _ => none) = some y →
    ∃ d b i disp m, some v = some (.ld4x d b i disp m) ∧ f d b i disp m = some y) v
    (fun d b i disp m h => ⟨d, b, i, disp, m, rfl, h⟩)
    (fun hnb h => by rw [checkScanU32OrEqAt._sparseCasesOn_3.else_eq _ _ _ hnb] at h; cases h) h
private theorem sp_jtst_some {α : Type} {x : Option Instr} {y : α}
    {f : Slot → UInt64 → UInt32 → Option α}
    (h : skU64Ld8x0._sparseCasesOn_1 (motive := fun _ => Option α) x
      (fun v => checkScanU32AndNzAt._sparseCasesOn_3 (motive := fun _ => Option α) v f
        (fun _ => none)) (fun _ => none) = some y) :
    ∃ a imm tgt, x = some (.jtst a imm tgt) ∧ f a imm tgt = some y := by
  cases x with | none => cases h | some v =>
  exact checkScanU32AndNzAt._sparseCasesOn_3 (motive := fun v =>
    checkScanU32AndNzAt._sparseCasesOn_3 (motive := fun _ => Option α) v f (fun _ => none) =
      some y → ∃ a imm tgt, some v = some (.jtst a imm tgt) ∧ f a imm tgt = some y) v
    (fun a imm tgt h => ⟨a, imm, tgt, rfl, h⟩)
    (fun hnb h => by rw [checkScanU32AndNzAt._sparseCasesOn_3.else_eq _ _ _ hnb] at h; cases h) h
private theorem sp_jntst_some {α : Type} {x : Option Instr} {y : α}
    {f : Slot → UInt64 → UInt32 → Option α}
    (h : skU64Ld8x0._sparseCasesOn_1 (motive := fun _ => Option α) x
      (fun v => checkScanU32AndNzAt._sparseCasesOn_11 (motive := fun _ => Option α) v f
        (fun _ => none)) (fun _ => none) = some y) :
    ∃ a imm tgt, x = some (.jntst a imm tgt) ∧ f a imm tgt = some y := by
  cases x with | none => cases h | some v =>
  exact checkScanU32AndNzAt._sparseCasesOn_11 (motive := fun v =>
    checkScanU32AndNzAt._sparseCasesOn_11 (motive := fun _ => Option α) v f (fun _ => none) =
      some y → ∃ a imm tgt, some v = some (.jntst a imm tgt) ∧ f a imm tgt = some y) v
    (fun a imm tgt h => ⟨a, imm, tgt, rfl, h⟩)
    (fun hnb h => by rw [checkScanU32AndNzAt._sparseCasesOn_11.else_eq _ _ _ hnb] at h; cases h) h
private theorem sp_addI_some {α : Type} {x : Option Instr} {y : α}
    {f : Slot → Slot → UInt64 → UInt64 → Option α}
    (h : skU64Ld8x0._sparseCasesOn_1 (motive := fun _ => Option α) x
      (fun v => skU64AddI1._sparseCasesOn_1 (motive := fun _ => Option α) v f
        (fun _ => none)) (fun _ => none) = some y) :
    ∃ d a imm m, x = some (.addI d a imm m) ∧ f d a imm m = some y := by
  cases x with | none => cases h | some v =>
  exact skU64AddI1._sparseCasesOn_1 (motive := fun v =>
    skU64AddI1._sparseCasesOn_1 (motive := fun _ => Option α) v f (fun _ => none) = some y →
    ∃ d a imm m, some v = some (.addI d a imm m) ∧ f d a imm m = some y) v
    (fun d a imm m h => ⟨d, a, imm, m, rfl, h⟩)
    (fun hnb h => by rw [skU64AddI1._sparseCasesOn_1.else_eq _ _ _ hnb] at h; cases h) h
private theorem sp_jult_some {α : Type} {x : Option Instr} {y : α}
    {f : Slot → Slot → UInt32 → Option α}
    (h : skU64Ld8x0._sparseCasesOn_1 (motive := fun _ => Option α) x
      (fun v => skU64Jult._sparseCasesOn_1 (motive := fun _ => Option α) v f
        (fun _ => none)) (fun _ => none) = some y) :
    ∃ a b tgt, x = some (.jult a b tgt) ∧ f a b tgt = some y := by
  cases x with | none => cases h | some v =>
  exact skU64Jult._sparseCasesOn_1 (motive := fun v =>
    skU64Jult._sparseCasesOn_1 (motive := fun _ => Option α) v f (fun _ => none) = some y →
    ∃ a b tgt, some v = some (.jult a b tgt) ∧ f a b tgt = some y) v
    (fun a b tgt h => ⟨a, b, tgt, rfl, h⟩)
    (fun hnb h => by rw [skU64Jult._sparseCasesOn_1.else_eq _ _ _ hnb] at h; cases h) h
private theorem sp_latch_some {α : Type} {x : Option Instr} {y : α}
    {f1 : Slot → Slot → UInt32 → Option α} {f2 : Slot → Slot → UInt64 → UInt64 → Option α}
    (h : checkScanU32AndNzAt.match_8 (fun _ => Option α) x f1 f2 (fun _ => none) = some y) :
    (∃ i lim tgt, x = some (.incjlt i lim tgt) ∧ f1 i lim tgt = some y) ∨
    (∃ d a imm m, x = some (.addI d a imm m) ∧ f2 d a imm m = some y) := by
  cases x with | none => cases h | some v =>
  unfold checkScanU32AndNzAt.match_8 at h; dsimp only at h
  exact checkScanU32AndNzAt._sparseCasesOn_8 (motive := fun v =>
    checkScanU32AndNzAt._sparseCasesOn_8 (motive := fun _ => Option α) v f1 f2 (fun _ => none) =
      some y → (∃ i lim tgt, some v = some (.incjlt i lim tgt) ∧ f1 i lim tgt = some y) ∨
      (∃ d a imm m, some v = some (.addI d a imm m) ∧ f2 d a imm m = some y)) v
    (fun i lim tgt h => Or.inl ⟨i, lim, tgt, rfl, h⟩)
    (fun d a imm m h => Or.inr ⟨d, a, imm, m, rfl, h⟩)
    (fun hnb h => by rw [checkScanU32AndNzAt._sparseCasesOn_8.else_eq _ _ _ _ hnb] at h; cases h) h
private theorem sk_match3_some {α : Type} {x0 x1 x2 x3 : Option Instr} {y : α}
    {f : Slot → Slot → Slot → Slot → UInt64 → UInt32 → Slot → Slot → UInt64 → UInt64 →
      Slot → Slot → UInt32 → Option α}
    (h : checkScanU32AndNzAt.match_3 (fun _ _ _ _ => Option α) x0 x1 x2 x3 f
      (fun _ _ _ _ => none) = some y) :
    ∃ sVal sBase sIdx sVal1 imm foundPc sIdx2d sIdx2s stride maskIdx sIdx3 sLim backPc,
      x0 = some (.ld4x sVal sBase sIdx 0 0xffffffff) ∧ x1 = some (.jtst sVal1 imm foundPc) ∧
      x2 = some (.addI sIdx2d sIdx2s stride maskIdx) ∧ x3 = some (.jult sIdx3 sLim backPc) ∧
      f sVal sBase sIdx sVal1 imm foundPc sIdx2d sIdx2s stride maskIdx sIdx3 sLim backPc =
        some y := by
  unfold checkScanU32AndNzAt.match_3 at h
  obtain ⟨sVal, sBase, sIdx, _, _, hx0, h⟩ := sp_ld4x_some h
  obtain ⟨rfl, h⟩ := sk_dite_some_elim h; obtain ⟨rfl, h⟩ := sk_dite_some_elim h
  obtain ⟨sVal1, imm, foundPc, hx1, h⟩ := sp_jtst_some h
  obtain ⟨sIdx2d, sIdx2s, stride, maskIdx, hx2, h⟩ := sp_addI_some h
  obtain ⟨sIdx3, sLim, backPc, hx3, h⟩ := sp_jult_some h
  exact ⟨sVal, sBase, sIdx, sVal1, imm, foundPc, sIdx2d, sIdx2s, stride, maskIdx, sIdx3, sLim,
    backPc, hx0, hx1, hx2, hx3, h⟩
private theorem sk_match11_some {α : Type} {x0 x1 : Option Instr} {y : α}
    {f : Slot → Slot → Slot → Slot → UInt64 → UInt32 → Option α}
    (h : checkScanU32AndNzAt.match_11 (fun _ _ => Option α) x0 x1 f (fun _ _ => none) = some y) :
    ∃ sVal sBase sIdx sVal1 imm latchPc,
      x0 = some (.ld4x sVal sBase sIdx 0 0xffffffff) ∧ x1 = some (.jntst sVal1 imm latchPc) ∧
      f sVal sBase sIdx sVal1 imm latchPc = some y := by
  unfold checkScanU32AndNzAt.match_11 at h
  obtain ⟨sVal, sBase, sIdx, _, _, hx0, h⟩ := sp_ld4x_some h
  obtain ⟨rfl, h⟩ := sk_dite_some_elim h; obtain ⟨rfl, h⟩ := sk_dite_some_elim h
  obtain ⟨sVal1, imm, latchPc, hx1, h⟩ := sp_jntst_some h
  exact ⟨sVal, sBase, sIdx, sVal1, imm, latchPc, hx0, hx1, h⟩
private theorem sk_match6_some {α : Type} {idx32? : Option Bool} {x : Option Instr} {y : α}
    {f : Bool → Slot → Slot → UInt32 → Option α}
    (h : checkScanU32AndNzAt.match_6 (fun _ _ => Option α) idx32? x f (fun _ _ => none) = some y) :
    ∃ idx32 sIdxJ sLim backPc, idx32? = some idx32 ∧ x = some (.jult sIdxJ sLim backPc) ∧
      f idx32 sIdxJ sLim backPc = some y := by
  unfold checkScanU32AndNzAt.match_6 at h
  cases idx32? with | none => cases h | some idx32 =>
  obtain ⟨sIdxJ, sLim, backPc, hx, h⟩ := sp_jult_some h
  exact ⟨idx32, sIdxJ, sLim, backPc, rfl, hx, h⟩
private theorem sk_opt_or_elim {a b : Option ScanU32ShlEqDesc} {x : ScanU32ShlEqDesc} {R : Prop}
    (h : checkScanU32AndNzAt.match_14 (fun _ => Option ScanU32ShlEqDesc) a some (fun _ => b) =
      some x) (ka : a = some x → R) (kb : b = some x → R) : R := by
  cases a with | some _ => cases Option.some.inj h; exact ka rfl | none => exact kb h
private theorem checkScanU32AndNzAt_elim {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc} {R : Prop}
    (hchk : checkScanU32AndNzAt fn slice liveIn st = some desc)
    (k3a : ∀ (sVal sBase sIdx sLim : Slot) (imm stride maskIdx : UInt64)
        (foundPc backPc : UInt32) (idx32 : Bool),
      st + 4 < slice.size → fn.entry.toNat ≤ foundPc.toNat →
      slice[st]? = some (.ld4x sVal sBase sIdx 0 0xffffffff) →
      slice[st + 1]? = some (.jtst sVal imm foundPc) →
      slice[st + 2]? = some (.addI sIdx sIdx stride maskIdx) →
      slice[st + 3]? = some (.jult sIdx sLim backPc) →
      (if maskIdx == 0xffffffff then some true
       else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32 →
      backPc.toNat = fn.entry.toNat + st →
      mkScanU32AndNzDesc fn.numSlots.toNat slice.size liveIn st sIdx sLim sBase sVal stride imm
        idx32 (foundPc.toNat - fn.entry.toNat) (st + 4) = some desc → R)
    (k3b1 : ∀ (sVal sBase sIdx sLim : Slot) (imm : UInt64) (latchPc backPc : UInt32),
      st + 2 < slice.size → fn.entry.toNat ≤ latchPc.toNat →
      latchPc.toNat - fn.entry.toNat + 1 < slice.size →
      slice[st]? = some (.ld4x sVal sBase sIdx 0 0xffffffff) →
      slice[st + 1]? = some (.jntst sVal imm latchPc) →
      slice[latchPc.toNat - fn.entry.toNat]? = some (.incjlt sIdx sLim backPc) →
      backPc.toNat = fn.entry.toNat + st →
      mkScanU32AndNzDesc fn.numSlots.toNat slice.size liveIn st sIdx sLim sBase sVal 1 imm false
        (st + 2) (latchPc.toNat - fn.entry.toNat + 1) = some desc → R)
    (k3b2 : ∀ (sVal sBase sIdx sLim : Slot) (imm stride maskIdx : UInt64)
        (latchPc backPc : UInt32) (idx32 : Bool),
      st + 2 < slice.size → fn.entry.toNat ≤ latchPc.toNat →
      latchPc.toNat - fn.entry.toNat + 2 < slice.size →
      slice[st]? = some (.ld4x sVal sBase sIdx 0 0xffffffff) →
      slice[st + 1]? = some (.jntst sVal imm latchPc) →
      slice[latchPc.toNat - fn.entry.toNat]? = some (.addI sIdx sIdx stride maskIdx) →
      slice[latchPc.toNat - fn.entry.toNat + 1]? = some (.jult sIdx sLim backPc) →
      (if maskIdx == 0xffffffff then some true
       else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32 →
      backPc.toNat = fn.entry.toNat + st →
      mkScanU32AndNzDesc fn.numSlots.toNat slice.size liveIn st sIdx sLim sBase sVal stride imm
        idx32 (st + 2) (latchPc.toNat - fn.entry.toNat + 2) = some desc → R) : R := by
  unfold checkScanU32AndNzAt at hchk; dsimp only at hchk
  refine sk_opt_or_elim hchk (fun hf3a => ?_) (fun hchk => ?_)
  · obtain ⟨hst4, hf3a⟩ := sk_ite_some_elim hf3a
    obtain ⟨sVal, sBase, sIdx, sVal1, imm, foundPc, sIdx2d, sIdx2s, stride, maskIdx, sIdx3, sLim,
      backPc, hs0, hs1, hs2, hs3, hf3a⟩ := sk_match3_some hf3a
    cases hidx : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) with
    | none => rw [hidx] at hf3a; cases hf3a
    | some idx32 =>
      rw [hidx] at hf3a; obtain ⟨hr, hmk⟩ := sk_ite_some_elim hf3a
      exact sk_ba6 hr fun hFndLe heqV heq2d heq2s heq3 hBack => by
        cases beq_iff_eq.mp heqV; cases beq_iff_eq.mp heq2d
        cases beq_iff_eq.mp heq2s; cases beq_iff_eq.mp heq3
        exact k3a sVal sBase sIdx sLim imm stride maskIdx foundPc backPc idx32
          hst4 (of_decide_eq_true hFndLe) hs0 hs1 hs2 hs3 hidx (beq_iff_eq.mp hBack) hmk
  · obtain ⟨hst2, hchk1⟩ := sk_ite_some_elim hchk
    obtain ⟨sVal, sBase, sIdx, sVal1, imm, latchPc, hs0, hs1, hchk2⟩ := sk_match11_some hchk1
    obtain ⟨hltPre, hchk3⟩ := sk_ite_some_elim hchk2; exact sk_ba2 hltPre fun hLtLe heqV => by
      cases beq_iff_eq.mp heqV; have hLtLe := of_decide_eq_true hLtLe
      obtain ⟨hlt1, hchk4⟩ := sk_ite_some_elim hchk3
      rcases sp_latch_some hchk4 with ⟨sIdxL, sLim, backPc, hsL, hchk5⟩ |
          ⟨sIdxLd, sIdxLs, stride, maskIdx, hsL, hchk5⟩
      · obtain ⟨hLchk, hmk⟩ := sk_ite_some_elim hchk5
        exact sk_ba2 hLchk fun heqL hBack => by
          cases beq_iff_eq.mp heqL
          exact k3b1 sVal sBase sIdx sLim imm latchPc backPc hst2 hLtLe hlt1 hs0 hs1 hsL
            (beq_iff_eq.mp hBack) hmk
      · obtain ⟨hlt2, hchk6⟩ := sk_ite_some_elim hchk5
        obtain ⟨idx32, sIdxJ, sLim, backPc, hidx, hsL1, hchk7⟩ := sk_match6_some hchk6
        obtain ⟨hLchk, hmk⟩ := sk_ite_some_elim hchk7
        exact sk_ba4 hLchk fun heqLd heqLs heqJ hBack => by
          cases beq_iff_eq.mp heqLd; cases beq_iff_eq.mp heqLs; cases beq_iff_eq.mp heqJ
          exact k3b2 sVal sBase sIdx sLim imm stride maskIdx latchPc backPc idx32
            hst2 hLtLe hlt2 hs0 hs1 hsL hsL1 hidx (beq_iff_eq.mp hBack) hmk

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
  exact checkScanU32AndNzAt_elim hchk
    (fun sVal sBase sIdx sLim imm stride maskIdx foundPc backPc idx32
        hst4 hFndLe hs0 hs1 hs2 hs3 hidx32' hBackEq hmk => by
      obtain ⟨hStr, _, _, hFndSz, hExSz, hIdxLt, hLimLt, hBaseLt, hValLt,
        hILim, hIBase, hIVal, _, hLimVal, hBaseVal, hValEx, rfl⟩ := mkScanU32AndNzDesc_unpack hmk
      refine checkScanU32AndNzRot_loop hsz hhi hns hbank hpc hStr hFndSz hExSz
        hIdxLt hLimLt hBaseLt hValLt hIVal hValEx (fun pcC hiC hszC hpcC hnwC hfitC => ?_) hexec
      have hhiC : hiC.size < USize.size := hszC.symm ▸ hhi
      have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hszC.symm ▸ hns
      let iC := getSlotD hiC sIdx
      let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
      have okV := slotOk_of_lt hnsC hValLt
      obtain ⟨st0, hpc1⟩ := sk_step_ld4x hwf hcode hs0 hpcC (sk_lt_add hst4 (by decide)) hsz hhiC
        okV (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
      let hi1 := Frame.set hiC sVal vC okV hhiC
      have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
      have hhi1 : hi1.size < USize.size := hsz1.symm ▸ hhi
      have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
      obtain ⟨st1, hpc2⟩ := sk_step_jtst hwf hcode hs1 hpc1 (sk_lt_add1 hst4 (by decide)) hsz hhi1
        (slotOk_of_lt hns1 hValLt)
      rw [getSlotD_set_same okV hhiC] at st1
      constructor
      · intro hhit; rw [hhit, ite_eq_left rfl] at st1
        exact ⟨foundPc.toUSize, hi1, by rw [UInt32.toNat_toUSize, Nat.add_sub_of_le hFndLe],
          st0.trans st1, hsz1, getSlotD_set_ne okV hhiC hIVal, getSlotD_set_same okV hhiC,
          fun s _ hV => getSlotD_set_ne okV hhiC hV⟩
      · intro hhitF; rw [hhitF, ite_eq_right Bool.false_ne_true] at st1
        have okI1 := slotOk_of_lt hns1 hIdxLt
        obtain ⟨st2, hpc3⟩ := sk_step_addI hwf hcode hs2 hpc2 (sk_lt_add1 hst4 (by decide)) hsz hhi1
          okI1 okI1
        rw [getSlotD_set_ne okV hhiC hIVal, sk_stride_mask_eq hidx32' hnwC] at st2
        let hi2 := Frame.set hi1 sIdx (iC + stride) okI1 hhi1
        have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
        have hhi2 : hi2.size < USize.size := hsz2.symm ▸ hhi
        have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := hsz2.symm ▸ hns
        obtain ⟨st3, hpc4⟩ := sk_step_jult hwf hcode hs3 hpc3 hst4 hsz hhi2
          (slotOk_of_lt hns2 hIdxLt) (slotOk_of_lt hns2 hLimLt)
        have h2I : getSlotD hi2 sIdx = iC + stride := getSlotD_set_same okI1 hhi1
        have hpres : ∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hi2 s = getSlotD hiC s :=
          fun s hI hV => (getSlotD_set_ne okI1 hhi1 hI).trans (getSlotD_set_ne okV hhiC hV)
        have h2L : getSlotD hi2 sLim = getSlotD hiC sLim := hpres sLim hILim.symm hLimVal
        rw [h2I, h2L] at st3
        refine ⟨if iC + stride < getSlotD hiC sLim then backPc.toUSize else pcC + 1 + 1 + 1 + 1,
          hi2, ?_, ((st0.trans st1).trans st2).trans st3, hsz2, h2I, h2L,
          hpres sBase hIBase.symm hBaseVal, hpres⟩
        by_cases hlt : iC + stride < getSlotD hiC sLim
        · rw [ite_eq_left hlt, ite_eq_left hlt, UInt32.toNat_toUSize, hBackEq]
        · rw [ite_eq_right hlt, ite_eq_right hlt, hpc4])
    (fun sVal sBase sIdx sLim imm latchPc backPc hst2 hLtLe hlt1 hs0 hs1 hsL hBackEq hmk => by
      obtain ⟨hStr, _, _, hFndSz, hExSz, hIdxLt, hLimLt, hBaseLt, hValLt,
        hILim, hIBase, hIVal, _, hLimVal, hBaseVal, hValEx, rfl⟩ := mkScanU32AndNzDesc_unpack hmk
      refine checkScanU32AndNzRot_loop hsz hhi hns hbank hpc hStr hFndSz hExSz
        hIdxLt hLimLt hBaseLt hValLt hIVal hValEx (fun pcC hiC hszC hpcC hnwC hfitC => ?_) hexec
      refine sk_jntst_body hwf hcode hsz hhi hns hst2 hs0 hs1 hLtLe hIdxLt hBaseLt hValLt
        hIVal hLimVal hBaseVal (fun hi1 hsz1 hpcL _ => ?_) pcC hiC hszC hpcC hnwC hfitC
      have hhi1 : hi1.size < USize.size := hsz1.symm ▸ hhi
      have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
      have okI1 := slotOk_of_lt hns1 hIdxLt
      obtain ⟨st2, hpc3⟩ := sk_step_incjlt hwf hcode hsL hpcL hlt1 hsz hhi1
        okI1 (slotOk_of_lt hns1 hLimLt) hILim
      refine ⟨if getSlotD hi1 sIdx + 1 < getSlotD hi1 sLim then backPc.toUSize
          else latchPc.toUSize + 1,
        Frame.set hi1 sIdx (getSlotD hi1 sIdx + 1) okI1 hhi1, ?_, st2,
        (Frame.set_size ..).trans hsz1, getSlotD_set_same okI1 hhi1,
        getSlotD_set_ne okI1 hhi1 hILim.symm, getSlotD_set_ne okI1 hhi1 hIBase.symm,
        fun s hI => getSlotD_set_ne okI1 hhi1 hI⟩
      by_cases hlt : getSlotD hi1 sIdx + 1 < getSlotD hi1 sLim
      · rw [ite_eq_left hlt, ite_eq_left hlt, UInt32.toNat_toUSize, hBackEq]
      · rw [ite_eq_right hlt, ite_eq_right hlt, hpc3])
    (fun sVal sBase sIdx sLim imm stride maskIdx latchPc backPc idx32
        hst2 hLtLe hlt2 hs0 hs1 hsL hsL1 hidx32' hBackEq hmk => by
      obtain ⟨hStr, _, _, hFndSz, hExSz, hIdxLt, hLimLt, hBaseLt, hValLt,
        hILim, hIBase, hIVal, _, hLimVal, hBaseVal, hValEx, rfl⟩ := mkScanU32AndNzDesc_unpack hmk
      refine checkScanU32AndNzRot_loop hsz hhi hns hbank hpc hStr hFndSz hExSz
        hIdxLt hLimLt hBaseLt hValLt hIVal hValEx (fun pcC hiC hszC hpcC hnwC hfitC => ?_) hexec
      refine sk_jntst_body hwf hcode hsz hhi hns hst2 hs0 hs1 hLtLe hIdxLt hBaseLt hValLt
        hIVal hLimVal hBaseVal (fun hi1 hsz1 hpcL hnw1 => ?_) pcC hiC hszC hpcC hnwC hfitC
      have hhi1 : hi1.size < USize.size := hsz1.symm ▸ hhi
      have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
      have okI1 := slotOk_of_lt hns1 hIdxLt
      obtain ⟨st2, hpc3⟩ := sk_step_addI hwf hcode hsL hpcL (sk_lt_add hlt2 (by decide)) hsz hhi1
        okI1 okI1
      rw [sk_stride_mask_eq hidx32' hnw1] at st2
      let hi2 := Frame.set hi1 sIdx (getSlotD hi1 sIdx + stride) okI1 hhi1
      have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
      have hhi2 : hi2.size < USize.size := hsz2.symm ▸ hhi
      have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := hsz2.symm ▸ hns
      obtain ⟨st3, hpc4⟩ := sk_step_jult hwf hcode hsL1 hpc3 hlt2 hsz hhi2
        (slotOk_of_lt hns2 hIdxLt) (slotOk_of_lt hns2 hLimLt)
      have h2I : getSlotD hi2 sIdx = getSlotD hi1 sIdx + stride := getSlotD_set_same okI1 hhi1
      have h2L : getSlotD hi2 sLim = getSlotD hi1 sLim := getSlotD_set_ne okI1 hhi1 hILim.symm
      rw [h2I, h2L] at st3
      refine ⟨if getSlotD hi1 sIdx + stride < getSlotD hi1 sLim then backPc.toUSize
          else latchPc.toUSize + 1 + 1,
        hi2, ?_, st2.trans st3, hsz2, h2I, h2L,
        getSlotD_set_ne okI1 hhi1 hIBase.symm, fun s hI => getSlotD_set_ne okI1 hhi1 hI⟩
      by_cases hlt : getSlotD hi1 sIdx + stride < getSlotD hi1 sLim
      · rw [ite_eq_left hlt, ite_eq_left hlt, UInt32.toNat_toUSize, hBackEq]
      · rw [ite_eq_right hlt, ite_eq_right hlt, hpc4])
end LeanQbe.T.FastInterp
