/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.KernelProofBase
public import LeanQbe.T.FastInterp.MemKernelLin

/-!
# Base Symbolic Trace & Validator Lemmas for `MemKernel` (`MemKernelLemmas`)
Proves soundness (`<= std3`, `0` `sorry`, `0` warnings) of generic `MemKernel`
(`memzero1/4/8`, `memset1/4/8`, `memcpy1/4/8` via `ByteArray.copySlice`) against `PackedStepRel`
and `VM.stepSafe`, plus `LimbKernelLemmas`-compatible side-table and `FrameLiveRel` wire theorems.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

/-! ## 0. Descriptor Proof Helpers -/

private theorem seqMemCpyBA_self_eq (w : MemWidth) (start n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hfit : start + n * w.bytes ≤ mem.size) :
    seqMemCpyBA w start start n mem hsz hfit hfit = mem := by
  induction n generalizing start mem with
  | zero => rfl
  | succ k ih =>
    unfold seqMemCpyBA; dsimp only
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
    have hoff : (USize.ofNat start).toNat = start := Nat.mod_eq_of_lt (by omega)
    have hid : storeWidthBA w mem (USize.ofNat start)
        (loadWidthBA w mem (USize.ofNat start) (by rw [hoff]; omega) hsz)
        (by rw [hoff]; omega) hsz = mem := by
      apply ByteArray.ext_getElem (storeWidthBA_size ..)
      intro j hj1 _; rw [storeWidthBA_getElem]; simp only [hoff]
      by_cases hin : start ≤ j ∧ j < start + w.bytes
      · simp only [hin, and_self, ↓reduceIte]
        rw [bitvec_byte_load_extract w mem (USize.ofNat start) (by rw [hoff]; omega) hsz
          (j - start) (by omega)]; congr 1; rw [hoff]; omega
      · simp [hin]
    simpa [hid] using ih (start + w.bytes) mem hsz (by omega)
public theorem seqMemCpyBA_congr {w : MemWidth} {d1 d2 s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hfd1 : d1 + n1 * w.bytes ≤ m1.size} {hfd2 : d2 + n2 * w.bytes ≤ m2.size}
    {hfs1 : s1 + n1 * w.bytes ≤ m1.size} {hfs2 : s2 + n2 * w.bytes ≤ m2.size}
    (hd : d1 = d2) (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemCpyBA w d1 s1 n1 m1 hsz1 hfd1 hfs1 = seqMemCpyBA w d2 s2 n2 m2 hsz2 hfd2 hfs2 := by
  subst hd; subst hs; subst hn; subst hm; rfl

private theorem stepMemCpy_congr (w : MemWidth) (mem : ByteArray) (hsz : mem.size < USize.size)
    {d1 d2 s1 s2 : USize} (hd : d1 = d2) (hs : s1 = s2) (h1d h1s h2d h2s) :
    storeWidthBA w mem d1 (loadWidthBA w mem s1 h1s hsz) h1d hsz =
      storeWidthBA w mem d2 (loadWidthBA w mem s2 h2s hsz) h2d hsz := by
  subst hd; subst hs; rfl

private theorem memcpyLoopCore_eq_seq_aux (n : Nat) (w : MemWidth) (dstOff srcOff rem : USize)
    (hn : rem.toNat = n) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hd : dstOff.toNat + rem.toNat * w.bytes ≤ mem.size)
    (hs : srcOff.toNat + rem.toNat * w.bytes ≤ mem.size) :
    memcpyLoopCore w dstOff srcOff rem mem hsz hd hs =
      seqMemCpyBA w dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs := by
  induction n generalizing dstOff srcOff rem mem with
  | zero =>
    have hrem0 : rem = 0 := by rw [← @USize.ofNat_toNat rem, hn]; rfl
    have heq : (rem == 0) = true := beq_iff_eq.mpr hrem0
    rw [memcpyLoopCore]; simp only [heq, ↓reduceDIte]
    have hcongr : ∀ {k : Nat} (hkd : dstOff.toNat + k * w.bytes ≤ mem.size)
        (hks : srcOff.toNat + k * w.bytes ≤ mem.size),
        k = 0 → mem = seqMemCpyBA w dstOff.toNat srcOff.toNat k mem hsz hkd hks := by
      rintro k hkd hks rfl; rfl
    exact hcongr hd hs hn
  | succ k ih =>
    have hremNe : rem ≠ 0 := fun h => by subst h; simp at hn
    have hbeqF : (rem == 0) = false := beq_false_of_ne hremNe
    have hwb : 1 ≤ w.bytes := by cases w <;> decide
    have hmul : (k + 1) * w.bytes = k * w.bytes + w.bytes := Nat.succ_mul k w.bytes
    have hdK : dstOff.toNat + (k * w.bytes + w.bytes) ≤ mem.size := by rw [hn, hmul] at hd; exact hd
    have hsK : srcOff.toNat + (k * w.bytes + w.bytes) ≤ mem.size := by rw [hn, hmul] at hs; exact hs
    have haddD : (dstOff + w.bytesUSize).toNat = dstOff.toNat + w.bytes := by
      rw [USize.toNat_add, memWidth_bytesUSize_toNat]
      have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
      exact Nat.mod_eq_of_lt (by omega)
    have haddS : (srcOff + w.bytesUSize).toNat = srcOff.toNat + w.bytes := by
      rw [USize.toNat_add, memWidth_bytesUSize_toNat]
      have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
      exact Nat.mod_eq_of_lt (by omega)
    have hsub : (rem - 1).toNat = k := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, usize_one_toNat, hn]; omega),
        usize_one_toNat, hn]
      omega
    have hsNext : seqMemCpyBA w dstOff.toNat srcOff.toNat rem.toNat mem hsz hd hs =
        seqMemCpyBA w dstOff.toNat srcOff.toNat (k + 1) mem hsz
          (by rw [← hn]; exact hd) (by rw [← hn]; exact hs) :=
      seqMemCpyBA_congr rfl rfl hn rfl
    unfold memcpyLoopCore; dsimp only
    simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
    rw [ih (dstOff + _) (srcOff + _) (rem - 1) hsub, hsNext]
    conv => rhs; unfold seqMemCpyBA
    exact seqMemCpyBA_congr haddD haddS hsub
      (stepMemCpy_congr w mem hsz USize.ofNat_toNat.symm USize.ofNat_toNat.symm _ _ _ _)

public theorem runMemCpyU_eq_seq (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n.toNat mem hsz hfitD hfitS := by
  unfold runMemCpyU; dsimp only
  by_cases hn0 : n == 0
  · simp only [hn0, Bool.true_or, ↓reduceIte]
    have heq : n.toNat = 0 := by rw [beq_iff_eq.mp hn0]; rfl
    have hcongr : ∀ (k : Nat) (hkd : dstStart.toNat + k * w.bytes ≤ mem.size)
        (hks : srcStart.toNat + k * w.bytes ≤ mem.size),
        k = 0 → mem = seqMemCpyBA w dstStart.toNat srcStart.toNat k mem hsz hkd hks := by
      rintro k hkd hks rfl; rfl
    exact hcongr n.toNat hfitD hfitS heq
  by_cases hsame : dstStart == srcStart
  · simp only [hsame, Bool.or_true, ↓reduceIte]
    cases beq_iff_eq.mp hsame
    exact (seqMemCpyBA_self_eq w dstStart.toNat n.toNat mem hsz hfitD).symm
  simp only [hn0, hsame, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hnLt : n.toNat < USize.size := by
    have := Nat.le_mul_of_pos_right n.toNat hwb; omega
  have hnU : n.toUSize.toNat = n.toNat := by
    rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hnLt]
  have hdU : dstStart.toUSize.toNat = dstStart.toNat := u64_toUSize_toNat_of_lt hsz (by omega)
  have hsU : srcStart.toUSize.toNat = srcStart.toNat := u64_toUSize_toNat_of_lt hsz (by omega)
  rw [memcpyLoopCore_eq_seq_aux n.toNat w dstStart.toUSize srcStart.toUSize n.toUSize hnU]
  exact seqMemCpyBA_congr hdU hsU hnU rfl

public theorem runMemCpyU_eq (w : MemWidth) (dstStart srcStart n : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n.toNat * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n.toNat * w.bytes ≤ mem.size) :
    runMemCpyU w dstStart srcStart n mem hsz hfitD hfitS =
      runMemCpy w dstStart srcStart n.toNat mem := by
  unfold runMemCpy; dsimp only
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hbeq : (n.toNat * w.bytes == 0) = (n == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h; apply UInt64.toNat.inj; change n.toNat = 0
      rcases Nat.mul_eq_zero.mp h with h1 | h2; exact h1; omega
    · intro h; subst h; simp
  rw [hbeq]
  by_cases hskip : (n == 0 || dstStart == srcStart) = true
  · simp only [hskip, ↓reduceIte, runMemCpyU]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hcond : mem.size < USize.size ∧ dstStart.toNat + n.toNat * w.bytes ≤ mem.size ∧
        srcStart.toNat + n.toNat * w.bytes ≤ mem.size := ⟨hsz, hfitD, hfitS⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hnEq : UInt64.ofNat n.toNat = n := UInt64.ofNat_toNat
    simp only [hnEq]

public theorem runMemCpy_eq_seq_any (w : MemWidth) (dstStart srcStart : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n * w.bytes ≤ mem.size) :
    runMemCpy w dstStart srcStart n mem =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n mem hsz hfitD hfitS := by
  have hwb : 1 ≤ w.bytes := by cases w <;> decide
  have hnLe : n ≤ n * w.bytes := Nat.le_mul_of_pos_right n hwb
  have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
  have hn64 : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have htmp := runMemCpyU_eq w dstStart srcStart (UInt64.ofNat n) mem hsz
    (by rw [hn64]; exact hfitD) (by rw [hn64]; exact hfitS)
  conv at htmp => rhs; rw [hn64]
  rw [← htmp, runMemCpyU_eq_seq]
  exact seqMemCpyBA_congr rfl rfl hn64 rfl

public theorem runMemCpy_eq_seq (w : MemWidth) (dstStart srcStart : UInt64) (n : Nat)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + n * w.bytes ≤ mem.size)
    (hfitS : srcStart.toNat + n * w.bytes ≤ mem.size)
    (_hno : checkNoOverlapU64 dstStart srcStart (UInt64.ofNat (n * w.bytes)) = true) :
    runMemCpy w dstStart srcStart n mem =
      seqMemCpyBA w dstStart.toNat srcStart.toNat n mem hsz hfitD hfitS :=
  runMemCpy_eq_seq_any w dstStart srcStart n mem hsz hfitD hfitS

public theorem u64_shl_width_eq (w : MemWidth) (n : UInt64) (h : n.toNat * w.bytes < 2 ^ 64) :
    n <<< w.shift.toUInt64 = UInt64.ofNat (n.toNat * w.bytes) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, u64_shl_width_toNat n w h]

@[expose] public section

def NoLoaded (st : MemSymState) : Prop :=
  ∀ v w src, st.slots.getD v .unk ≠ .loaded w src
def AllLoadedEq (st : MemSymState) (wL : MemWidth) (srcL : MemAddrSpec) : Prop :=
  ∀ v w src, st.slots.getD v .unk = .loaded w src → w = wL ∧ src = srcL
abbrev memSub1 (b : Bool) (x : UInt64) : UInt64 := if b then x - 1 else x
public theorem memSub1_add_ofNat {sub1 : Bool} {x : UInt64} {k : Nat}
    (hnz : sub1 = true → x ≠ 0) (hadd : (x + UInt64.ofNat k).toNat = x.toNat + k) :
    memSub1 sub1 (x + UInt64.ofNat k) = memSub1 sub1 x + UInt64.ofNat k ∧
    (memSub1 sub1 x + UInt64.ofNat k).toNat = (memSub1 sub1 x).toNat + k := by
  cases sub1 with
  | false => exact ⟨rfl, hadd⟩
  | true =>
    have hxPos : 1 ≤ x.toNat := Nat.pos_of_ne_zero fun hz => hnz rfl (UInt64.toNat.inj hz)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hle1 : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr (by omega)
    have hsubX : (x - 1).toNat = x.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ hle1, h1]
    have hltK : (x + UInt64.ofNat k).toNat < 2 ^ 64 := (x + UInt64.ofNat k).toNat_lt
    have hkLt : k < 2 ^ 64 := by omega
    have hleK : (1 : UInt64) ≤ x + UInt64.ofNat k := UInt64.le_iff_toNat_le.mpr (by omega)
    have hsubAdd : (x + UInt64.ofNat k - 1).toNat = x.toNat + k - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ hleK, hadd, h1]
    have haddSub : (x - 1 + UInt64.ofNat k).toNat = (x - 1).toNat + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hkLt, hsubX,
        Nat.mod_eq_of_lt (by omega)]
    exact ⟨UInt64.toNat.inj (by
        simp only [memSub1, ↓reduceIte]; rw [hsubAdd, haddSub, hsubX]; omega),
      by simpa only [memSub1, ↓reduceIte] using haddSub⟩
public theorem setSlot_props {st st' : MemSymState} {d : Slot} {v : MemSymVal} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : st.setSlot d v = some st') :
    d.toNat < ns ∧
    st'.slots.size = ns ∧ st'.written.size = ns ∧
    st'.hasLoad = st.hasLoad ∧ st'.stored = st.stored ∧
    st'.storeWidth? = st.storeWidth? ∧ st'.dstIdx? = st.dstIdx? ∧
    st'.dstAddr? = st.dstAddr? ∧ st'.dstIdxSub1 = st.dstIdxSub1 ∧ st'.op? = st.op? ∧
    (∀ j, st'.slots.getD j .unk = if j = d.toNat then v else st.slots.getD j .unk) ∧
    (∀ j, st'.written.getD j false = if j = d.toNat then true else st.written.getD j false) := by
  unfold MemSymState.setSlot at hs
  by_cases hc : (d.toNat < st.slots.size && st.slots.size == st.written.size) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hd : d.toNat < ns := by omega
    have hsetS : st.slots.set! d.toNat v = st.slots.set d.toNat v (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.slots.size by omega]
    have hsetW : st.written.set! d.toNat true = st.written.set d.toNat true (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.written.size by omega]
    refine ⟨hd, by rw [hsetS, Array.size_set]; exact hsz.1,
      by rw [hsetW, Array.size_set]; exact hsz.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun j => array_getD_setBang st.slots d.toNat j v .unk (by omega),
      fun j => array_getD_setBang st.written d.toNat j true false (by omega)⟩
  · simp [hc] at hs
public theorem stepMemStore_props {st st' : MemSymState} {w : MemWidth} {dstIdx : Slot}
    {dstAddr : MemAddrSpec} {vSlot : Slot} {sub1 : Bool}
    (hs : stepMemStore st w dstIdx dstAddr vSlot sub1 = some st') :
    st.stored = false ∧ st'.stored = true ∧
    st'.slots = st.slots ∧ st'.written = st.written ∧ st'.hasLoad = st.hasLoad ∧
    st'.storeWidth? = some w ∧ st'.dstIdx? = some dstIdx ∧ st'.dstAddr? = some dstAddr ∧
    st'.dstIdxSub1 = sub1 ∧
    ∃ op, st'.op? = some op ∧
      match st.slots.getD vSlot.toNat .unk with
      | .const c => st.hasLoad = false ∧ op = .memset (.const c)
      | .init sV => st.hasLoad = false ∧ op = .memset (.slot sV)
      | .loaded w' src => st.hasLoad = true ∧ w' = w ∧ op = .memcpy src
      | _ => False := by
  unfold stepMemStore at hs
  cases hst : st.stored with
  | true => simp [hst] at hs
  | false =>
    simp only [hst, Bool.false_eq_true, ↓reduceIte] at hs
    cases hv : st.slots.getD vSlot.toNat .unk <;> simp only [hv] at hs
    case init sV =>
      cases hl : st.hasLoad with | true => simp [hl] at hs | false =>
        simp only [hl, Bool.not_false, ↓reduceIte, Option.some.injEq] at hs; subst hs
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .memset (.slot sV), rfl, ⟨rfl, rfl⟩⟩
    case const c =>
      cases hl : st.hasLoad with | true => simp [hl] at hs | false =>
        simp only [hl, Bool.not_false, ↓reduceIte, Option.some.injEq] at hs; subst hs
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .memset (.const c), rfl, ⟨rfl, rfl⟩⟩
    case loaded w' src =>
      by_cases hc : (st.hasLoad && w' == w) = true; rotate_left; simp [hc] at hs
      simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .memcpy src, rfl,
        ⟨hc.1, memWidth_eq_of_beq hc.2, rfl⟩⟩
    all_goals cases hs

end

private theorem memIndScatter4Exec_size_aux (n : Nat) (sz dstBase val : UInt64)
    (srcOff rem : USize) (hn : rem.toNat = n) (mem : ByteArray) (hsz : mem.size < USize.size)
    (hszEq : sz = mem.size.toUInt64) (hfitS : srcOff.toNat + rem.toNat * 4 ≤ mem.size) :
    (memIndScatter4Exec sz dstBase val srcOff rem mem hsz hszEq hfitS).size = mem.size := by
  induction n generalizing srcOff rem mem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [memIndScatter4Exec]; simp [heq]
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hn
    have hsub : (rem - 1).toNat = k := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, usize_one_toNat, hn]; omega),
        usize_one_toNat, hn]; omega
    rw [memIndScatter4Exec]; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
    split
    · exact (ih (srcOff + 4) (rem - 1) hsub _ _ _ _).trans
        (by unfold st4; exact ByteArray.size_usetUInt32LE ..)
    · rfl

public theorem runMemIndScatter4U_size (sz dstBase val srcStart nU64 : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hszEq : sz = mem.size.toUInt64)
    (hfitS : srcStart.toNat + nU64.toNat * 4 ≤ mem.size) :
    (runMemIndScatter4U sz dstBase val srcStart nU64 mem hsz hszEq hfitS).size = mem.size :=
  memIndScatter4Exec_size_aux nU64.toUSize.toNat sz dstBase val _ _ rfl mem hsz hszEq _

public theorem runMemIndScatter4U_congr_sz {sz1 sz2 dstBase val srcStart nU64 : UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size}
    (heq1 : sz1 = mem.size.toUInt64) (heq2 : sz2 = mem.size.toUInt64)
    {hf1 : srcStart.toNat + nU64.toNat * 4 ≤ mem.size}
    {hf2 : srcStart.toNat + nU64.toNat * 4 ≤ mem.size} :
    runMemIndScatter4U sz1 dstBase val srcStart nU64 mem hsz heq1 hf1 =
      runMemIndScatter4U sz2 dstBase val srcStart nU64 mem hsz heq2 hf2 := by
  subst heq1; subst heq2; rfl

public theorem memCondCopy1S2Exec_size (dstOff srcOff rem : USize) (mem : ByteArray)
    (hsz : mem.size < USize.size)
    (hfitD : dstOff.toNat + rem.toNat ≤ mem.size)
    (hfitS : srcOff.toNat + rem.toNat * 2 ≤ mem.size) :
    (memCondCopy1S2Exec dstOff srcOff rem mem hsz hfitD hfitS).size = mem.size := by
  generalize hn : rem.toNat = n
  induction n generalizing dstOff srcOff rem mem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [memCondCopy1S2Exec]; simp [heq]
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hn
    have hsub : (rem - 1).toNat = k := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, usize_one_toNat, hn]; omega),
        usize_one_toNat, hn]; omega
    rw [memCondCopy1S2Exec]; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
    exact (ih (dstOff + 1) (srcOff + 2) (rem - 1) _ _ _ _ hsub).trans
      (by split; rfl; exact Array.size_uset _)

public theorem runMemCondCopy1S2U_size (dstStart srcStart nU64 : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfitD : dstStart.toNat + nU64.toNat ≤ mem.size)
    (hfitS : srcStart.toNat + nU64.toNat * 2 ≤ mem.size) :
    (runMemCondCopy1S2U dstStart srcStart nU64 mem hsz hfitD hfitS).size = mem.size :=
  memCondCopy1S2Exec_size ..

public theorem memIndScatter4Check_congr (sz dstBase : UInt64) (srcOff srcEndU rem : USize)
    (m1 m2 : ByteArray) (hsz1 : m1.size < USize.size) (hsz2 : m2.size < USize.size)
    (hfit1 : srcOff.toNat + rem.toNat * 4 ≤ m1.size)
    (hfit2 : srcOff.toNat + rem.toNat * 4 ≤ m2.size)
    (hag : ∀ j (hj : j < rem.toNat * 4),
      m1[srcOff.toNat + j]'(by omega) = m2[srcOff.toNat + j]'(by omega)) :
    memIndScatter4Check sz dstBase srcOff srcEndU rem m1 hsz1 hfit1 =
      memIndScatter4Check sz dstBase srcOff srcEndU rem m2 hsz2 hfit2 := by
  generalize hn : rem.toNat = n
  induction n generalizing srcOff rem with
  | zero =>
    have heq : (rem == 0) = true := beq_iff_eq.mpr (by rw [← @USize.ofNat_toNat rem, hn]; rfl)
    rw [memIndScatter4Check, memIndScatter4Check]; simp [heq]
  | succ k ih =>
    have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hn
    have hsub : (rem - 1).toNat = k := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, usize_one_toNat, hn]; omega),
        usize_one_toNat, hn]; omega
    have hmul : 4 ≤ rem.toNat * 4 := by omega
    have hld : ld4 m1 srcOff (by omega) hsz1 = ld4 m2 srcOff (by omega) hsz2 := by
      unfold ld4; congr 1
      rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
      have h0 := hag 0 (by omega); simp only [Nat.add_zero] at h0
      rw [h0, hag 1 (by omega), hag 2 (by omega), hag 3 (by omega)]
    have haddS : (srcOff + 4).toNat = srcOff.toNat + 4 := by
      have hsz1' : m1.size < 2 ^ System.Platform.numBits := hsz1
      rw [USize.toNat_add, usize_four_toNat]; exact Nat.mod_eq_of_lt (by omega)
    conv => lhs; rw [memIndScatter4Check]
    conv => rhs; rw [memIndScatter4Check]
    simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte, hld]
    split
    · split
      · exact ih (srcOff + 4) (rem - 1) _ _
          (fun j hj => by simpa [haddS, Nat.add_assoc] using hag (4 + j) (by omega)) hsub
      · rfl
    · rfl

@[expose] public def StepTracePost (ns : Nat) (st st' : MemSymState) : Prop :=
  st'.slots.size = ns ∧ st'.written.size = ns ∧
  (∀ v, st.written.getD v false = true → st'.written.getD v false = true) ∧
  (st.hasLoad = true → st'.hasLoad = true) ∧
  (st.hasLoad = false → st'.hasLoad = true → st'.stored = false) ∧
  (st.stored = true → st'.stored = true ∧ st'.storeWidth? = st.storeWidth? ∧
    st'.dstIdx? = st.dstIdx? ∧ st'.dstAddr? = st.dstAddr? ∧
    st'.dstIdxSub1 = st.dstIdxSub1 ∧ st'.op? = st.op?) ∧
  (st.hasLoad = false → NoLoaded st → st'.hasLoad = false → NoLoaded st') ∧
  (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL →
    AllLoadedEq st' wL srcL ∧
    (st.stored = false → st'.stored = true →
      st'.storeWidth? = some wL ∧ st'.op? = some (.memcpy srcL)))
public theorem stepMemSym_trace {sIdx : Slot} {st st' : MemSymState} {ins : Instr} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hstep : stepMemSym sIdx st ins = some st') : StepTracePost ns st st' := by
  have hNonLdSet : ∀ {d : Slot} {v : MemSymVal},
      (∀ w src, v ≠ .loaded w src) → st.setSlot d v = some st' → StepTracePost ns st st' :=
    fun hnv hset => by
      obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ := setSlot_props hsz hset
      refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
        fun h => hhl.trans h, fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
        fun h => ⟨hst.trans h, hsw, hdi, hda, hds, hop⟩,
        fun _ hnl _ u w src => by rw [hgS]; split; exact hnv w src; exact hnl u w src,
        fun wL srcL _ hall => ⟨fun u w src hget => by
          rw [hgS] at hget; split at hget; exact absurd hget (hnv w src); exact hall u w src hget,
          fun hf ht => absurd (hst.symm.trans ht) (by simp [hf])⟩⟩
  have hCopySet : ∀ {d : Slot} {a : Nat},
      st.setSlot d (st.slots.getD a .unk) = some st' → StepTracePost ns st st' :=
    fun hset => by
      obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ := setSlot_props hsz hset
      refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
        fun h => hhl.trans h, fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
        fun h => ⟨hst.trans h, hsw, hdi, hda, hds, hop⟩,
        fun _ hnl _ u w src => by rw [hgS]; split; exact hnl _ w src; exact hnl u w src,
        fun wL srcL _ hall => ⟨fun u w src hget => by
          rw [hgS] at hget; split at hget; exact hall _ w src hget; exact hall u w src hget,
          fun hf ht => absurd (hst.symm.trans ht) (by simp [hf])⟩⟩
  have hLdSet : ∀ {d : Slot} {w : MemWidth} {addr : MemAddrSpec},
      st.stored = false → st.hasLoad = false →
      MemSymState.setSlot { st with hasLoad := true } d (.loaded w addr) = some st' →
      StepTracePost ns st st' := fun hst0 hhl0 hset => by
    obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hds, hop, _, hgW⟩ :=
      setSlot_props (st := { st with hasLoad := true }) hsz hset
    refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
      fun _ => hhl, fun _ _ => hst.trans hst0, fun h => ⟨hst.trans h, hsw, hdi, hda, hds, hop⟩,
      fun _ _ hhlF => absurd hhl (by simp [hhlF]),
      fun _ _ hhlT => absurd hhlT (by simp [hhl0])⟩
  have hStore : ∀ {w : MemWidth} {dstIdx : Slot} {dstAddr : MemAddrSpec} {vSlot : Slot}
      {sub1 : Bool},
      stepMemStore st w dstIdx dstAddr vSlot sub1 = some st' → StepTracePost ns st st' :=
    fun {w dstIdx dstAddr vSlot sub1} hst => by
    obtain ⟨hst0, _, hsl, hwr, hhl, hsw, _, _, _, op, hop, hmatch⟩ := stepMemStore_props hst
    refine ⟨by rw [hsl]; exact hsz.1, by rw [hwr]; exact hsz.2,
      fun u hu => by rw [hwr]; exact hu, fun h => hhl.trans h,
      fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
      fun h => absurd h (by simp [hst0]),
      fun _ hnl _ u w' src' => by rw [hsl]; exact hnl u w' src',
      fun wL srcL hhlT hall => ⟨fun u w' src' hget => by
          rw [hsl] at hget; exact hall u w' src' hget,
        fun _ _ => by
          cases hv : st.slots.getD vSlot.toNat .unk with
          | init _ => simp only [hv] at hmatch; exact absurd hhlT (by simp [hmatch.1])
          | const _ => simp only [hv] at hmatch; exact absurd hhlT (by simp [hmatch.1])
          | loaded w' src' =>
            simp only [hv] at hmatch
            obtain ⟨rfl, rfl⟩ := hall vSlot.toNat w' src' hv
            rw [hsw, hop, hmatch.2.2, hmatch.2.1]; exact ⟨rfl, rfl⟩
          | _ => simp only [hv] at hmatch⟩⟩
  unfold stepMemSym at hstep
  split at hstep
  · rename_i d a; split at hstep; rotate_left; cases hstep
    rename_i hlt; exact hCopySet (d := d) (a := a.toNat) (by simpa [Array.getD, hlt] using hstep)
  · rename_i d a; split at hstep; rotate_left; cases hstep
    rename_i hlt; exact hCopySet (d := d) (a := a.toNat) (by simpa [Array.getD, hlt] using hstep)
  · exact hNonLdSet (fun _ _ h => by cases h) hstep
  · split at hstep
    · exact hNonLdSet (fun _ _ h => by cases h) hstep
    · rename_i w src hv; split at hstep; rotate_left; cases hstep
      exact hCopySet (by rw [hv]; exact hstep)
    · cases hstep
  · split at hstep; rotate_left; cases hstep
    dsimp only at hstep; split at hstep; cases hstep
    split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  · split at hstep; rotate_left; cases hstep
    dsimp only at hstep; split at hstep; cases hstep
    split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  · dsimp only at hstep; split at hstep
    · split at hstep
      · exact hNonLdSet (fun _ _ h => by cases h) hstep
      · exact hNonLdSet (fun _ _ h => by cases h) hstep
      · split at hstep
        · exact hNonLdSet (fun _ _ h => by cases h) hstep
        · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
      · cases hstep
    · split at hstep; rotate_left; cases hstep
      split at hstep
      · split at hstep
        · exact hNonLdSet (fun _ _ h => by cases h) hstep
        · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
      · cases hstep
  · split at hstep
    · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
    · split at hstep; rotate_left; cases hstep
      split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  · split at hstep; rotate_left; cases hstep
    split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  all_goals
    first
    | (split at hstep; rotate_left; cases hstep
       rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
       split at hstep; rotate_left; cases hstep
       split at hstep <;> first | exact hLdSet hc.1.1 hc.1.2 hstep | cases hstep)
    | (split at hstep <;> first | exact hStore hstep | cases hstep)
    | cases hstep
public theorem evalMemBody_trace {fnEntry : Nat} {slice : Array Instr} {sIdx : Slot}
    {stopOff : Nat} {stopAtExact : Bool} {fuel cur ns : Nat} {st stEnd : MemSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (heval : evalMemBody fnEntry slice sIdx stopOff stopAtExact fuel cur st = some stEnd) :
    stEnd.slots.size = ns ∧ stEnd.written.size = ns ∧
    (∀ v, st.written.getD v false = true → stEnd.written.getD v false = true) ∧
    (st.hasLoad = true → stEnd.hasLoad = true) ∧
    (st.stored = true → stEnd.stored = true ∧ stEnd.storeWidth? = st.storeWidth? ∧
      stEnd.dstIdx? = st.dstIdx? ∧ stEnd.dstAddr? = st.dstAddr? ∧
      stEnd.dstIdxSub1 = st.dstIdxSub1 ∧ stEnd.op? = st.op?) ∧
    (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL → st.stored = false →
      stEnd.stored = true → stEnd.storeWidth? = some wL ∧ stEnd.op? = some (.memcpy srcL)) := by
  induction fuel generalizing cur st with
  | zero => simp [evalMemBody] at heval
  | succ f ih =>
    unfold evalMemBody at heval; split at heval
    · simp only [Option.some.injEq] at heval; subst heval
      exact ⟨hsz.1, hsz.2, fun _ h => h, fun h => h,
        fun h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ hf ht => absurd ht (by simp [hf])⟩
    split at heval; cases heval
    split at heval
    · cases heval
    · split at heval; rotate_left; cases heval
      simp only [Option.some.injEq] at heval; subst heval
      exact ⟨hsz.1, hsz.2, fun _ h => h, fun h => h,
        fun h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ hf ht => absurd ht (by simp [hf])⟩
    · split at heval; cases heval
      rename_i st1 hst
      obtain ⟨hsz1, hsz2, hwr, hhl, _, hstM, _, hallM⟩ := stepMemSym_trace hsz hst
      obtain ⟨he1, he2, heWr, heHl, heSt, heAll⟩ := ih ⟨hsz1, hsz2⟩ heval
      refine ⟨he1, he2, fun v hv => heWr v (hwr v hv), fun h => heHl (hhl h),
        fun h => by
          obtain ⟨hs1, hsw1, hdi1, hda1, hds1, hop1⟩ := hstM h
          obtain ⟨hs2, hsw2, hdi2, hda2, hds2, hop2⟩ := heSt hs1
          exact ⟨hs2, hsw2.trans hsw1, hdi2.trans hdi1, hda2.trans hda1,
            hds2.trans hds1, hop2.trans hop1⟩,
        fun wL srcL hhl0 hall0 hst0 hstE => by
          obtain ⟨hall1, hst1⟩ := hallM wL srcL hhl0 hall0
          cases hst1b : st1.stored with
          | true =>
            obtain ⟨hsw1, hop1⟩ := hst1 hst0 hst1b
            obtain ⟨_, hsw2, _, _, _, hop2⟩ := heSt hst1b
            exact ⟨hsw2.trans hsw1, hop2.trans hop1⟩
          | false => exact heAll wL srcL (hhl hhl0) hall1 hst1b hstE⟩
public theorem usize_ofNat_eq_u64_toUSize {x : UInt64} (h : x.toUSize.toNat = x.toNat) :
    x.toUSize = USize.ofNat x.toNat := by
  apply USize.toNat.inj
  have hlt : x.toUSize.toNat < 2 ^ System.Platform.numBits := x.toUSize.toFin.isLt
  rw [h]; change x.toNat = x.toNat % 2 ^ System.Platform.numBits
  exact (Nat.mod_eq_of_lt (by omega)).symm
public theorem ofFn_init_getD (ns v : Nat) :
    (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).getD v .unk =
      if v < ns then .init (UInt16.ofNat v) else .unk := by
  by_cases hv : v < ns <;> simp [Array.getD, Array.size_ofFn, hv]
public theorem seqMemSetBA_congr {w : MemWidth} {val : UInt64} {s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hf1 : s1 + n1 * w.bytes ≤ m1.size} {hf2 : s2 + n2 * w.bytes ≤ m2.size}
    (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemSetBA w val s1 n1 m1 hsz1 hf1 = seqMemSetBA w val s2 n2 m2 hsz2 hf2 := by
  subst hs; subst hn; subst hm; rfl
public theorem memAddrSpec_eq_of_beq {a b : MemAddrSpec} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  change ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && (a4 == b4)))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
public theorem memKernelOp_eq_of_beq {a b : MemKernelOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · rename_i va vb; cases va <;> cases vb <;> try cases h
    · change (_ == _) = true at h
      exact congrArg (MemKernelOp.memset ∘ MemValSrc.const) (beq_iff_eq.mp h)
    · change (_ == _) = true at h
      exact congrArg (MemKernelOp.memset ∘ MemValSrc.slot) (beq_iff_eq.mp h)
  · exact congrArg MemKernelOp.memcpy (memAddrSpec_eq_of_beq h)
public theorem memKernelDesc_eq_of_beq {a b : MemKernelDesc} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  change ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && ((a4 == b4) && ((a5 == b5) &&
    ((a6 == b6) && ((a7 == b7) && ((a8 == b8) && ((a9 == b9) && ((a10 == b10) &&
    ((a11 == b11) && ((a12 == b12) && ((a13 == b13) && (a14 == b14)))))))))))))) = true at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  rw [memWidth_eq_of_beq h1, memKernelOp_eq_of_beq h2, memAddrSpec_eq_of_beq h3, beq_iff_eq.mp h4,
    beq_iff_eq.mp h5, memLim_eq_of_beq h6, beq_iff_eq.mp h7, beq_iff_eq.mp h8, beq_iff_eq.mp h9,
    beq_iff_eq.mp h10, beq_iff_eq.mp h11, beq_iff_eq.mp h12, beq_iff_eq.mp h13, beq_iff_eq.mp h14]
public structure ValidMemDesc (ns : Nat) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : MemSymState) (desc : MemKernelDesc) : Prop where
  nsPos : 0 < ns
  nsLe : ns ≤ 65536
  stored : st.stored = true
  swEq : st.storeWidth? = some desc.width
  diEq : st.dstIdx? = some (desc.sDstIdx?.getD sIdx)
  daEq : st.dstAddr? = some desc.dst
  sub1Eq : st.dstIdxSub1 = desc.dstIdxSub1
  opEq : st.op? = some desc.op
  sIdxEq : desc.sIdx = sIdx
  limEq : desc.lim = lim
  inclEq : desc.inclusive = inclusive
  rotEq : desc.isRotated = isRotated
  hdrEq : desc.headerOff = hdr
  bodyEq : desc.bodyOff = bodyOff
  exitEq : desc.exitOff = exitOff
  sIdxLt : sIdx.toNat < ns
  sIdxNext : st.slots.getD sIdx.toNat .unk = .nextIdx sIdx desc.idx32
  dstIdxProp : desc.sDstIdx? = none ∨ ∃ sO, desc.sDstIdx? = some sO ∧ sO ≠ sIdx ∧
    sO.toNat < ns ∧ st.slots.getD sO.toNat .unk = .nextIdx sO desc.idx32
  hCmpOk : ∀ hc, hCmp? = some hc → hc.toNat < ns ∧ hc ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → hc ≠ sO) ∧ (∀ sL, lim = .slot sL → hc ≠ sL)
  fixUnrot : isRotated = false → desc.constFixup? = none
  fixOk : ∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC.toNat < ns ∧ sC ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO) ∧ st.written.getD sC.toNat false = true ∧
    st.slots.getD sC.toNat .unk = .const cVal ∧ (liveIn.getD hdr #[]).getD sC.toNat false = false
  hdrLiveSz : (liveIn.getD hdr #[]).size = ns
  exitLiveSz : (liveIn.getD exitOff #[]).size = ns
  wrSz : st.written.size = ns
  slSz : st.slots.size = ns
  limInv : memLimInvariant lim st.written ns = true
  dstInv : memAddrInvariant desc.dst st.written ns = true
  opInv : memOpInvariant desc.op st.written ns = true
  wrLiveOk : ∀ v, v < ns → st.written.getD v false = false ∨ v = sIdx.toNat ∨
    (∃ sO, desc.sDstIdx? = some sO ∧ v = sO.toNat) ∨
    (∃ sC cVal, desc.constFixup? = some (sC, cVal) ∧ v = sC.toNat) ∨
    ((liveIn.getD hdr #[]).getD v false = false ∧ (liveIn.getD exitOff #[]).getD v false = false)
public theorem ValidMemDesc.lim_lt {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sL, lim = .slot sL → sL.toNat < ns := fun sL hL => by
  have h := hv.limInv; rw [hL] at h
  unfold memLimInvariant at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
public theorem ValidMemDesc.dstIdx_ne {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx := fun sO hO => by
  rcases hv.dstIdxProp with hN | ⟨_, hS, hne, _, _⟩
  · rw [hN] at hO; cases hO
  · rw [hS] at hO; cases Option.some.inj hO; exact hv.sIdxEq.symm ▸ hne
public theorem ValidMemDesc.not_isIndScatter4 {ns hdr bo eo} {liveIn}
    {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    desc.isIndScatter4 = false := by
  unfold MemKernelDesc.isIndScatter4
  cases hw : desc.width <;> cases hop : desc.op <;> try rfl
  rename_i src; have h := hv.opInv; rw [hop] at h
  unfold memOpInvariant memAddrInvariant at h; dsimp only at h ⊢
  cases ho : src.sOff? with
  | some _ => rfl
  | none =>
    rw [ho] at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.2]; rfl
public theorem ValidMemDesc.not_isCondCopy1Stride2 {ns hdr bo eo} {liveIn}
    {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    desc.isCondCopy1Stride2 = false := by
  unfold MemKernelDesc.isCondCopy1Stride2
  cases hw : desc.width <;> cases hop : desc.op <;> try rfl
  rename_i src; have h := hv.opInv; rw [hop] at h
  unfold memOpInvariant memAddrInvariant at h; dsimp only at h ⊢
  cases ho : src.sOff? with
  | some _ => rfl
  | none =>
    rw [ho] at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.2]; rfl
private theorem beq_nextIdx_eq {v : MemSymVal} {s : Slot} {b : Bool}
    (h : (v == .nextIdx s b) = true) : v = .nextIdx s b := by
  cases v with
  | nextIdx s' b' => change (s' == s && b' == b) = true at h
                     simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | _ => cases h
private theorem beq_const_eq {v : MemSymVal} {c : UInt64} (h : (v == .const c) = true) :
    v = .const c := by
  cases v with | const c' => change (c' == c) = true at h; rw [beq_iff_eq.mp h] | _ => cases h
private theorem memAllBelow_mp {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ hi; cases hi
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi; by_cases he : i = k; · subst he; exact h.2
    exact ih h.1 i (by omega)
public theorem validateMemState_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {st : MemSymState} {desc : MemKernelDesc}
    (hv : validateMemState fn liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated hCmp? st =
      some desc) :
    ValidMemDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? st desc := by
  unfold validateMemState at hv; dsimp only at hv
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat || !st.stored) = true
  · simp [hpre] at hv
  simp only [Bool.eq_false_iff.mpr hpre, Bool.false_eq_true, ↓reduceIte] at hv
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', not_or] at hpre
  have hstT : st.stored = true := by cases h : st.stored <;> simp_all
  cases hsw : st.storeWidth? with | none => simp [hsw] at hv | some w =>
  cases hdi : st.dstIdx? with | none => simp [hsw, hdi] at hv | some dstIdx =>
  cases hda : st.dstAddr? with | none => simp [hsw, hdi, hda] at hv | some dstAddr =>
  cases hop : st.op? with | none => simp [hsw, hdi, hda, hop] at hv | some op =>
  simp only [hsw, hdi, hda, hop] at hv
  cases hnx : st.slots.getD sIdx.toNat .unk with
  | nextIdx si b32 =>
    simp only [hnx] at hv; by_cases hsi : (si == sIdx) = true; rotate_left; simp [hsi] at hv
    simp only [hsi, ↓reduceIte] at hv; have rflSi : si = sIdx := beq_iff_eq.mp hsi; subst si
    split at hv; cases hv
    rename_i sDstIdx? hsd
    have hdstProp : sDstIdx?.getD sIdx = dstIdx ∧ (sDstIdx? = none ∨ ∃ sO, sDstIdx? = some sO ∧
        sO ≠ sIdx ∧ sO.toNat < fn.numSlots.toNat ∧ st.slots.getD sO.toNat .unk = .nextIdx sO b32)
        := by
      by_cases heqI : (dstIdx == sIdx) = true
      · simp only [heqI, ↓reduceIte, Option.some.injEq] at hsd; subst hsd
        exact ⟨(beq_iff_eq.mp heqI).symm, Or.inl rfl⟩
      simp only [Bool.eq_false_iff.mpr heqI, Bool.false_eq_true, ↓reduceIte] at hsd
      cases op with | memset _ => cases hsd | memcpy _ =>
      by_cases hcO : (st.slots.getD dstIdx.toNat .unk == .nextIdx dstIdx b32 &&
          dstIdx.toNat < fn.numSlots.toNat) = true
      · simp only [hcO, ↓reduceIte, Option.some.injEq] at hsd; subst hsd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcO
        exact ⟨rfl, Or.inr ⟨dstIdx, rfl, fun h => heqI (beq_iff_eq.mpr h), hcO.2,
          beq_nextIdx_eq hcO.1⟩⟩
      · simp only [Bool.eq_false_iff.mpr hcO, Bool.false_eq_true, ↓reduceIte] at hsd; cases hsd
    obtain ⟨hcond, rfl⟩ := ite_some_eq_some hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hILt, hCmpB⟩, hFixB⟩, hHL⟩, hEL⟩, hWr⟩, hSl⟩,
      hLimI⟩, hDstI⟩, hOpI⟩, hAll⟩
    refine ⟨Nat.pos_of_ne_zero hpre.1.1, Nat.le_of_not_lt hpre.1.2, hstT, hsw,
      by dsimp only; rw [hdstProp.1]; exact hdi, hda, rfl, hop, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hILt, hnx, hdstProp.2, ?_, fun hf => by simp [hf], ?_, hHL, hEL, hWr, hSl,
      hLimI, hDstI, hOpI, ?_⟩
    · intro hc hEq; subst hEq
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hCmpB
      exact ⟨hCmpB.1.1.2, hCmpB.1.1.1,
        fun sO hO => by dsimp only at hO; rw [hO] at hCmpB; exact bne_iff_ne.mp hCmpB.1.2,
        fun sL hL => by rw [hL] at hCmpB; exact bne_iff_ne.mp hCmpB.2⟩
    · intro sC cVal hEq; dsimp only at hEq; rw [hEq] at hFixB
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hFixB
      exact ⟨hFixB.1.1.1.1.1, hFixB.1.1.1.1.2,
        fun sO hO => by dsimp only at hO; rw [hO] at hFixB; exact bne_iff_ne.mp hFixB.1.1.1.2,
        hFixB.1.1.2, beq_const_eq hFixB.1.2, hFixB.2⟩
    · intro v hvL; have hP := memAllBelow_mp hAll v hvL
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hP
      rcases hP with (((h1 | h2) | h3) | h4) | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left; cases hsd2 : sDstIdx? with
        | none => simp [hsd2] at h3
        | some sO => rw [hsd2] at h3; exact ⟨sO, rfl, beq_iff_eq.mp h3⟩
      · right; right; right; left
        cases hcf : (if isRotated = true then findConstFixup fn.numSlots.toNat st
            (liveIn.getD hdr #[]) (liveIn.getD exitOff #[]) sIdx sDstIdx? else none) with
        | none => rw [hcf] at h4; cases h4
        | some p => rw [hcf] at h4; exact ⟨p.1, p.2, rfl, beq_iff_eq.mp h4⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | _ => simp [hnx] at hv

/-! ## 1. Straight-Line Symbolic Body Soundness -/
@[expose] public def evalAddrSlotD (w : MemWidth) (addr : MemAddrSpec) (hi0 : ByteArray)
    (idxVal : UInt64) : UInt64 :=
  evalMemAddr w addr (getSlotD hi0 addr.sBase)
    (match addr.sOff? with | none => 0 | some sO => getSlotD hi0 sO) idxVal
@[expose] public def evalOpValSlotD (w : MemWidth) (op : MemKernelOp) (sIdx : Slot)
    (hi0 mem0 : ByteArray) (hmem0 : mem0.size < USize.size) : UInt64 :=
  match op with
  | .memset (.const c) => c
  | .memset (.slot sV) => getSlotD hi0 sV
  | .memcpy src =>
    let a := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    if h : a.toNat + w.bytes ≤ mem0.size then loadWidthBA w mem0 a h hmem0 else 0
@[expose] public def MemSymValSem (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) : MemSymVal → UInt64 → Prop
  | .unk, _ => True
  | .init s, v => s.toNat < ns ∧ v = getSlotD hi0 s
  | .const c, v => v = c
  | .sub1Idx idx, v => idx.toNat < ns ∧ v = getSlotD hi0 idx - 1
  | .offIdx idx sOff? off32, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = getSlotD hi0 idx
      | some sO => sO.toNat < ns ∧
        v = if off32 then (getSlotD hi0 sO + getSlotD hi0 idx) &&& 0xffffffff
            else getSlotD hi0 sO + getSlotD hi0 idx
  | .byteOff w idx sOff? off32 sub1, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = (memSub1 sub1 (getSlotD hi0 idx)) <<< w.shift.toUInt64
      | some sO => sO.toNat < ns ∧
        v = (if off32 then (getSlotD hi0 sO + memSub1 sub1 (getSlotD hi0 idx)) &&& 0xffffffff
             else getSlotD hi0 sO + memSub1 sub1 (getSlotD hi0 idx)) <<< w.shift.toUInt64
  | .ptrAddr w idx addr sub1, v =>
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
      v = evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx))
  | .loaded w src, v =>
    let a := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    ∃ h : a.toNat + w.bytes ≤ mem0.size, v = loadWidthBA w mem0 a h hmem0
  | .nextIdx idx idx32, v => idx.toNat < ns ∧ v = stepMemIdx idx32 (getSlotD hi0 idx)
public structure MemSymInv (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) (st : MemSymState) (hi mem : ByteArray) : Prop where
  slotsSz : st.slots.size = ns
  wrSz : st.written.size = ns
  hiSz : hi.size = hi0.size
  memSz : mem.size = mem0.size
  noLd : st.hasLoad = false → NoLoaded st
  unwr : ∀ s : Slot, s.toNat < ns → st.written.getD s.toNat false = false →
    getSlotD hi s = getSlotD hi0 s
  sem : ∀ s : Slot, s.toNat < ns →
    MemSymValSem ns sIdx hi0 mem0 hmem0 (st.slots.getD s.toNat .unk) (getSlotD hi s)
  memInv :
    (st.stored = false → mem = mem0) ∧
    (st.stored = true → ∃ w dstIdx dstAddr op,
      st.storeWidth? = some w ∧ st.dstIdx? = some dstIdx ∧
      st.dstAddr? = some dstAddr ∧ st.op? = some op ∧
      let a := (evalAddrSlotD w dstAddr hi0 (memSub1 st.dstIdxSub1 (getSlotD hi0 dstIdx))).toUSize
      ∃ hfit : a.toNat + w.bytes ≤ mem0.size,
        mem = storeWidthBA w mem0 a (evalOpValSlotD w op sIdx hi0 mem0 hmem0) hfit hmem0)
public theorem initMemSymState_inv {ns : Nat} {sIdx : Slot} {hCmp? : Option Slot}
    {hi0 hi mem0 : ByteArray} (hnsLe : ns ≤ 65536) (hhiSz : hi.size = hi0.size)
    (hmem0 : mem0.size < USize.size)
    (hagree : ∀ s : Slot, s.toNat < ns → hCmp? ≠ some s → getSlotD hi s = getSlotD hi0 s) :
    MemSymInv ns sIdx hi0 mem0 hmem0 (initMemSymState ns hCmp?) hi mem0 := by
  have hbase : ∀ (s : Slot), s.toNat < ns → UInt16.ofNat s.toNat = s := fun s hs =>
    UInt16.toNat.inj (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have hofSz : (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).size = ns :=
    Array.size_ofFn
  have hrepSz : (Array.replicate ns false).size = ns := Array.size_replicate
  have hnoLd0 : ∀ v w src,
      (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).getD v .unk ≠
        .loaded w src := fun _ _ _ hg => by rw [ofFn_init_getD] at hg; split at hg <;> cases hg
  have hplain : (∀ s : Slot, s.toNat < ns → getSlotD hi s = getSlotD hi0 s) →
      MemSymInv ns sIdx hi0 mem0 hmem0 (initMemSymState ns none) hi mem0 := fun hag =>
    ⟨hofSz, hrepSz, hhiSz, rfl, fun _ => hnoLd0, fun s hs _ => hag s hs, fun s hs => by
      unfold initMemSymState; dsimp only; rw [ofFn_init_getD]
      simp only [hs, ↓reduceIte, hbase s hs]; exact ⟨hs, hag s hs⟩,
      ⟨fun _ => rfl, fun h => by cases h⟩⟩
  cases hCmp? with
  | none => exact hplain fun s hs => hagree s hs (by simp)
  | some hcp =>
    unfold initMemSymState; by_cases hlt : hcp.toNat < ns
    · simp only [hlt, ↓reduceIte]
      refine ⟨by simp [Array.set!, Array.setIfInBounds, Array.size_set, hofSz, hlt],
        by simp [Array.set!, Array.setIfInBounds, Array.size_set, hrepSz, hlt], hhiSz, rfl,
        fun _ v w src hg => ?_, fun s hs hunwr => ?_, fun s hs => ?_,
        ⟨fun _ => rfl, fun h => by cases h⟩⟩
      · rw [array_getD_setBang _ _ _ _ _ (by omega)] at hg; split at hg; cases hg
        exact hnoLd0 v w src hg
      · rw [array_getD_setBang _ _ _ _ _ (by omega)] at hunwr
        have hne : s ≠ hcp := fun h => by subst h; simp at hunwr
        exact hagree s hs (fun h => hne (Option.some.inj h).symm)
      · rw [array_getD_setBang _ _ _ _ _ (by omega)]
        by_cases heq : s.toNat = hcp.toNat; · simp [heq, MemSymValSem]
        simp only [heq, ↓reduceIte]; rw [ofFn_init_getD]; simp only [hs, ↓reduceIte, hbase s hs]
        exact ⟨hs, hagree s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)⟩
    · simp only [hlt, ↓reduceIte]
      exact hplain fun s hs => hagree s hs (fun h => hlt (by cases h; exact hs))
private theorem resolveMemPtr?_sem {ns : Nat} {sIdx : Slot} {hi0 mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {w : MemWidth} {sv : MemSymVal} {v : UInt64}
    {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool}
    (hres : resolveMemPtr? w sv = some (idx, addr, sub1))
    (hsem : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
    v = evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx)) := by
  unfold resolveMemPtr? at hres; split at hres
  · rename_i w' _ _ _; by_cases hw : (w' == w) = true; rotate_left; simp [hw] at hres
    simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres; cases memWidth_eq_of_beq hw; exact hsem
  · simp only [Option.some.injEq, Prod.mk.injEq] at hres; obtain ⟨rfl, rfl, rfl⟩ := hres
    rcases hsem with ⟨hidx, hb, hv⟩
    refine ⟨hidx, hb, (fun _ h => by cases h), ?_⟩
    unfold evalAddrSlotD evalMemAddr; dsimp only [memSub1]
    rw [hv, show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0]
    exact UInt64.toNat.inj (by simp [UInt64.toNat_add])
  · cases hres
private theorem resolveIndexedAddr?_sem {ns : Nat} {sIdx : Slot} {hi0 hi mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {st : MemSymState} {b i : Slot} {disp : UInt64}
    {idx : Slot} {addr : MemAddrSpec}
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem0)
    (hres : resolveIndexedAddr? st b i disp = some (idx, addr)) :
    b.toNat < ns ∧ i.toNat < ns ∧ idx.toNat < ns ∧ addr.sBase.toNat < ns ∧
    (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
    getSlotD hi b + getSlotD hi i + disp = evalAddrSlotD .w1 addr hi0 (getSlotD hi0 idx) ∧
    getSlotD hi b + (getSlotD hi i <<< 2) + disp =
      evalAddrSlotD .w4 addr hi0 (getSlotD hi0 idx) := by
  unfold resolveIndexedAddr? at hres
  cases hb : st.slots.getD b.toNat .unk <;> simp only [hb] at hres
  case init base =>
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hb]; intro h; cases h)
    have hsemB := hinv.sem b hbLt; rw [hb] at hsemB
    cases hi' : st.slots.getD i.toNat .unk <;> simp only [hi'] at hres
    case init idx' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      have hiLt : i.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hi']; intro h; cases h)
      have hsemI := hinv.sem i hiLt; rw [hi'] at hsemI
      refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h), ?_, ?_⟩ <;>
        (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2]
         first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
    case offIdx idx' sOff? off32 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      have hiLt : i.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hi']; intro h; cases h)
      have hsemI := hinv.sem i hiLt; rw [hi'] at hsemI
      cases sOff? with
      | none =>
        refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h), ?_, ?_⟩ <;>
          (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2]
           first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
      | some sO =>
        refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h; exact hsemI.2.1), ?_, ?_⟩ <;>
          (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2.2]
           first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
    all_goals cases hres
  all_goals cases hres
section SymExec
variable {P : Prog} {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray}
  {st st' : MemSymState} {pc : USize}
private theorem memSymInv_setSlot {hmem0 : mem0.size < USize.size} {d : Slot} {sv : MemSymVal}
    {v : UInt64} (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem) (hset : st.setSlot d sv = some st')
    (hnl : st'.hasLoad = false → ∀ w src, sv ≠ .loaded w src)
    (hsemV : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    let hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns)
      (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1
    MemSymInv ns sIdx hi0 mem0 hmem0 st' (Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0)) mem := by
  obtain ⟨hdLt, hs1, hs2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ :=
    setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
  refine ⟨hs1, hs2, (Frame.set_size ..).trans hinv.hiSz, hinv.memSz,
    fun hhlF u w src hget => ?_, fun s hs hunwr => ?_, fun s hs => ?_,
    ⟨fun hf => hinv.memInv.1 (hst.symm.trans hf),
      fun ht => by rw [hsw, hdi, hda, hds, hop]; exact hinv.memInv.2 (hst.symm.trans ht)⟩⟩
  · rw [hgS] at hget; split at hget
    · exact hnl hhlF w src hget
    · exact hinv.noLd (hhl.symm.trans hhlF) u w src hget
  · rw [hgW] at hunwr; have hne : s ≠ d := fun heq => by subst heq; simp at hunwr
    simp only [show s.toNat ≠ d.toNat from fun h => hne (UInt16.toNat.inj h), ↓reduceIte] at hunwr
    rw [getSlotD_set hd hhi]; simp only [hne, ↓reduceIte]; exact hinv.unwr s hs hunwr
  · rw [hgS, getSlotD_set hd hhi]; by_cases heq : s = d
    · subst heq; simp only [↓reduceIte]; exact hsemV
    · simp only [heq, show s.toNat ≠ d.toNat from fun h => heq (UInt16.toNat.inj h), ↓reduceIte]
      exact hinv.sem s hs
private theorem memSymInv_reg_step {d : Slot} {sv : MemSymVal} {v : UInt64} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hset : st.setSlot d sv = some st')
    (hnl : st'.hasLoad = false → ∀ w src, sv ≠ .loaded w src)
    (hsemV : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (haux : ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size),
      vmStep0 P pc hi mem hmem hhi ins hins =
        .next (pc + 1) (Frame.set hi d v hd hhi) mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hd := slotOk_of_lt (hinv.hiSz.symm ▸ hns) (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1
  exact ⟨Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0), mem,
    .one hpc (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcode hcr hins
      (haux hd (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0)),
    memSymInv_setSlot hns hhi0 hinv hset hnl hsemV⟩
private theorem exec_scale_step {d a : Slot} {w : MemWidth} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hmk : ∀ (hd : Frame.SlotOk hi d) (_ : Frame.SlotOk hi a) (hmem : mem.size < USize.size)
        (hhi : hi.size < USize.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a <<< w.shift.toUInt64) hd hhi)
            mem ⟨[], [], 0, 0⟩)
    (hinner : (match st.slots.getD a.toNat .unk with
      | .init idx => st.setSlot d (.byteOff w idx none false false)
      | .sub1Idx idx => st.setSlot d (.byteOff w idx none false true)
      | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32 false)
      | _ => none) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  let Goal := ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
    MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem'
  have go : ∀ {sv}, st.slots.getD a.toNat .unk ≠ .unk → st.setSlot d sv = some st' →
      MemSymValSem ns sIdx hi0 mem0 hmem0 sv (getSlotD hi a <<< w.shift.toUInt64) →
      (st'.hasLoad = false → ∀ w' src', sv ≠ .loaded w' src') → Goal := fun hne hset hsem hnl => by
    obtain ⟨hins, haux⟩ := hmk (slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1)
      (slotOk_of_lt hnsHi (hinv.slotsSz ▸ getD_ne_unk_lt hne))
      (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0)
    exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode hcr hinv hset hnl hsem hins
      (fun _ _ _ => haux)
  cases hv : st.slots.getD a.toNat .unk with
  | init _ =>
    simp only [hv] at hinner
    have hA := hinv.sem a (hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h))
    rw [hv] at hA
    exact go (by rw [hv]; intro h; cases h) hinner ⟨hA.1, by rw [hA.2]; rfl⟩
      (fun _ _ _ h => by cases h)
  | sub1Idx _ =>
    simp only [hv] at hinner
    have hA := hinv.sem a (hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h))
    rw [hv] at hA
    exact go (by rw [hv]; intro h; cases h) hinner ⟨hA.1, by rw [hA.2]; rfl⟩
      (fun _ _ _ h => by cases h)
  | offIdx _ sOff? _ =>
    simp only [hv] at hinner
    have hA := hinv.sem a (hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h))
    rw [hv] at hA
    exact go (by rw [hv]; intro h; cases h) hinner
      (by cases sOff? with
        | none => exact ⟨hA.1, by rw [hA.2]; rfl⟩
        | some _ => exact ⟨hA.1, hA.2.1, by rw [hA.2.2]; rfl⟩)
      (fun _ _ _ h => by cases h)
  | _ => simp [hv] at hinner
private theorem exec_addM_step {d a b : Slot} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.addM d a b mask) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  let Goal := ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
    MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem'
  have goAdd : ∀ {sv}, a.toNat < ns → b.toNat < ns → st.setSlot d sv = some st' →
      (st'.hasLoad = false → ∀ w' src', sv ≠ .loaded w' src') →
      MemSymValSem ns sIdx hi0 mem0 hmem0 sv ((getSlotD hi a + getSlotD hi b) &&& mask) → Goal :=
    fun haLt hbLt hset hnl hsem =>
      memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hset hnl hsem
        ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1,
         slotOk_of_lt hnsHi haLt, slotOk_of_lt hnsHi hbLt⟩
        (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi',
            ← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi'])
  have haddBO : ∀ (s1 s2 base : Slot) (w : MemWidth) (idx : Slot) (sOff? : Option Slot)
      (off32 sub1 : Bool), mask = 0xffffffffffffffff → st.slots.getD s1.toNat .unk = .init base →
      st.slots.getD s2.toNat .unk = .byteOff w idx sOff? off32 sub1 →
      (s1 = a ∧ s2 = b ∨ s1 = b ∧ s2 = a) →
      st.setSlot d (.ptrAddr w idx { sBase := base, sOff? := sOff?, off32 := off32, disp := 0 }
          sub1) =
        some st' → Goal := fun s1 s2 base w idx sOff? off32 sub1 hmEq h1 h2 hor hset => by
    have h1L : s1.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [h1]; intro h; cases h)
    have h2L : s2.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [h2]; intro h; cases h)
    have hS1 := hinv.sem s1 h1L; rw [h1] at hS1; have hS2 := hinv.sem s2 h2L; rw [h2] at hS2
    have hab : a.toNat < ns ∧ b.toNat < ns ∧
        getSlotD hi a + getSlotD hi b = getSlotD hi s1 + getSlotD hi s2 := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1L, h2L, rfl⟩
      · exact ⟨h2L, h1L, UInt64.add_comm ..⟩
    refine goAdd hab.1 hab.2.1 hset (fun _ _ _ h => by cases h) ?_
    rw [hmEq, u64_and_all1]; cases sOff? with
    | none => exact ⟨hS2.1, hS1.1, (fun _ h => by cases h), by
        unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2]; simp⟩
    | some _ => exact ⟨hS2.1, hS1.1, (fun _ h => by cases h; exact hS2.2.1), by
        unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2.2]; simp⟩
  have haddII : ∀ (sA sB : Slot) (off32 : Bool),
      mask = (if off32 then 0xffffffff else 0xffffffffffffffff) →
      st.slots.getD a.toNat .unk = .init sA → st.slots.getD b.toNat .unk = .init sB →
      (if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) off32)
       else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) off32)
       else none) = some st' → Goal := fun sA sB off32 hmEq hva hvb hst => by
    have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hvb]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    by_cases hc1 : (sB == sIdx && sA != sIdx) = true
    · simp only [hc1, ↓reduceIte] at hst; cases beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc1).1
      exact goAdd haLt hbLt hst (fun _ _ _ h => by cases h)
        ⟨hB.1, hA.1, by rw [hA.2, hB.2, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
    by_cases hc2 : (sA == sIdx && sB != sIdx) = true; rotate_left; simp [hc1, hc2] at hst
    simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hst
    cases beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc2).1
    exact goAdd haLt hbLt hst (fun _ _ _ h => by cases h)
      ⟨hA.1, hB.1, by
        rw [hA.2, hB.2, UInt64.add_comm, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
  unfold stepMemSym at hstep; dsimp only at hstep
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · simp only [hm64, ↓reduceIte] at hstep; have hmEq := beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk <;> cases hvb : st.slots.getD b.toNat .unk <;>
      simp only [hva, hvb] at hstep
    case init.byteOff base w idx sOff? off32 sub1 =>
      exact haddBO a b base w idx sOff? off32 sub1 hmEq hva hvb (Or.inl ⟨rfl, rfl⟩) hstep
    case byteOff.init w idx sOff? off32 sub1 base =>
      exact haddBO b a base w idx sOff? off32 sub1 hmEq hvb hva (Or.inr ⟨rfl, rfl⟩) hstep
    case init.init sA sB => exact haddII sA sB false hmEq hva hvb hstep
    all_goals cases hstep
  by_cases hm32 : (mask == 0xffffffff) = true; rotate_left; simp [hm64, hm32] at hstep
  simp only [hm64, hm32, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hva : st.slots.getD a.toNat .unk <;> cases hvb : st.slots.getD b.toNat .unk <;>
    simp only [hva, hvb] at hstep
  case init.init sA sB => exact haddII sA sB true (beq_iff_eq.mp hm32) hva hvb hstep
  all_goals cases hstep
private theorem exec_addI_step {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addI d a imm mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.addI d a imm mask) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  unfold stepMemSym at hstep; dsimp only at hstep
  by_cases hinc : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
  · simp only [hinc, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hinc; obtain ⟨rfl, hm⟩ := hinc
    cases hva : st.slots.getD a.toNat .unk with
    | init idx =>
      simp only [hva] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      have hstepEq : (getSlotD hi0 idx + 1) &&& mask =
          stepMemIdx (mask == 0xffffffff) (getSlotD hi0 idx) := by
        rcases hm with rfl | rfl; · unfold stepMemIdx; rw [u64_and_all1]; rfl
        rfl
      refine memSymInv_reg_step (v := (getSlotD hi0 idx + 1) &&& mask) hns hhi0 hmem0 hpc hcode rfl
        hinv hstep (fun _ _ _ h => by cases h) ⟨hA.1, hstepEq⟩
        ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
         slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2])
    | _ => simp [hva] at hstep
  simp only [Bool.eq_false_iff.mpr hinc, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hm64 : (mask == 0xffffffffffffffff) = true; rotate_left; simp [hm64] at hstep
  simp only [hm64, ↓reduceIte] at hstep; have hmEq := beq_iff_eq.mp hm64
  cases hva : st.slots.getD a.toNat .unk with
  | ptrAddr w idx addr sub1 =>
    simp only [hva] at hstep
    have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA
    refine memSymInv_reg_step (v := getSlotD hi a + imm) hns hhi0 hmem0 hpc hcode rfl hinv hstep
      (fun _ _ _ h => by cases h)
      ⟨hA.1, hA.2.1, hA.2.2.1, by
        rw [hA.2.2.2]; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
      ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
       slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hmEq, u64_and_all1])
  | _ => simp [hva] at hstep
private theorem exec_subI_step {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .subI d a imm mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.subI d a imm mask) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  unfold stepMemSym at hstep; dsimp only at hstep
  by_cases hc : (imm == 1 && mask == 0xffffffffffffffff) = true; rotate_left; simp [hc] at hstep
  simp only [hc, ↓reduceIte] at hstep
  simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨rfl, rfl⟩ := hc
  cases hva : st.slots.getD a.toNat .unk with
  | init idx =>
    simp only [hva] at hstep
    have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA
    refine memSymInv_reg_step (v := getSlotD hi0 idx - 1) hns hhi0 hmem0 hpc hcode rfl hinv hstep
      (fun _ _ _ h => by cases h) ⟨hA.1, rfl⟩
      ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
       slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2, u64_and_all1])
  | _ => simp [hva] at hstep
private theorem exec_ld_step {d : Slot} {w : MemWidth} {mask : UInt64} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec × Bool)} {f : MemAddrSpec → MemAddrSpec}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (if !st.stored && !st.hasLoad && mask == w.loadMask then
        match res? with
        | some (idx, addr, false) =>
          if idx == sIdx then MemSymState.setSlot { st with hasLoad := true } d (.loaded w (f addr))
          else none
        | _ => none else none) = some st')
    (hldFit : ∀ wL srcL, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' wL srcL →
      (evalAddrSlotD wL srcL hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wL.bytes ≤ mem0.size)
    (hvm : ∀ addr, st.stored = false → res? = some (sIdx, addr, false) →
      ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  by_cases hc : (!st.stored && !st.hasLoad && mask == w.loadMask) = true
  rotate_left; simp [hc] at hres
  simp only [hc, ↓reduceIte] at hres
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨hst0, hhl0⟩, hmask⟩ := hc
  cases hr : res? with
  | none => rw [hr] at hres; cases hres
  | some p =>
    rcases p with ⟨idx, addr, sub1⟩; simp only [hr] at hres
    cases sub1 with
    | true => cases hres
    | false =>
      by_cases hiq : (idx == sIdx) = true; rotate_left; simp [hiq] at hres
      simp only [hiq, ↓reduceIte] at hres; cases beq_iff_eq.mp hiq
      obtain ⟨hdLt, _, _, hhl1, _, _, _, _, _, _, hgS, _⟩ :=
        setSlot_props (st := { st with hasLoad := true }) ⟨hinv.slotsSz, hinv.wrSz⟩ hres
      have hfit0 := hldFit w (f addr) hhl0 hhl1 (fun u w' src' hg => by
        rw [hgS] at hg; split at hg
        · cases hg; exact ⟨rfl, rfl⟩
        · exact absurd hg (hinv.noLd hhl0 u w' src'))
      have hmEq : mem = mem0 := hinv.memInv.1 hst0
      have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
      have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
      have hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
      obtain ⟨hins, hstep⟩ := hvm addr hst0 hr hd hmem hhi (hmEq ▸ hfit0)
      have hinv1 : MemSymInv ns sIdx hi0 mem0 hmem0 { st with hasLoad := true } hi mem :=
        ⟨hinv.slotsSz, hinv.wrSz, hinv.hiSz, hinv.memSz, (fun hf => by cases hf),
         hinv.unwr, hinv.sem, hinv.memInv⟩
      have hval : loadWidthBA w mem _ (hmEq ▸ hfit0) hmem &&& mask =
          loadWidthBA w mem0 _ hfit0 hmem0 := by rw [hmask, loadWidthBA_mask]; subst hmEq; rfl
      exact ⟨Frame.set hi d _ hd hhi, mem, .one hpc hmem hhi hcode hcr hins hstep,
        memSymInv_setSlot hns hhi0 hinv1 hres (fun hf => absurd hhl1 (by simp [hf]))
          ⟨hfit0, hval⟩⟩
private theorem exec_ld_idx_step {d : Slot} {w : MemWidth} {mask : UInt64} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec)}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (if !st.stored && !st.hasLoad && mask == w.loadMask then
        match res? with
        | some (idx, addr) =>
          if idx == sIdx then MemSymState.setSlot { st with hasLoad := true } d (.loaded w addr)
          else none
        | none => none else none) = some st')
    (hldFit : ∀ wL srcL, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' wL srcL →
      (evalAddrSlotD wL srcL hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wL.bytes ≤ mem0.size)
    (hvm : ∀ addr, st.stored = false → res? = some (sIdx, addr) →
      ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w addr hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w addr hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' :=
  exec_ld_step (res? := res?.map fun p => (p.1, p.2, false)) (f := id)
    hns hhi0 hmem0 hpc hcode hcr hinv (by cases res? <;> exact hres) hldFit
    (fun addr hst0 hr => by
      cases h : res? with
      | none => simp [h] at hr
      | some p =>
        simp [h] at hr; rcases p with ⟨i, a⟩; obtain ⟨rfl, rfl⟩ := hr; exact hvm a hst0 h)
private theorem exec_st_step {v : Slot} {w : MemWidth} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec × Bool)} {f : MemAddrSpec → MemAddrSpec}
    (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (match res? with
      | some (idx, addr, sub1) => stepMemStore st w idx (f addr) v sub1 | none => none) = some st')
    (hstFit : ∀ wS dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some wS → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD wS dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        wS.bytes ≤ mem0.size)
    (hvm : ∀ idx addr sub1, st.stored = false → res? = some (idx, addr, sub1) → v.toNat < ns →
      ∀ (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w (f addr) hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1) hi
          (storeWidthBA w mem
            (evalAddrSlotD w (f addr) hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize
            (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  cases hr : res? with
  | none => rw [hr] at hres; cases hres
  | some p =>
    rcases p with ⟨idx, addr, sub1⟩; simp only [hr] at hres
    obtain ⟨hst0, hst1, hsl, hwr, hhl, hsw, hdi, hda, hds, op, hop, hmatch⟩ :=
      stepMemStore_props hres
    have hmEq : mem = mem0 := hinv.memInv.1 hst0
    have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
    have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
    have hvLt : v.toNat < ns :=
      hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hmatch; exact hmatch)
    have hfit0 := hstFit w idx (f addr) sub1 op hst0 hst1 hsw hdi hda hds hop
    have hvEq : getSlotD hi v = evalOpValSlotD w op sIdx hi0 mem0 hmem0 := by
      have hsemV := hinv.sem v hvLt
      cases hv : st.slots.getD v.toNat .unk with
      | init _ => rw [hv] at hmatch hsemV; rw [hmatch.2]; exact hsemV.2
      | const _ => rw [hv] at hmatch hsemV; rw [hmatch.2]; exact hsemV
      | loaded _ _ =>
        rw [hv] at hmatch hsemV; obtain ⟨_, rfl, rfl⟩ := hmatch; obtain ⟨hfitS, hvS⟩ := hsemV
        unfold evalOpValSlotD; simp only [hfitS, ↓reduceDIte]; exact hvS
      | _ => rw [hv] at hmatch; exact False.elim hmatch
    obtain ⟨hins, hstep⟩ := hvm idx addr sub1 hst0 hr hvLt hmem hhi (hmEq ▸ hfit0)
    have hmemEq' : storeWidthBA w mem _ (getSlotD hi v) (hmEq ▸ hfit0) hmem =
        storeWidthBA w mem0 _ (evalOpValSlotD w op sIdx hi0 mem0 hmem0) hfit0 hmem0 := by
      subst hmEq; rw [hvEq]
    exact ⟨hi, _, .one hpc hmem hhi hcode hcr hins hstep,
      hsl ▸ hinv.slotsSz, hwr ▸ hinv.wrSz, hinv.hiSz, (storeWidthBA_size ..).trans hinv.memSz,
      fun hf u w' src' => hsl ▸ hinv.noLd (hhl.symm.trans hf) u w' src',
      fun s hs hunwr => hinv.unwr s hs (hwr ▸ hunwr), fun s hs => hsl ▸ hinv.sem s hs,
      ⟨fun hf => absurd hst1 (by simp [hf]),
       fun _ => ⟨w, idx, f addr, op, hsw, hdi, hda, hop, hds ▸ hfit0,
         by cases hds; exact hmemEq'⟩⟩⟩
private theorem exec_st_idx_step {v : Slot} {w : MemWidth} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec)}
    (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (match res? with
      | some (idx, addr) => stepMemStore st w idx addr v false | none => none) = some st')
    (hstFit : ∀ wS dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some wS → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD wS dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        wS.bytes ≤ mem0.size)
    (hvm : ∀ idx addr, st.stored = false → res? = some (idx, addr) → v.toNat < ns →
      ∀ (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1) hi
          (storeWidthBA w mem (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize
            (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' :=
  exec_st_step (res? := res?.map fun p => (p.1, p.2, false)) (f := id)
    hhi0 hmem0 hpc hcode hcr hinv (by cases res? <;> exact hres) hstFit
    (fun idx addr sub1 hst0 hr => by
      cases h : res? with
      | none => simp [h] at hr
      | some p =>
        simp [h] at hr; rcases p with ⟨i, a⟩; obtain ⟨rfl, rfl, rfl⟩ := hr
        exact hvm i a hst0 h)
private theorem stepMemSym_exec {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st ins = some st')
    (hldFit : ∀ w src, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' w src →
      (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat + w.bytes ≤ mem0.size)
    (hstFit : ∀ w dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some w → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD w dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        w.bytes ≤ mem0.size) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have ptrEq : ∀ {w : MemWidth} {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool} (a : Slot)
      (hhi : hi.size < USize.size),
      resolveMemPtr? w (st.slots.getD a.toNat .unk) = some (idx, addr, sub1) →
      ∃ ha : Frame.SlotOk hi a, (Frame.get hi a ha hhi).toUSize =
        (evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize := fun a hhi hr => by
    have haLt : a.toNat < ns :=
      hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
    exact ⟨slotOk_of_lt hnsHi haLt, by
      rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi,
        (resolveMemPtr?_sem hr (hinv.sem a haLt)).2.2.2]⟩
  have dispEq : ∀ {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool} (b : Slot) (disp : UInt64)
      (hhi : hi.size < USize.size),
      resolveMemPtr? .w8 (st.slots.getD b.toNat .unk) = some (idx, addr, sub1) →
      ∃ hb : Frame.SlotOk hi b, (Frame.get hi b hb hhi + disp).toUSize =
        (evalAddrSlotD .w8 { addr with disp := addr.disp + disp } hi0
          (memSub1 sub1 (getSlotD hi0 idx))).toUSize := fun b disp hhi hr => by
    have ⟨hb, he⟩ := ptrEq b hhi hr
    have hbLt : b.toNat < ns :=
      hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
    exact ⟨hb, by
      rw [← getSlotD_eq hb hhi, (resolveMemPtr?_sem hr (hinv.sem b hbLt)).2.2.2]
      congr 1; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
  have idxEq : ∀ {idx : Slot} {addr : MemAddrSpec} (b i : Slot) (disp : UInt64)
      (hhi : hi.size < USize.size),
      st.stored = false → resolveIndexedAddr? st b i disp = some (idx, addr) →
      ∃ (hb : Frame.SlotOk hi b) (hi_ : Frame.SlotOk hi i),
        (Frame.get hi b hb hhi + Frame.get hi i hi_ hhi + disp).toUSize =
          (evalAddrSlotD .w1 addr hi0 (getSlotD hi0 idx)).toUSize ∧
        (Frame.get hi b hb hhi + (Frame.get hi i hi_ hhi <<< 2) + disp).toUSize =
          (evalAddrSlotD .w4 addr hi0 (getSlotD hi0 idx)).toUSize := fun b i disp hhi hst0 hr => by
    have hix := resolveIndexedAddr?_sem (hinv.memInv.1 hst0 ▸ hinv) hr
    exact ⟨slotOk_of_lt hnsHi hix.1, slotOk_of_lt hnsHi hix.2.1,
      by rw [← getSlotD_eq (slotOk_of_lt hnsHi hix.1) hhi,
        ← getSlotD_eq (slotOk_of_lt hnsHi hix.2.1) hhi, hix.2.2.2.2.2.1],
      by rw [← getSlotD_eq (slotOk_of_lt hnsHi hix.1) hhi,
        ← getSlotD_eq (slotOk_of_lt hnsHi hix.2.1) hhi, hix.2.2.2.2.2.2]⟩
  have hcopy : ∀ (d a : Slot), isCallOrRet ins = false →
      (∀ (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a),
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins, ∀ hmem' hhi',
          vmStep0 P pc hi mem hmem' hhi' ins hins =
            .next (pc + 1) (Frame.set hi d (getSlotD hi a) hd hhi') mem ⟨[], [], 0, 0⟩) →
      (if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk) else none) =
        some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
    intro d a hnc hvm hst; split at hst; rotate_left; cases hst
    rename_i ha; have haLt : a.toNat < ns := hinv.slotsSz ▸ ha
    have ⟨hdLt, _, _, hhlEq, _⟩ := setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hst
    have ⟨hok, hvmEq⟩ := hvm (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt)
    exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode hnc hinv hst
      (fun hf w src => by
        simpa [Array.getD, ha] using hinv.noLd (hhlEq.symm.trans hf) a.toNat w src)
      (by simpa [Array.getD, ha] using hinv.sem a haLt) hok (fun _ hmem' hhi' => hvmEq hmem' hhi')
  have doScale : ∀ {d a : Slot} {w : MemWidth} {v1 : UInt64},
      (∀ (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hmem : mem.size < USize.size)
          (hhi : hi.size < USize.size),
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          vmStep0 P pc hi mem hmem hhi ins hins =
            .next (pc + 1) (Frame.set hi d v1 hd hhi) mem ⟨[], [], 0, 0⟩) →
      v1 = getSlotD hi a <<< w.shift.toUInt64 → isCallOrRet ins = false →
      (match st.slots.getD a.toNat .unk with
        | .init idx => st.setSlot d (.byteOff w idx none false false)
        | .sub1Idx idx => st.setSlot d (.byteOff w idx none false true)
        | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32 false)
        | _ => none) = some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := fun hmk hv1 hnc hinner =>
    exec_scale_step hns hhi0 hmem0 hpc hcode hnc hinv
      (fun hd ha hm hh => hv1 ▸ hmk hd ha hm hh) hinner
  unfold stepMemSym at hstep; split at hstep
  · rename_i d a; exact hcopy d a rfl (fun hd ha =>
      ⟨⟨hd, ha⟩, fun _ hhi' => by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩)
      hstep
  · rename_i d a; exact hcopy d a rfl (fun hd ha =>
      ⟨⟨hd, ha⟩, fun _ hhi' => by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩)
      hstep
  · rename_i d imm
    exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep (fun _ _ _ h => by cases h)
      rfl (slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1) (fun _ _ _ => rfl)
  · rename_i d a mask; cases hv : st.slots.getD a.toNat .unk with
    | const _ =>
      simp only [hv] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep (fun _ _ _ h => by cases h)
        rfl ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
          slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA])
    | loaded w src =>
      simp only [hv] at hstep
      by_cases hm : (mask == w.loadMask) = true; rotate_left; simp [hm] at hstep
      simp only [hm, ↓reduceIte] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      have ⟨hdLt, _, _, hhlEq, _⟩ := setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep
      exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep
        (fun hf _ _ h => by cases h; exact hinv.noLd (hhlEq.symm.trans hf) a.toNat w src hv) hA
        ⟨slotOk_of_lt hnsHi hdLt, slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2, beq_iff_eq.mp hm,
            loadWidthBA_mask])
    | _ => simp [hv] at hstep
  · rename_i d a amt mask
    by_cases hm : (mask == 0xffffffffffffffff) = true; rotate_left; simp [hm] at hstep
    simp only [hm, ↓reduceIte] at hstep; have hmEq := beq_iff_eq.mp hm
    have hmk : ∀ hd ha hm' hhi', ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.shlI d a amt mask),
        vmStep0 P pc hi mem hm' hhi' (.shlI d a amt mask) hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a <<< amt.toUInt64) hd hhi')
            mem ⟨[], [], 0, 0⟩ :=
      fun hd ha _ hhi' => ⟨⟨hd, ha⟩, by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi', hmEq, u64_and_all1]⟩
    by_cases h2 : (amt == 2) = true
    · simp only [h2, ↓reduceIte] at hstep
      exact doScale (w := .w4) hmk (by rw [beq_iff_eq.mp h2]; rfl) rfl hstep
    by_cases h3 : (amt == 3) = true; rotate_left; simp [h2, h3] at hstep
    simp only [h2, h3, Bool.false_eq_true, ↓reduceIte] at hstep
    exact doScale (w := .w8) hmk (by rw [beq_iff_eq.mp h3]; rfl) rfl hstep
  · rename_i d a imm mask
    by_cases hm : (mask == 0xffffffffffffffff) = true; rotate_left; simp [hm] at hstep
    simp only [hm, ↓reduceIte] at hstep; have hmEq := beq_iff_eq.mp hm
    have hmk : ∀ hd ha hm' hhi', ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.mulI d a imm mask),
        vmStep0 P pc hi mem hm' hhi' (.mulI d a imm mask) hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a * imm) hd hhi') mem ⟨[], [], 0, 0⟩ :=
      fun hd ha _ hhi' => ⟨⟨hd, ha⟩, by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi', hmEq, u64_and_all1]⟩
    by_cases h4 : (imm == 4) = true
    · simp only [h4, ↓reduceIte] at hstep
      exact doScale (w := .w4) hmk (by rw [beq_iff_eq.mp h4, u64_mul4_eq_shl2]; rfl) rfl hstep
    by_cases h8 : (imm == 8) = true; rotate_left; simp [h4, h8] at hstep
    simp only [h4, h8, Bool.false_eq_true, ↓reduceIte] at hstep
    exact doScale (w := .w8) hmk (by rw [beq_iff_eq.mp h8, u64_mul8_eq_shl3]; rfl) rfl hstep
  · exact exec_addM_step hns hhi0 hmem0 hpc hcode hinv hstep
  · exact exec_addI_step hns hhi0 hmem0 hpc hcode hinv hstep
  · exact exec_subI_step hns hhi0 hmem0 hpc hcode hinv hstep
  · rename_i d a mask; exact exec_ld_step (w := .w1) (f := id) hns hhi0 hmem0 hpc hcode rfl hinv
      hstep hldFit (fun _ _ hr hd hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; ldPtr_vm hd ha hmem' hhi' he hfit)
  · rename_i d a mask; exact exec_ld_step (w := .w4) (f := id) hns hhi0 hmem0 hpc hcode rfl hinv
      hstep hldFit (fun _ _ hr hd hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; ldPtr_vm hd ha hmem' hhi' he hfit)
  · rename_i d a mask; exact exec_ld_step (w := .w8) (f := id) hns hhi0 hmem0 hpc hcode rfl hinv
      hstep hldFit (fun _ _ hr hd hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; ldPtr_vm hd ha hmem' hhi' he hfit)
  · rename_i d b i disp mask
    exact exec_ld_idx_step (w := .w1) hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit
      (fun _ hst0 hr hd _ hhi' hfit => by
        obtain ⟨hb, hi_, haEq, _⟩ := idxEq b i disp hhi' hst0 hr
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨hd, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld1_congr haEq _ (by omega)]⟩)
  · rename_i d b i disp mask
    exact exec_ld_idx_step (w := .w4) hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit
      (fun _ hst0 hr hd hmem' hhi' hfit => by
        obtain ⟨hb, hi_, _, haEq⟩ := idxEq b i disp hhi' hst0 hr
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨hd, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]
          rw [ld4_congr haEq _ (by omega) hmem']⟩)
  · rename_i d b disp mask
    exact exec_ld_step (w := .w8) (f := fun a => { a with disp := a.disp + disp })
      hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit (fun _ _ hr hd hmem' hhi' hfit => by
        obtain ⟨hb, haEq⟩ := dispEq b disp hhi' hr
        simp only [memSub1, Bool.false_eq_true, ↓reduceIte] at haEq
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨hd, hb, fun _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld8_congr haEq _ (by omega) hmem']⟩)
  · rename_i v a; exact exec_st_step (w := .w1) (f := id) hhi0 hmem0 hpc hcode rfl hinv hstep
      hstFit (fun _ _ _ _ hr hvL hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hmem' hhi' he hfit)
  · rename_i v a; exact exec_st_step (w := .w4) (f := id) hhi0 hmem0 hpc hcode rfl hinv hstep
      hstFit (fun _ _ _ _ hr hvL hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hmem' hhi' he hfit)
  · rename_i v a; exact exec_st_step (w := .w8) (f := id) hhi0 hmem0 hpc hcode rfl hinv hstep
      hstFit (fun _ _ _ _ hr hvL hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hmem' hhi' he hfit)
  · rename_i v b i disp
    exact exec_st_idx_step (w := .w1) hhi0 hmem0 hpc hcode rfl hinv hstep hstFit
      (fun _ _ hst0 hr hvL _ hhi' hfit => by
        obtain ⟨hb, hi_, haEq, _⟩ := idxEq b i disp hhi' hst0 hr
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp [vmStep0, VM.stepSafeAux, storeWidthBA]
          rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hhi']; congr 1
          exact st1_congr _ haEq _ (by omega)⟩)
  · rename_i v b i disp
    exact exec_st_idx_step (w := .w4) hhi0 hmem0 hpc hcode rfl hinv hstep hstFit
      (fun _ _ hst0 hr hvL hmem' hhi' hfit => by
        obtain ⟨hb, hi_, _, haEq⟩ := idxEq b i disp hhi' hst0 hr
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
          simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hhi']; congr 1
          exact st4_congr _ haEq _ (by omega) hmem'⟩)
  · rename_i v b disp
    exact exec_st_step (w := .w8) (f := fun a => { a with disp := a.disp + disp })
      hhi0 hmem0 hpc hcode rfl hinv hstep hstFit (fun _ _ _ _ hr hvL hmem' hhi' hfit => by
        obtain ⟨hb, haEq⟩ := dispEq b disp hhi' hr; simp only [MemWidth.bytes] at hfit
        exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, fun _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
          simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hhi']; congr 1
          exact st8_congr _ haEq _ (by omega) hmem'⟩)
  · cases hstep

end SymExec
public theorem evalMemBody_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns stopOff fuel cur : Nat} {sIdx : Slot} {stopAtExact : Bool}
    {wEnd : MemWidth} {dstIdxEnd : Slot} {dstAddrEnd : MemAddrSpec} {sub1End : Bool}
    {opEnd : MemKernelOp} {hi0 hi mem0 mem : ByteArray} {st stEnd : MemSymState}
    (hwf : Prog.wf P = true) (hstopLt : stopOff < slice.size)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (heval : evalMemBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stEnd)
    (hstoredE : stEnd.stored = true) (hswE : stEnd.storeWidth? = some wEnd)
    (hdiE : stEnd.dstIdx? = some dstIdxEnd) (hdaE : stEnd.dstAddr? = some dstAddrEnd)
    (hdsE : stEnd.dstIdxSub1 = sub1End) (hopE : stEnd.op? = some opEnd)
    (hdstFit : (evalAddrSlotD wEnd dstAddrEnd hi0
        (memSub1 sub1End (getSlotD hi0 dstIdxEnd))).toUSize.toNat + wEnd.bytes ≤ mem0.size)
    (hsrcFit : ∀ src, opEnd = .memcpy src →
      (evalAddrSlotD wEnd src hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wEnd.bytes ≤ mem0.size) :
    ∀ (pc : USize), pc.toNat = fn.entry.toNat + cur →
      ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray), pcEnd.toNat = fn.entry.toNat + stopOff ∧
        ((pcEnd = pc ∧ hiEnd = hi ∧ memEnd = mem ∧ stEnd = st) ∨
          LocalSteps P pc hi mem pcEnd hiEnd memEnd) ∧
        MemSymInv ns sIdx hi0 mem0 hmem0 stEnd hiEnd memEnd := by
  induction fuel generalizing cur st hi mem with
  | zero => simp [evalMemBody] at heval
  | succ f ih =>
    intro pc hpcEq; unfold evalMemBody at heval; split at heval
    · rename_i hstop; simp only [Option.some.injEq] at heval; subst heval
      simp only [Bool.and_eq_true, beq_iff_eq] at hstop
      exact ⟨pc, hi, mem, by rw [hpcEq, hstop.2], Or.inl ⟨rfl, rfl, rfl, rfl⟩, hinv⟩
    split at heval; cases heval
    split at heval
    · cases heval
    · rename_i tgtPc hget; obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget
      split at heval; rotate_left; cases heval
      rename_i hj; simp only [Option.some.injEq] at heval; subst heval
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
      exact ⟨tgtPc.toUSize, hi, mem, by rw [UInt32.toNat_toUSize]; omega,
        Or.inr (.one hpcLt (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcodeAt rfl trivial
          rfl), hinv⟩
    · rename_i ins _ hget; obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget
      cases hst : stepMemSym sIdx st ins with
      | none => simp [hst] at heval
      | some st1 =>
        simp only [hst] at heval
        obtain ⟨hsz1, hsz2, _, _, hldNoSt, _, _, _⟩ :=
          stepMemSym_trace ⟨hinv.slotsSz, hinv.wrSz⟩ hst
        obtain ⟨_, _, _, _, heSt, heAll⟩ := evalMemBody_trace ⟨hsz1, hsz2⟩ heval
        obtain ⟨hi1, mem1, hstep1, hinv1⟩ := stepMemSym_exec hns hhi0 hmem0 hpcLt hcodeAt hinv hst
          (fun wL srcL hhl0 hhl1 hall1 => by
            obtain ⟨hsw1, hop1⟩ := heAll wL srcL hhl1 hall1 (hldNoSt hhl0 hhl1) hstoredE
            rw [hswE] at hsw1; rw [hopE] at hop1
            cases Option.some.inj hsw1; exact hsrcFit srcL (Option.some.inj hop1))
          (fun _ _ _ _ _ _ hst1T hsw1 hdi1 hda1 hds1 hop1 => by
            obtain ⟨_, hsw2, hdi2, hda2, hds2, hop2⟩ := heSt hst1T
            rw [hswE, hsw1] at hsw2; rw [hdiE, hdi1] at hdi2; rw [hdaE, hda1] at hda2
            rw [hdsE, hds1] at hds2; rw [hopE, hop1] at hop2
            cases Option.some.inj hsw2; cases Option.some.inj hdi2; cases Option.some.inj hda2
            cases hds2; exact hdstFit)
        have hlt1 : pc.toNat + 1 < P.code.size := by
          cases f with | zero => simp [evalMemBody] at heval | succ _ =>
          unfold evalMemBody at heval
          split at heval
          · rename_i h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1
            have := (hcode stopOff hstopLt).1; omega
          split at heval; cases heval
          cases hg : slice[cur + 1]? with
          | none => simp [hg] at heval
          | some _ =>
            have := (hcode (cur + 1)
              (Nat.lt_of_not_ge fun hge => by simp [Array.getElem?_eq_none hge] at hg)).1; omega
        obtain ⟨pcE, hiE, memE, hpcEEq, hsteps2, hinvE⟩ :=
          ih hinv1 heval (pc + 1) (by rw [pc_add1_toNat hwf hlt1, hpcEq]; omega)
        refine ⟨pcE, hiE, memE, hpcEEq, Or.inr ?_, hinvE⟩
        rcases hsteps2 with ⟨rfl, rfl, rfl, _⟩ | hloc2; · exact hstep1
        exact .trans hstep1 hloc2

/-! ## 2. Rotated-Latch `MemSymInv` Adapter -/
section HeaderLatch
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {ns : Nat} {hi mem : ByteArray} {pc : USize}
private theorem memSymInv_setSlot_unk {sIdx hCmp : Slot} {hi0 hi' mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {st st' : MemSymState}
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem) (hset : st.setSlot hCmp .unk = some st')
    (hhiSz : hi'.size = hi.size)
    (hag : ∀ s : Slot, s.toNat < ns → some hCmp ≠ some s → getSlotD hi' s = getSlotD hi s) :
    MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem := by
  obtain ⟨_, hs1, hs2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ :=
    setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset
  refine ⟨hs1, hs2, hhiSz.trans hinv.hiSz, hinv.memSz, fun hf u w src hg => ?_,
    fun s hs hunwr => ?_, fun s hs => ?_,
    ⟨fun hf => hinv.memInv.1 (hst.symm.trans hf),
      fun ht => by rw [hsw, hdi, hda, hds, hop]; exact hinv.memInv.2 (hst.symm.trans ht)⟩⟩
  · rw [hgS] at hg; split at hg
    · cases hg
    · exact hinv.noLd (hhl.symm.trans hf) u w src hg
  · rw [hgW] at hunwr; have hne : s ≠ hCmp := fun h => by subst h; simp at hunwr
    simp only [show s.toNat ≠ hCmp.toNat from fun h => hne (UInt16.toNat.inj h), ↓reduceIte]
      at hunwr
    rw [hag s hs (fun h => hne (Option.some.inj h).symm)]; exact hinv.unwr s hs hunwr
  · rw [hgS]; by_cases heq : s.toNat = hCmp.toNat
    · simp [heq, MemSymValSem]
    · simp only [heq, ↓reduceIte]
      rw [hag s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)]
      exact hinv.sem s hs
public theorem matchMemRotLatch?_exec {hdr latch : Nat} {linfo : MemRotLatchInfo}
    {hi0 mem0 : ByteArray} {stBody stEnd : MemSymState} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (hsym : stepMemRotLatchSym linfo stBody = some stEnd)
    (hinv : MemSymInv ns linfo.sIdx hi0 mem0 hmem0 stBody hi mem)
    (hsIdx : linfo.sIdx.toNat < ns) (hlimLt : ∀ sL, linfo.lim = .slot sL → sL.toNat < ns)
    (hcmpLt : ∀ hc, linfo.hCmp? = some hc → hc.toNat < ns)
    (hpc : pc.toNat = fn.entry.toNat + linfo.latchOff) :
    linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧ hdr ≤ linfo.latchOff ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive (getSlotD hi' linfo.sIdx) (evalLimSlotD linfo.lim hi')
         then hdr else linfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ MemSymInv ns linfo.sIdx hi0 mem0 hmem0 stEnd hi' mem
      := by
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  obtain ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, hhi'Sz, hinc, hnone, hcmp⟩ :=
    matchMemRotLatch?_exec_raw hwf hcode hnsHi hhi hmem hm hsIdx hlimLt hcmpLt hpc
  refine ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, ?_⟩
  cases hincF : linfo.isIncJlt
  · cases hhc : linfo.hCmp?
    · rw [hnone hincF hhc]
      unfold stepMemRotLatchSym at hsym
      simp only [hincF, hhc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsym
      exact hsym ▸ hinv
    · unfold stepMemRotLatchSym at hsym
      simp only [hincF, hhc, Bool.false_eq_true, ↓reduceIte] at hsym
      exact memSymInv_setSlot_unk hinv hsym hhi'Sz (hcmp hincF _ hhc)
  · obtain ⟨_, hhi'Eq⟩ := hinc hincF
    rw [hhi'Eq]
    unfold stepMemRotLatchSym at hsym; simp only [hincF, ↓reduceIte] at hsym
    split at hsym; rotate_left; cases hsym
    rename_i hinit
    have hinitEq : stBody.slots.getD linfo.sIdx.toNat .unk = .init linfo.sIdx := by
      cases hv : stBody.slots.getD linfo.sIdx.toNat .unk with
      | init _ => rw [hv] at hinit; exact congrArg MemSymVal.init (beq_iff_eq.mp hinit)
      | _ => rw [hv] at hinit; cases hinit
    have hA := hinv.sem linfo.sIdx hsIdx; rw [hinitEq] at hA
    exact memSymInv_setSlot hns hhi0 hinv hsym (fun _ _ _ h => by cases h)
      (v := getSlotD hi linfo.sIdx + 1) ⟨hsIdx, by unfold stepMemIdx; simp [hA.2]⟩

end HeaderLatch

public theorem withMemSlotHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {k : UInt64 → Frame.SlotOk hi s → KernelLinOut Unit}
    (h : withMemSlotHi hi hhi s (fun _ => KernelLinOut.fallback hi mem) k = .ok () hi' mem') :
    ∃ hs : Frame.SlotOk hi s, k (getSlotD hi s) hs = .ok () hi' mem' := by
  unfold withMemSlotHi at h; split at h; rotate_left; cases h
  rename_i hm; dsimp only at h
  have hs : Frame.SlotOk hi s := (memSlotByteOkU_iff hhi).mp hm
  refine ⟨hs, ?_⟩; rwa [getSlotD_eq hs hhi]
@[expose] public def evalOptSlotD (s? : Option Slot) (hi : ByteArray) : UInt64 :=
  match s? with | none => 0 | some s => getSlotD hi s
public theorem withMemOptSlotHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    {s? : Option Slot} {k : UInt64 → KernelLinOut Unit}
    (h : withMemOptSlotHi hi hhi s? (fun _ => KernelLinOut.fallback hi mem) k = .ok () hi' mem') :
    k (evalOptSlotD s? hi) = .ok () hi' mem' := by
  cases s? with
  | none => exact h
  | some s =>
    unfold withMemOptSlotHi at h; dsimp only at h
    obtain ⟨_, h'⟩ := withMemSlotHi_ok h; exact h'
public theorem withLimHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (lim : MemLim) (k : UInt64 → KernelLinOut Unit)
    (h : (match lim with
      | .imm v => k v
      | .slot sL => withMemSlotHi hi hhi sL (fun _ => KernelLinOut.fallback hi mem)
          fun v _ => k v) = .ok () hi' mem') :
    k (evalLimSlotD lim hi) = .ok () hi' mem' := by
  cases lim with
  | imm v => exact h
  | slot sL => obtain ⟨_, h'⟩ := withMemSlotHi_ok h; exact h'
@[expose] public def applyKernelSlots (desc : MemKernelDesc) (iEnd dstIdx0 nU64 : UInt64)
    (get : Slot → UInt64) (s : Slot) : UInt64 :=
  if s = desc.sIdx then iEnd
  else if desc.sDstIdx? = some s then dstIdx0 + nU64
  else match desc.constFixup? with
    | some (sC, cVal) => if s = sC then cVal else get s
    | none => get s
public theorem applyKernelSlots_eq {desc : MemKernelDesc} {iEnd dstIdx0 nU64 : UInt64}
    {g0 g1 g2 g3 : Slot → UInt64}
    (h1 : ∀ s, g1 s = if s = desc.sIdx then iEnd else g0 s)
    (h2 : ∀ s, g2 s = match desc.sDstIdx? with
      | none => g1 s | some sO => if s = sO then dstIdx0 + nU64 else g1 s)
    (h3 : ∀ s, g3 s = match desc.constFixup? with
      | none => g2 s | some (sC, cVal) => if s = sC then cVal else g2 s)
    (hno : ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx)
    (hcf : ∀ sC cVal, desc.constFixup? = some (sC, cVal) →
      sC ≠ desc.sIdx ∧ ∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)
    (s : Slot) : g3 s = applyKernelSlots desc iEnd dstIdx0 nU64 g0 s := by
  have h2' : g2 s = if s = desc.sIdx then iEnd
      else if desc.sDstIdx? = some s then dstIdx0 + nU64 else g0 s := by
    rw [h2]; cases hsd : desc.sDstIdx? with
    | none => rw [h1]; by_cases ha : s = desc.sIdx <;> simp [ha]
    | some sO =>
      rw [h1]; by_cases ha : s = desc.sIdx
      · subst ha; simp [Ne.symm (hno sO hsd)]
      · by_cases hb : s = sO
        · subst hb; simp [ha]
        · simp [ha, hb, Ne.symm hb]
  rw [h3]; unfold applyKernelSlots
  cases hfx : desc.constFixup? with
  | none => exact h2'
  | some p =>
    rcases p with ⟨sC, cVal⟩; obtain ⟨hneCI, hneCO⟩ := hcf sC cVal hfx; rw [h2']
    by_cases ha : s = desc.sIdx
    · subst ha; simp [Ne.symm hneCI]
    · by_cases hb : desc.sDstIdx? = some s
      · simp [ha, hb, show s ≠ sC from fun h => hneCO s hb h.symm]
      · simp only [ha, hb, ↓reduceIte]
public theorem memFinishHi_unpack {desc : MemKernelDesc} {hi mOut hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {dstIdx0 nU64 iEnd oEnd : UInt64} {hasDstUpd : Bool} {sO : Slot}
    (hsIdx : Frame.SlotOk hi desc.sIdx) (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
    (hdstNone : desc.sDstIdx? = none → hasDstUpd = false)
    (hdstSome : ∀ sO', desc.sDstIdx? = some sO' →
      hasDstUpd = true ∧ sO = sO' ∧ oEnd = dstIdx0 + nU64)
    (hm : memFinishHi desc hi mOut hhi hasDstUpd sO hsIdx hsO hfix iEnd oEnd = .ok () hi' mem') :
    mOut = mem' ∧ hi'.size = hi.size ∧
    ∀ s, (∀ sO', desc.sDstIdx? = some sO' → sO' ≠ desc.sIdx) →
      (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
        ∀ sO', desc.sDstIdx? = some sO' → sC ≠ sO') →
      getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s := by
  unfold memFinishHi at hm; dsimp only at hm
  let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
  have hhi1Sz : hi1.size = hi.size := Frame.set_size ..
  let hi2 := if hd : hasDstUpd = true then
    Frame.set hi1 sO oEnd (by unfold Frame.SlotOk; rw [hhi1Sz]; exact hsO hd)
      (by rw [hhi1Sz]; exact hhi)
    else hi1
  have hhi2P : hi2.size = hi.size ∧ ∀ s, getSlotD hi2 s = match desc.sDstIdx? with
      | none => getSlotD hi1 s
      | some sO' => if s = sO' then dstIdx0 + nU64 else getSlotD hi1 s := by
    cases hsd : desc.sDstIdx? with
    | none =>
      have hhd : hasDstUpd = false := hdstNone hsd
      have hhi2Eq : hi2 = hi1 := by dsimp only [hi2]; simp [hhd]
      rw [hhi2Eq]; exact ⟨hhi1Sz, fun _ => rfl⟩
    | some sO' =>
      obtain ⟨hhd, hsEq, hoEq⟩ := hdstSome sO' hsd
      have hhi2Eq : hi2 = Frame.set hi1 sO' (dstIdx0 + nU64)
          (by unfold Frame.SlotOk; rw [hhi1Sz]; exact hsEq ▸ hsO hhd)
          (by rw [hhi1Sz]; exact hhi) := by
        dsimp only [hi2]; subst hsEq; subst hoEq; simp [hhd]
      rw [hhi2Eq]
      exact ⟨(Frame.set_size ..).trans hhi1Sz,
        fun s => getSlotD_set _ (by rw [hhi1Sz]; exact hhi)⟩
  have hF : mOut = mem' ∧ hi'.size = hi.size ∧ ∀ s, getSlotD hi' s = match desc.constFixup? with
      | none => getSlotD hi2 s | some (sC, cVal) => if s = sC then cVal else getSlotD hi2 s := by
    split at hm
    · rename_i hcf; simp only [KernelLinOut.ok.injEq, true_and] at hm
      exact ⟨hm.2, hm.1 ▸ hhi2P.1, fun _ => by simp only [hcf]; exact hm.1 ▸ rfl⟩
    · rename_i sC cVal hcf; simp only [KernelLinOut.ok.injEq, true_and] at hm
      have hhi2 : hi2.size < USize.size := by rw [hhi2P.1]; exact hhi
      have hsC0 : sC.toNat * 8 + 7 < hi.size :=
        (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
      have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hhi2P.1]; exact hsC0
      exact ⟨hm.2, hm.1 ▸ (Frame.set_size ..).trans hhi2P.1,
        fun s => by simp only [hcf]; exact hm.1 ▸ getSlotD_set hsC hhi2⟩
  exact ⟨hF.1, hF.2.1, fun s hno hcf =>
    applyKernelSlots_eq (fun _ => getSlotD_set hsIdx hhi) hhi2P.2 hF.2.2 hno hcf s⟩

end LeanQbe.T.FastInterp
