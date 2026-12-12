/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CallBankLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas

/-!
# Liveness-Gated Dirty-Frame Soundness Lemmas (`LeanQbe.T.FastInterp.CallBankLiveLemmas`)

Proves soundness of unzeroed recycled `CallBank` frames gated unconditionally by
`Fuse.checkProgLiveEntry`:
* `ProgLiveGate P` (`P.wf = true ∧ P.closed = true ∧ checkProgLiveEntry P = true`) and
  extraction lemmas (`fn_wf`, `fn_closed`, `code_get`, `row_sz`, `live_use`, `live_succ`,
  `entry_uninit`).
* `LiveStackRel P expectedRetCount stkA stkB` and `LiveStateRel P s c` using `FrameLiveAgree`.
* `stepBank_preserves_live`, `bankHaltsIn_of_safeHaltsIn_live`, `LiveStateRel.of_init_empty`,
  and `BankHalts.of_safeHalts_live`.
* Unified `PackStateRel P s c` and `stepBank_preserves_packStateRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

public theorem FrameLiveAgree.hiA_lt {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB) :
    hiA.size < USize.size := hag.2.2.1

public theorem FrameLiveAgree.hiB_lt {numSlots : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB) :
    hiB.size < USize.size := hag.2.2.2.2.1

public theorem FrameLiveAgree.congr_right {numSlots : UInt16} {row : Array Bool}
    {hiA hiB hiB' : ByteArray} (hag : FrameLiveAgree numSlots row hiA hiB)
    (hsz : hiB'.size = hiB.size)
    (hget : ∀ (s : Slot), s.toNat < numSlots.toNat → row.getD s.toNat false = true →
      ∀ (h1 : Frame.SlotOk hiB s) (h2 : Frame.SlotOk hiB' s),
        Frame.get hiB' s h2 (hsz ▸ hag.hiB_lt) = Frame.get hiB s h1 hag.hiB_lt) :
    FrameLiveAgree numSlots row hiA hiB' := by
  refine ⟨hag.1, hag.2.1, hag.2.2.1, hsz ▸ hag.2.2.2.1, hsz ▸ hag.2.2.2.2.1,
    fun s hs hlv ha hb' hza hzb' => ?_⟩
  have hb : Frame.SlotOk hiB s := by unfold Frame.SlotOk at hb' ⊢; omega
  exact (hget s hs hlv hb hb').trans (hag.2.2.2.2.2 s hs hlv ha hb hza hag.hiB_lt)

/-! ## 1. `ProgLiveGate` & Per-PC Liveness Extraction -/

/-- Program-level soundness gate enabling unzeroed dirty recycled frames in `CallBank`. -/
@[expose] public def ProgLiveGate (P : Prog) : Prop :=
  P.wf = true ∧ P.closed = true ∧ checkProgLiveEntry P = true

/-- Per-function boolean liveness table projected from packed `UInt64` bitsets
(specification-only; never evaluated in the VM loop). -/
@[expose] public def fnLiveTable (P : Prog) (idx : Nat) : Array (Array Bool) :=
  match P.fns[idx]? with
  | none => #[]
  | some fn =>
    (computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map (bitsToRow fn.numSlots.toNat)

/-- Liveness row at function `idx`, local offset `off` from `fnLiveTable P idx`
(specification-only; never evaluated in the VM loop). -/
@[expose] public def fnLiveRow (P : Prog) (idx off : Nat) : Array Bool :=
  (fnLiveTable P idx).getD off #[]

private theorem u64_one_shl_getElem {r i : Nat} (hr : r < 64) (hi : i < 64) :
    (((1 : UInt64) <<< UInt64.ofNat r).toBitVec[i]'hi) = decide (i = r) := by
  rw [UInt64.toBitVec_shiftLeft]
  have hof : (UInt64.ofNat r).toBitVec = BitVec.ofNat 64 r := rfl
  rw [hof]
  change (BitVec.ofNat 64 1 <<< (BitVec.ofNat 64 r % 64))[i] = decide (i = r)
  have hr64 : (BitVec.ofNat 64 r % 64).toNat = r := by
    simp [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
      Nat.mod_eq_of_lt hr]
  rw [BitVec.shiftLeft_eq', hr64, BitVec.getElem_shiftLeft]
  by_cases hlt : i < r
  · simp [hlt, show i ≠ r by omega]
  · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
    change (1#64)[i - r] = decide (i = r)
    rw [BitVec.getElem_one]
    simp [show i - r = 0 ↔ i = r by omega]

private theorem u64_bit_ne_zero_iff (x : UInt64) {r : Nat} (hr : r < 64) :
    ((x &&& ((1 : UInt64) <<< UInt64.ofNat r)) != 0) = true ↔ x.toBitVec[r]'hr = true := by
  rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    cases hb : x.toBitVec[r]'hr
    · exfalso; apply hne
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro i hi
      rw [UInt64.toBitVec_and, BitVec.getElem_and, u64_one_shl_getElem hr hi]
      change _ = (0#64)[i]
      rw [BitVec.getElem_zero]
      by_cases heq : i = r
      · subst heq; simp [hb]
      · simp [heq]
    · rfl
  · intro ht hzero
    have h := congrArg (fun u : UInt64 => u.toBitVec[r]'hr) hzero
    rw [UInt64.toBitVec_and, BitVec.getElem_and, u64_one_shl_getElem hr hr, ht] at h
    change (true && decide (r = r)) = (0#64)[r] at h
    simp [BitVec.getElem_zero] at h

private theorem liveBitGet_iff (row : Array UInt64) (v : Nat) :
    liveBitGet row v = true ↔
      (row.getD (v / 64) 0).toBitVec[v % 64]'(Nat.mod_lt v (by decide)) = true :=
  u64_bit_ne_zero_iff (row.getD (v / 64) 0) (Nat.mod_lt v (by decide))

private theorem liveBitGet_clear_ne (row : Array UInt64) {u v : Nat} (hne : v ≠ u) :
    liveBitGet (liveBitClear row u) v = liveBitGet row v := by
  unfold liveBitClear
  by_cases hu : u / 64 < row.size
  · have hset : row.setIfInBounds (u / 64)
        (row.getD (u / 64) 0 &&& ~~~((1 : UInt64) <<< UInt64.ofNat (u % 64))) =
        row.set (u / 64)
          (row.getD (u / 64) 0 &&& ~~~((1 : UInt64) <<< UInt64.ofNat (u % 64))) hu := by
      simp [Array.setIfInBounds, hu]
    rw [hset]
    by_cases hw : v / 64 = u / 64
    · have hmod : v % 64 ≠ u % 64 := by omega
      have hget : (row.set (u / 64)
          (row.getD (u / 64) 0 &&& ~~~((1 : UInt64) <<< UInt64.ofNat (u % 64))) hu).getD
            (v / 64) 0 =
          row.getD (v / 64) 0 &&& ~~~((1 : UInt64) <<< UInt64.ofNat (u % 64)) := by
        rw [hw]; simp [Array.getD, hu]
      apply Bool.eq_iff_iff.mpr
      rw [liveBitGet_iff, liveBitGet_iff, hget]
      have hrv : v % 64 < 64 := Nat.mod_lt v (by decide)
      have hru : u % 64 < 64 := Nat.mod_lt u (by decide)
      have hnot_bv : (~~~((1 : UInt64) <<< UInt64.ofNat (u % 64))).toBitVec =
          ~~~(((1 : UInt64) <<< UInt64.ofNat (u % 64)).toBitVec) := rfl
      rw [UInt64.toBitVec_and, hnot_bv, BitVec.getElem_and,
        BitVec.getElem_not, u64_one_shl_getElem hru hrv]
      simp [hmod]
    · have hget : (row.set (u / 64)
          (row.getD (u / 64) 0 &&& ~~~((1 : UInt64) <<< UInt64.ofNat (u % 64))) hu).getD
            (v / 64) 0 = row.getD (v / 64) 0 := by
        by_cases hv : v / 64 < row.size
        · rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hv),
            Array.getElem_set_ne (h := Ne.symm hw),
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hv]
        · simp [Array.getD, hv]
      unfold liveBitGet; rw [hget]
  · simp [Array.setIfInBounds, hu]

private theorem liveBitGet_clearRange_ne (row : Array UInt64) (base cnt : Nat) {v : Nat}
    (hnot : inRange base cnt v = false) :
    liveBitGet (liveBitClearRange row base cnt) v = liveBitGet row v := by
  induction cnt generalizing row base with
  | zero => rfl
  | succ k ih =>
    simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
    have hne : v ≠ base := by omega
    have hnot' : inRange (base + 1) k v = false := by
      simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [liveBitClearRange, ih (liveBitClear row base) (base + 1) hnot',
      liveBitGet_clear_ne row hne]

private theorem liveBitGet_clearDef_ne (fns : Array FnInfo) (ins : Instr) (row : Array UInt64)
    {v : Nat} (hnd : isDefSlot fns ins v = false) :
    liveBitGet (clearDefWordBits fns ins row) v = liveBitGet row v := by
  cases ins with
  | call fnIdx _ retBase =>
    dsimp only [isDefSlot, clearDefWordBits] at hnd ⊢
    cases hf : fns[fnIdx.toNat]? with
    | none => rfl
    | some callee =>
      rw [hf] at hnd
      exact liveBitGet_clearRange_ne row retBase.toNat callee.retCount.toNat hnd
  | callTable _ _ _ retBase _ retCount =>
    dsimp only [isDefSlot, clearDefWordBits] at hnd ⊢
    exact liveBitGet_clearRange_ne row retBase.toNat retCount.toNat hnd
  | callInd _ _ retBase _ retCount =>
    dsimp only [isDefSlot, clearDefWordBits] at hnd ⊢
    exact liveBitGet_clearRange_ne row retBase.toNat retCount.toNat hnd
  | _ =>
    dsimp only [isDefSlot, clearDefWordBits] at hnd ⊢
    try rfl
    try (simp only [beq_eq_false_iff_ne] at hnd; exact liveBitGet_clear_ne row hnd)
    try (simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnd
         rw [liveBitGet_clear_ne _ hnd.2, liveBitGet_clear_ne _ hnd.1])

private theorem subsetWords_bitGet {nw : Nat} {req row : Array UInt64}
    (hsub : subsetWords nw req row = true) {v : Nat} (hw : v / 64 < nw)
    (hreq : liveBitGet req v = true) :
    liveBitGet row v = true := by
  have hall := (allBelow_iff nw _).mp hsub (v / 64) hw
  simp only [beq_iff_eq] at hall
  have hrv : v % 64 < 64 := Nat.mod_lt v (by decide)
  have ha := (liveBitGet_iff req v).mp hreq
  apply (liveBitGet_iff row v).mpr
  have hbit := congrArg (fun u : UInt64 => u.toBitVec[v % 64]'hrv) hall
  have hnot_bv : (~~~row.getD (v / 64) 0).toBitVec = ~~~(row.getD (v / 64) 0).toBitVec := rfl
  rw [UInt64.toBitVec_and, hnot_bv, BitVec.getElem_and, BitVec.getElem_not, ha] at hbit
  change (true && !(row.getD (v / 64) 0).toBitVec[v % 64]) = (0#64)[v % 64] at hbit
  rw [BitVec.getElem_zero] at hbit
  simpa using hbit

private theorem rangeAll_mono (base cnt : Nat) (p q : Nat → Bool)
    (h : ∀ u, p u = true → q u = true) (hp : rangeAll base cnt p = true) :
    rangeAll base cnt q = true := by
  induction cnt generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [rangeAll, Bool.and_eq_true] at hp ⊢
    exact ⟨h base hp.1, ih (base + 1) hp.2⟩

private theorem forEachUse_mono (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (p q : Nat → Bool) (h : ∀ u, p u = true → q u = true)
    (hp : forEachUse fns caller ins p = true) :
    forEachUse fns caller ins q = true := by
  cases ins with
  | call fnIdx argBase _ =>
    dsimp only [forEachUse] at hp ⊢
    cases hf : fns[fnIdx.toNat]? with
    | none => rw [hf] at hp; exact hp
    | some callee => rw [hf] at hp; exact rangeAll_mono _ _ p q h hp
  | callTable _ idxSlot argBase _ arity _ =>
    dsimp only [forEachUse] at hp ⊢
    simp only [Bool.and_eq_true] at hp ⊢
    exact ⟨h _ hp.1, rangeAll_mono _ _ p q h hp.2⟩
  | callInd ptrSlot argBase _ arity _ =>
    dsimp only [forEachUse] at hp ⊢
    simp only [Bool.and_eq_true] at hp ⊢
    exact ⟨h _ hp.1, rangeAll_mono _ _ p q h hp.2⟩
  | ret resBase =>
    exact rangeAll_mono _ _ p q h hp
  | _ =>
    dsimp only [forEachUse] at hp ⊢
    try exact hp
    try exact h _ hp
    try (simp only [Bool.and_eq_true] at hp ⊢; exact ⟨h _ hp.1, h _ hp.2⟩)
    try (simp only [Bool.and_eq_true] at hp ⊢; exact ⟨⟨h _ hp.1.1, h _ hp.1.2⟩, h _ hp.2⟩)

private theorem bitsToRow_size (ns : Nat) (row : Array UInt64) :
    (bitsToRow ns row).size = ns := by
  simp [bitsToRow]

private theorem bitsToRow_getD {ns : Nat} (row : Array UInt64) {v : Nat} (hv : v < ns) :
    (bitsToRow ns row).getD v false = liveBitGet row v := by
  simp [bitsToRow, Array.getD, hv]

private theorem map_bitsToRow_getD (ns : Nat) (liveBits : Array (Array UInt64)) {k : Nat}
    (hk : k < liveBits.size) :
    (liveBits.map (bitsToRow ns)).getD k #[] = bitsToRow ns (liveBits.getD k #[]) := by
  simp [Array.getD, hk]

private theorem checkFnLiveEntryBits_sound {fns : Array FnInfo} {fn : FnInfo}
    {slice : Array Instr} {liveBits : Array (Array UInt64)}
    (h : checkFnLiveEntryBits fns fn slice liveBits = true) :
    checkFnLive fns fn slice (liveBits.map (bitsToRow fn.numSlots.toNat)) = true ∧
    checkEntryUninit fn (liveBits.map (bitsToRow fn.numSlots.toNat)) = true := by
  simp only [checkFnLiveEntryBits, checkFnLiveBits, checkEntryUninitBits,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hpos, hsz, hall⟩, hrow0_sz, huninit⟩ := h
  let ns := fn.numSlots.toNat
  let nw := liveWords ns
  constructor
  · simp only [checkFnLive, Bool.and_eq_true, beq_iff_eq, Array.size_map]
    refine ⟨hsz, (allBelow_iff slice.size _).mpr fun k hk => ?_⟩
    have hc := (allBelow_iff slice.size _).mp hall k hk
    simp only [checkInstLiveBits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    have hkl : k < liveBits.size := hsz.symm ▸ hk
    simp only [checkInstLive, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    rw [map_bitsToRow_getD fn.numSlots.toNat liveBits hkl]
    refine ⟨⟨bitsToRow_size _ _, forEachUse_mono fns fn _ _ _ (fun u hu => ?_) hc.1.2⟩,
      fun s hs => ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      rw [bitsToRow_getD _ hu.1]; exact hu.2
    · have hs_ok := hc.2 s hs
      simp only [decide_eq_true_eq] at hs_ok
      have hsl : s < liveBits.size := hsz.symm ▸ hs_ok.1
      refine ⟨by simpa using hs_ok.1, (allBelow_iff ns _).mpr fun v hv => ?_⟩
      rw [map_bitsToRow_getD fn.numSlots.toNat liveBits hsl, bitsToRow_getD _ hv,
        bitsToRow_getD _ hv]
      by_cases hcond : liveBitGet (liveBits.getD s #[]) v = true ∧
          isDefSlot fns (slice.getD k .trap) v = false
      · have hclr : liveBitGet (clearDefWordBits fns (slice.getD k .trap)
            (liveBits.getD s #[])) v = true := by
          rw [liveBitGet_clearDef_ne fns _ _ hcond.2]; exact hcond.1
        have hw : v / 64 < nw := by dsimp only [nw, liveWords]; omega
        have hlv := subsetWords_bitGet hs_ok.2 hw hclr
        simp only [hcond.1, hcond.2, Bool.not_false]
        exact hlv
      · cases h1 : liveBitGet (liveBits.getD s #[]) v <;>
          cases h2 : isDefSlot fns (slice.getD k .trap) v <;> simp_all
  · have h0l : 0 < liveBits.size := hsz.symm ▸ hpos
    simp only [checkEntryUninit, Bool.and_eq_true, beq_iff_eq]
    rw [map_bitsToRow_getD fn.numSlots.toNat liveBits h0l]
    refine ⟨bitsToRow_size _ _, (allBelow_iff ns _).mpr fun v hv => ?_⟩
    have hu := (allBelow_iff ns _).mp huninit v hv
    rw [bitsToRow_getD _ hv]; exact hu

public theorem ProgLiveGate.code_lt {P : Prog} (hg : ProgLiveGate P) :
    P.code.size < 2 ^ 32 := by
  have hwf := hg.1
  simp only [Prog.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1.1.1.2

public theorem ProgLiveGate.fn_wf {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) :
    0 < P.fns[idx].codeLen.toNat ∧
    P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
    P.fns[idx].arity.toNat ≤ P.fns[idx].numSlots.toNat ∧
    wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true := by
  have hwf := hg.1
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true'] at hwf
  have hf := hwf.2 P.fns[idx] (Array.getElem_mem hidx)
  simp only [decide_eq_true_eq] at hf
  exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2, hf.2⟩

public theorem ProgLiveGate.fn_closed {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) :
    FnInfo.closed P.code P.fns[idx] = true := by
  have hc := hg.2.1
  simp only [Prog.closed, Array.all_eq_true'] at hc
  exact hc P.fns[idx] (Array.getElem_mem hidx)

public theorem ProgLiveGate.code_get {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat) :
    let slice := extractSlice P.code P.fns[idx]
    let ins := slice[k]'(by rw [extractSlice_size]; exact hk)
    P.code[P.fns[idx].entry.toNat + k]? = some ins ∧ ins.wf P.fns P.fns[idx] = true := by
  obtain ⟨_, hle, _, hwf_r⟩ := hg.fn_wf hidx
  obtain ⟨ins, hget, hwf_ins⟩ := wfRange_get P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k
    hwf_r hk
  have hslice_eq :
      (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk) = ins := by
    rw [extractSlice_get hk]
    have hlt_c : P.fns[idx].entry.toNat + k < P.code.size := by omega
    simp only [Array.getD, hlt_c, ↓reduceDIte]
    have hge := Array.getElem?_eq_getElem hlt_c
    rw [hge] at hget; exact Option.some.inj hget
  dsimp only
  rw [hslice_eq]
  exact ⟨hget, hwf_ins⟩

public theorem ProgLiveGate.fn_live_entry {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) :
    checkFnLive P.fns P.fns[idx] (extractSlice P.code P.fns[idx])
      (fnLiveTable P idx) = true ∧
    checkEntryUninit P.fns[idx] (fnLiveTable P idx) = true := by
  have hle := hg.2.2
  have hall := (allBelow_iff P.fns.size _).mp hle idx hidx
  rw [Array.getElem?_eq_getElem hidx] at hall
  have htab : fnLiveTable P idx =
      (computeLiveHintsBits P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).map
        (bitsToRow P.fns[idx].numSlots.toNat) := by
    dsimp only [fnLiveTable]; rw [Array.getElem?_eq_getElem hidx]
  rw [htab]
  exact checkFnLiveEntryBits_sound hall

public theorem ProgLiveGate.checkInst_at {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat) :
    checkInstLive P.fns P.fns[idx] (extractSlice P.code P.fns[idx])
      (fnLiveTable P idx) k = true := by
  have hl := (hg.fn_live_entry hidx).1
  simp only [checkFnLive, Bool.and_eq_true] at hl
  exact (allBelow_iff _ _).mp hl.2 k (by rw [extractSlice_size]; exact hk)

public theorem ProgLiveGate.row_sz {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat) :
    (fnLiveRow P idx k).size = P.fns[idx].numSlots.toNat := by
  have hc := hg.checkInst_at hidx hk
  simp only [checkInstLive, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.1

public theorem ProgLiveGate.fnLiveRow_getD_eq_liveBitGet {P : Prog} (hg : ProgLiveGate P)
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    {u : Nat} (hu : u < P.fns[idx].numSlots.toNat) :
    (fnLiveRow P idx k).getD u false =
      liveBitGet
        ((computeLiveHintsBits P.fns P.fns[idx]
          (extractSlice P.code P.fns[idx])).getD k #[]) u := by
  have hl := (hg.fn_live_entry hidx).1
  simp only [checkFnLive, Bool.and_eq_true, beq_iff_eq] at hl
  have htab : fnLiveTable P idx =
      (computeLiveHintsBits P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).map
        (bitsToRow P.fns[idx].numSlots.toNat) := by
    dsimp only [fnLiveTable]; rw [Array.getElem?_eq_getElem hidx]
  have hsz : (computeLiveHintsBits P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).size =
      P.fns[idx].codeLen.toNat := by
    have h1 := hl.1
    rw [htab, Array.size_map, extractSlice_size] at h1
    exact h1
  unfold fnLiveRow
  rw [htab, map_bitsToRow_getD _ _ (by omega), bitsToRow_getD _ hu]

public theorem ProgLiveGate.live_use {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat) :
    forEachUse P.fns P.fns[idx]
      ((extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk))
      (fun u => (fnLiveRow P idx k).getD u false) = true := by
  have hc := hg.checkInst_at hidx hk
  simp only [checkInstLive, Bool.and_eq_true] at hc
  have hgd : (extractSlice P.code P.fns[idx]).getD k .trap =
      (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk) := by
    simp [Array.getD, extractSlice_size, hk]
  simpa [fnLiveRow, hgd] using hc.1.2

public theorem ProgLiveGate.live_succ {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) {k s : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    (hs : s ∈ instrSuccs P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k
      ((extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk))) :
    s < P.fns[idx].codeLen.toNat ∧
    (fnLiveRow P idx s).size = P.fns[idx].numSlots.toNat ∧
    (∀ v, v < P.fns[idx].numSlots.toNat →
      (fnLiveRow P idx s).getD v false = true →
      isDefSlot P.fns
        ((extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk)) v = false →
      (fnLiveRow P idx k).getD v false = true) := by
  have hc := hg.checkInst_at hidx hk
  simp only [checkInstLive, Bool.and_eq_true, List.all_eq_true] at hc
  have hgd : (extractSlice P.code P.fns[idx]).getD k .trap =
      (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk) := by
    simp [Array.getD, extractSlice_size, hk]
  have hs' : s ∈ instrSuccs P.fns[idx].entry.toNat (extractSlice P.code P.fns[idx]).size k
      ((extractSlice P.code P.fns[idx]).getD k .trap) := by
    rw [extractSlice_size, hgd]; exact hs
  have hall := hc.2 s hs'
  simp only [decide_eq_true_eq, extractSlice_size] at hall
  refine ⟨hall.1, hg.row_sz hidx hall.1, fun v hv hls hnd => ?_⟩
  have hv_ok := (allBelow_iff P.fns[idx].numSlots.toNat _).mp hall.2 v hv
  simp only [fnLiveRow] at hls ⊢
  rw [hgd, hls, hnd] at hv_ok
  simpa using hv_ok

public theorem ProgLiveGate.entry_uninit {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) :
    (fnLiveRow P idx 0).size = P.fns[idx].numSlots.toNat ∧
    ∀ v, v < P.fns[idx].numSlots.toNat →
      (fnLiveRow P idx 0).getD v false = true → v < P.fns[idx].arity.toNat := by
  have he := (hg.fn_live_entry hidx).2
  simp only [checkEntryUninit, Bool.and_eq_true, beq_iff_eq] at he
  refine ⟨he.1, fun v hv hlive => ?_⟩
  have h1 := (allBelow_iff _ _).mp he.2 v hv
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  rcases h1 with hlt | hfl
  · exact hlt
  · unfold fnLiveRow at hlive; rw [hlive] at hfl; cases hfl

public theorem ProgLiveGate.nonTerm_next_lt {P : Prog} (hg : ProgLiveGate P) {idx : Nat}
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    (hnt : isTerm
      ((extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk)) = false) :
    k + 1 < P.fns[idx].codeLen.toNat := by
  rcases Nat.lt_or_ge (k + 1) P.fns[idx].codeLen.toNat with hlt | hge
  · exact hlt
  · exfalso
    have hlast : k = P.fns[idx].codeLen.toNat - 1 := by omega
    have hcl := hg.fn_closed hidx
    unfold FnInfo.closed at hcl
    have hget := (hg.code_get hidx hk).1
    have hidx_eq : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat - 1 =
        P.fns[idx].entry.toNat + k := by omega
    rw [hidx_eq, hget] at hcl
    dsimp only at hcl
    rw [← isTerm_eq_isTerminator, hnt] at hcl
    cases hcl

public theorem ProgLiveGate.pc_add1_toNat {P : Prog} (hg : ProgLiveGate P)
    {pc : USize} (hlt : pc.toNat + 1 < P.code.size) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have hcl := hg.code_lt
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. `LiveStackRel` & `LiveStateRel` -/

/-- Liveness-indexed saved call stack relation for dirty-frame simulation, parameterized by the
active callee's expected return count `calleeRC`. -/
public inductive LiveStackRel (P : Prog) :
    UInt16 → List VM.SavedFrame → List VM.SavedFrame → Prop where
  | nil (rc : UInt16) : LiveStackRel P rc [] []
  | cons {calleeRC : UInt16} {sa sb : VM.SavedFrame} {ra rb : List VM.SavedFrame}
      (idx : Nat) (hidx : idx < P.fns.size) (k : Nat)
      (hk1 : k + 1 < P.fns[idx].codeLen.toNat)
      (hpc : sa.pc = sb.pc)
      (hpc_eq : sa.pc.toNat = P.fns[idx].entry.toNat + (k + 1))
      (hrb : sa.retBase = sb.retBase)
      (hrc : sa.retCount = sb.retCount)
      (hfn_rc : sa.retCount = P.fns[idx].retCount)
      (hrb_le : sa.retBase.toNat + calleeRC.toNat ≤ P.fns[idx].numSlots.toNat)
      (hagree : FrameLiveAgree P.fns[idx].numSlots (fnLiveRow P idx k) sa.hi sb.hi)
      (hpost : ∀ v, v < P.fns[idx].numSlots.toNat →
        (fnLiveRow P idx (k + 1)).getD v false = true →
        ¬(sa.retBase.toNat ≤ v ∧ v < sa.retBase.toNat + calleeRC.toNat) →
        (fnLiveRow P idx k).getD v false = true) :
      LiveStackRel P P.fns[idx].retCount ra rb →
      LiveStackRel P calleeRC (sa :: ra) (sb :: rb)

public theorem LiveStackRel.map_pc {P : Prog} {rc : UInt16} {stkA stkB : List VM.SavedFrame}
    (h : LiveStackRel P rc stkA stkB) :
    stkA.map (·.pc.toNat) = stkB.map (·.pc.toNat) := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ hpc _ _ _ _ _ _ _ _ ih =>
    simp only [List.map_cons, hpc, ih]

/-- Liveness-gated simulation relation between `VM.State` (`runSafeSlow`, zero-filled frames) and
`BankCfg` (`CallBank`, dirty recycled frames permitted). -/
@[expose] public def LiveStateRel (P : Prog) (s : VM.State) (c : BankCfg) : Prop :=
  c.pc = s.pc ∧
  c.mem = s.mem ∧
  c.bank.retCount = s.retCount ∧
  CallBankOk c.bank ∧
  LiveStackRel P s.retCount s.stk c.bank.toStack ∧
  ∃ (idx : Nat) (hidx : idx < P.fns.size),
    P.fns[idx].entry.toNat ≤ s.pc.toNat ∧
    s.pc.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
    s.retCount = P.fns[idx].retCount ∧
    FrameLiveAgree P.fns[idx].numSlots
      (fnLiveRow P idx (s.pc.toNat - P.fns[idx].entry.toNat)) s.hi c.hi

/-! ## 3. Instruction Safety & Split Single-Step Live Simulation Helpers -/

private theorem instrSafe_of_live {P : Prog} {s : VM.State} {c : BankCfg}
    {idx : Nat} (hidx : idx < P.fns.size)
    (hpc_eq : c.pc = s.pc) (hmem_eq : c.mem = s.mem) (hrc_eq : c.bank.retCount = s.retCount)
    (hfn_rc : s.retCount = P.fns[idx].retCount)
    (hstk : LiveStackRel P s.retCount s.stk c.bank.toStack)
    {row : Array Bool} (hag : FrameLiveAgree P.fns[idx].numSlots row s.hi c.hi)
    (ins : Instr) (hwf : ins.wf P.fns P.fns[idx] = true)
    (huse : forEachUse P.fns P.fns[idx] ins (fun u => row.getD u false) = true)
    (hins : VM.InstrSafe P s ins) :
    VM.InstrSafe P c.toState ins := by
  rcases s with ⟨pcA, hiA, memA, stkA, rcA⟩
  rcases c with ⟨pcB, hiB, memB, bankB⟩
  dsimp only [BankCfg.toState] at *
  subst pcB; subst memB
  have hhiA := hag.hiA_lt
  have hhiB := hag.hiB_lt
  have hslot : ∀ sl : Slot, sl.toNat < P.fns[idx].numSlots.toNat → Frame.SlotOk hiB sl :=
    fun sl hsl => hag.slotOk_right hsl
  have hg : ∀ sl : Slot, sl.toNat < P.fns[idx].numSlots.toNat → row.getD sl.toNat false = true →
      (ha : Frame.SlotOk hiA sl) → (hb : Frame.SlotOk hiB sl) →
      Frame.get hiB sl hb hhiB = Frame.get hiA sl ha hhiA :=
    fun sl hsl hlv ha hb => hag.get_eq hsl hlv ha hb hhiA hhiB
  cases ins <;> dsimp only [VM.InstrSafe, Instr.wf, forEachUse] at hwf huse hins ⊢
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
  case movI | stackAddr | roAddr => exact hslot _ hwf
  case jnz | jeqI | jneI | jtst | jntst | jsgt8 | jslt8 => exact hslot _ hwf.1
  case negM | notM | addI | subI | mulI | andI | orI | xorI
     | mov | zext | trunc | popcnt =>
    exact ⟨hslot _ hwf.1, hslot _ hwf.2⟩
  case shlI | lshrI | ashrI | sext | clz | ctz | bswap
     | jeq | jne | jult | juge | incjlt =>
    exact ⟨hslot _ hwf.1.1, hslot _ hwf.1.2⟩
  case rotlI | rotrI | cmpI =>
    exact ⟨hslot _ hwf.1.1.1, hslot _ hwf.1.1.2⟩
  case addM | subM | mulM | and | or | xor | udiv0 =>
    exact ⟨hslot _ hwf.1.1, hslot _ hwf.1.2, hslot _ hwf.2⟩
  case shlM | lshr | ashr | rotl | rotr | sdiv0 =>
    exact ⟨hslot _ hwf.1.1.1, hslot _ hwf.1.1.2, hslot _ hwf.1.2⟩
  case cmp =>
    exact ⟨hslot _ hwf.1.1.1.1, hslot _ hwf.1.1.1.2, hslot _ hwf.1.1.2⟩
  case select =>
    exact ⟨hslot _ hwf.1.1.1, hslot _ hwf.1.1.2, hslot _ hwf.1.2, hslot _ hwf.2⟩
  case addc =>
    exact ⟨hslot _ hwf.1.1.1.1.1, hslot _ hwf.1.1.1.1.2, hslot _ hwf.1.1.1.2,
      hslot _ hwf.1.1.2, hslot _ hwf.1.2⟩
  case subb =>
    exact ⟨hslot _ hwf.1.1.1.1, hslot _ hwf.1.1.1.2, hslot _ hwf.1.1.2,
      hslot _ hwf.1.2, hslot _ hwf.2⟩
  case umulw =>
    exact ⟨hslot _ hwf.1.1.1.1, hslot _ hwf.1.1.1.2, hslot _ hwf.1.1.2, hslot _ hwf.1.2⟩
  case smulw =>
    exact ⟨hslot _ hwf.1.1.1.1.1, hslot _ hwf.1.1.1.1.2, hslot _ hwf.1.1.1.2, hslot _ hwf.1.1.2⟩
  case udiv | urem =>
    refine ⟨hslot _ hwf.1.1, hslot _ hwf.1.2, hslot _ hwf.2, fun _ hb => ?_⟩
    rw [hg _ hwf.2 huse.2 hins.2.2.1 hb]; exact hins.2.2.2 hhiA hins.2.2.1
  case sdiv | srem =>
    refine ⟨hslot _ hwf.1.1.1, hslot _ hwf.1.1.2, hslot _ hwf.1.2, fun _ ha hb => ?_⟩
    rw [hg _ hwf.1.1.2 huse.1 hins.2.1 ha, hg _ hwf.1.2 huse.2 hins.2.2.1 hb]
    exact hins.2.2.2 hhiA hins.2.1 hins.2.2.1
  case ld1 | ld2 | ld4 | ld8 | ldBool | ld8d | ld4d | ld1d =>
    refine ⟨hslot _ hwf.1, hslot _ hwf.2, fun _ ha => ?_⟩
    rw [hg _ hwf.2 huse hins.2.1 ha]; exact hins.2.2 hhiA hins.2.1
  case st1 | st2 | st4 | st8 | st8d | st4d | st1d =>
    refine ⟨hslot _ hwf.1, hslot _ hwf.2, fun _ ha => ?_⟩
    rw [hg _ hwf.2 huse.2 hins.2.1 ha]; exact hins.2.2 hhiA hins.2.1
  case ld4x | ld1x | ld8x =>
    refine ⟨hslot _ hwf.1.1, hslot _ hwf.1.2, hslot _ hwf.2, fun _ hb hi => ?_⟩
    rw [hg _ hwf.1.2 huse.1 hins.2.1 hb, hg _ hwf.2 huse.2 hins.2.2.1 hi]
    exact hins.2.2.2 hhiA hins.2.1 hins.2.2.1
  case st4x | st1x | st8x =>
    refine ⟨hslot _ hwf.1.1, hslot _ hwf.1.2, hslot _ hwf.2, fun _ hb hi => ?_⟩
    rw [hg _ hwf.1.2 huse.1.2 hins.2.1 hb, hg _ hwf.2 huse.2 hins.2.2.1 hi]
    exact hins.2.2.2 hhiA hins.2.1 hins.2.2.1
  case jvgt | jvge =>
    refine ⟨hslot _ hwf.1.1, hslot _ hwf.1.2, fun _ hb hi => ?_⟩
    rw [hg _ hwf.1.1 huse.1 hins.1 hb, hg _ hwf.1.2 huse.2 hins.2.1 hi]
    exact hins.2.2 hhiA hins.1 hins.2.1
  case call fnIdx argBase retBase =>
    refine ⟨hins.1, fun hfn => ?_⟩
    rw [Array.getElem?_eq_getElem hfn] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact ⟨hag.sliceOk_right hwf.1, (hins.2 hfn).2⟩
  case callTable tblIdx idxSlot argBase retBase arity retCount =>
    refine ⟨hslot idxSlot hwf.1.1, hins.2.1, fun _ hidxB htbl => ?_⟩
    rw [hg idxSlot hwf.1.1 huse.1 hins.1 hidxB]
    have hsub := hins.2.2 hhiA hins.1 htbl
    refine ⟨hsub.1, hsub.2.1, fun hv => ?_⟩
    have hsub2 := hsub.2.2 hv
    refine ⟨hsub2.1, fun hfn => ?_⟩
    have hsub3 := hsub2.2 hfn
    refine ⟨hsub3.1, hsub3.2.1, ?_, hsub3.2.2.2⟩
    rw [hsub3.1]; exact hag.sliceOk_right hwf.1.2
  case callInd ptrSlot argBase retBase arity retCount =>
    refine ⟨hslot ptrSlot hwf.1.1, fun _ hptrB => ?_⟩
    rw [hg ptrSlot hwf.1.1 huse.1 hins.1 hptrB]
    have hsub := hins.2 hhiA hins.1
    refine ⟨hsub.1, hsub.2.1, fun hfn => ?_⟩
    have hsub2 := hsub.2.2 hfn
    refine ⟨hsub2.1, hsub2.2.1, ?_, hsub2.2.2.2⟩
    rw [hsub2.1]; exact hag.sliceOk_right hwf.1.2
  case ret resBase =>
    rw [hrc_eq, hfn_rc]
    refine ⟨hag.sliceOk_right hwf, ?_⟩
    rw [← hfn_rc]
    generalize hts : bankB.toStack = tsB at hstk ⊢
    cases hstk with
    | nil => trivial
    | cons _ _ _ _ _ _ hsrb _ _ hrb_le hsag _ _ =>
      exact ⟨hsag.hiB_lt, hsrb ▸ hsag.sliceOk_right hrb_le⟩

private theorem liveAgree_set2 {ns : UInt16} {row row' : Array Bool} {hiA hiB : ByteArray}
    (hag : FrameLiveAgree ns row hiA hiB) (hrow' : row'.size = ns.toNat)
    {d0 d1 : Slot} (v0 v1 : UInt64)
    (ha0 : Frame.SlotOk hiA d0) (ha1 : Frame.SlotOk hiA d1)
    (hb0 : Frame.SlotOk hiB d0) (hb1 : Frame.SlotOk hiB d1)
    (hstep : ∀ v, v < ns.toNat → row'.getD v false = true →
      v ≠ d0.toNat → v ≠ d1.toNat → row.getD v false = true) :
    let hiA1 := Frame.set hiA d0 v0 ha0 hag.hiA_lt
    let hiB1 := Frame.set hiB d0 v0 hb0 hag.hiB_lt
    have ha1' : Frame.SlotOk hiA1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact ha1
    have hb1' : Frame.SlotOk hiB1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact hb1
    FrameLiveAgree ns row'
      (Frame.set hiA1 d1 v1 ha1' (Frame.set_size hiA d0 v0 ha0 hag.hiA_lt ▸ hag.hiA_lt))
      (Frame.set hiB1 d1 v1 hb1' (Frame.set_size hiB d0 v0 hb0 hag.hiB_lt ▸ hag.hiB_lt)) := by
  let midRow : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
    row.getD v.val false || decide (v.val = d0.toNat)
  have hmid_sz : midRow.size = ns.toNat := by simp [midRow]
  have hmid_get : ∀ v, v < ns.toNat →
      midRow.getD v false = (row.getD v false || decide (v = d0.toNat)) := by
    intro v hv
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hmid_sz]; exact hv)]
    simp [midRow]
  have hag1 : FrameLiveAgree ns midRow
      (Frame.set hiA d0 v0 ha0 hag.hiA_lt)
      (Frame.set hiB d0 v0 hb0 hag.hiB_lt) :=
    hag.set hmid_sz v0 ha0 hb0 hag.hiA_lt hag.hiB_lt fun v hv hm hne => by
      rw [hmid_get v hv] at hm
      simpa [hne] using hm
  exact hag1.set hrow' v1 _ _ _ _ fun v hv hr' hne1 => by
    rw [hmid_get v hv]
    by_cases h0 : v = d0.toNat
    · simp [h0]
    · simp [hstep v hv hr' h0 hne1]

private def LiveStepGoal (P : Prog) (idx : Nat) (hidx : idx < P.fns.size)
    (outA outB : VM.LoopOut) : Prop :=
  match outA, outB with
  | .next pcA hiA' memA _, .next pcB hiB' memB _ =>
    pcB = pcA ∧ memB = memA ∧
    P.fns[idx].entry.toNat ≤ pcA.toNat ∧
    pcA.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
    FrameLiveAgree P.fns[idx].numSlots
      (fnLiveRow P idx (pcA.toNat - P.fns[idx].entry.toNat)) hiA' hiB'
  | _, _ => False

private theorem ite_liveStepGoal {P : Prog} {idx : Nat} {hidx : idx < P.fns.size}
    {c : Prop} [Decidable c] {pcT pcF : USize} {hiA hiB mem : ByteArray}
    (ht : P.fns[idx].entry.toNat ≤ pcT.toNat ∧
      pcT.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
      FrameLiveAgree P.fns[idx].numSlots
        (fnLiveRow P idx (pcT.toNat - P.fns[idx].entry.toNat)) hiA hiB)
    (hf : P.fns[idx].entry.toNat ≤ pcF.toNat ∧
      pcF.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
      FrameLiveAgree P.fns[idx].numSlots
        (fnLiveRow P idx (pcF.toNat - P.fns[idx].entry.toNat)) hiA hiB) :
    (if c then pcT else pcF) = (if c then pcT else pcF) ∧ mem = mem ∧
    P.fns[idx].entry.toNat ≤ (if c then pcT else pcF).toNat ∧
    (if c then pcT else pcF).toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
    FrameLiveAgree P.fns[idx].numSlots
      (fnLiveRow P idx ((if c then pcT else pcF).toNat - P.fns[idx].entry.toNat)) hiA hiB := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ⟨trivial, trivial, ht⟩
  · exact ⟨trivial, trivial, hf⟩

private theorem mem_instrSuccs_fallthrough {entry codeLen k : Nat} {ins : Instr}
    (hnt : isTerm ins = false) (hk1 : k + 1 < codeLen) :
    k + 1 ∈ instrSuccs entry codeLen k ins := by
  cases ins <;>
    first
    | exact Bool.noConfusion hnt
    | (dsimp only [instrSuccs]; simp only [hk1, ↓reduceIte]; exact List.mem_cons_self)

private theorem nonTerm_live_step {P : Prog} {idx : Nat} (hg : ProgLiveGate P)
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    {pc : USize} (hpc_eq : pc.toNat = P.fns[idx].entry.toNat + k)
    {ins : Instr}
    (hins_eq : ins = (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk))
    (hnt : isTerm ins = false) :
    k + 1 < P.fns[idx].codeLen.toNat ∧
    (pc + 1).toNat = P.fns[idx].entry.toNat + (k + 1) ∧
    (fnLiveRow P idx (k + 1)).size = P.fns[idx].numSlots.toNat ∧
    ∀ v, v < P.fns[idx].numSlots.toNat →
      (fnLiveRow P idx (k + 1)).getD v false = true →
      isDefSlot P.fns ins v = false →
      (fnLiveRow P idx k).getD v false = true := by
  have hfn_wf := hg.fn_wf hidx
  have hk1 : k + 1 < P.fns[idx].codeLen.toNat := hg.nonTerm_next_lt hidx hk (hins_eq ▸ hnt)
  have hpc1 : (pc + 1).toNat = P.fns[idx].entry.toNat + (k + 1) := by
    have := hg.pc_add1_toNat (pc := pc) (by omega); omega
  have hmem_s : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k
      ((extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk)) := by
    rw [← hins_eq]; exact mem_instrSuccs_fallthrough hnt hk1
  obtain ⟨_, hsz', hprop⟩ := hg.live_succ hidx hk hmem_s
  exact ⟨hk1, hpc1, hsz', fun v hv hls hnd => hprop v hv hls (hins_eq ▸ hnd)⟩

private theorem tgt_live_step {P : Prog} {idx : Nat} (hg : ProgLiveGate P)
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    {ins : Instr}
    (hins_eq : ins = (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk))
    (tgt : UInt32) (htr : tgtInRange P.fns[idx] tgt = true)
    (hmem_t : tgt.toNat - P.fns[idx].entry.toNat ∈
      instrSuccs P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k ins) :
    P.fns[idx].entry.toNat ≤ tgt.toUSize.toNat ∧
    tgt.toUSize.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
    (fnLiveRow P idx (tgt.toUSize.toNat - P.fns[idx].entry.toNat)).size =
      P.fns[idx].numSlots.toNat ∧
    ∀ v, v < P.fns[idx].numSlots.toNat →
      (fnLiveRow P idx (tgt.toUSize.toNat - P.fns[idx].entry.toNat)).getD v false = true →
      isDefSlot P.fns ins v = false →
      (fnLiveRow P idx k).getD v false = true := by
  simp only [tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at htr
  rw [UInt32.toNat_toUSize]
  obtain ⟨_, hsz', hprop⟩ := hg.live_succ hidx hk (hins_eq ▸ hmem_t)
  exact ⟨htr.1, htr.2, hsz', fun v hv hls hnd => hprop v hv hls (hins_eq ▸ hnd)⟩

private theorem stepCold_live {P : Prog} {idx : Nat} (hg : ProgLiveGate P)
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    {pc : USize} (hpc_eq : pc.toNat = P.fns[idx].entry.toNat + k)
    (hiA hiB mem : ByteArray) (hmem : mem.size < USize.size)
    (hag : FrameLiveAgree P.fns[idx].numSlots (fnLiveRow P idx k) hiA hiB)
    (ins : Instr)
    (hins_eq : ins = (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk))
    (hinsA : VM.InstrSafe P ⟨pc, hiA, mem, [], 0⟩ ins)
    (hinsB : VM.InstrSafe P ⟨pc, hiB, mem, [], 0⟩ ins)
    (hcold : ins matches .ashr .. | .rotl .. | .rotr .. | .rotlI .. | .rotrI ..
      | .udiv .. | .sdiv .. | .urem .. | .srem .. | .udiv0 .. | .sdiv0 ..
      | .clz .. | .ctz .. | .popcnt .. | .bswap ..) :
    LiveStepGoal P idx hidx
      (VM.stepCold P pc hiA mem ⟨[], [], 0, 0⟩ hmem hag.hiA_lt ins hinsA)
      (VM.stepCold P pc hiB mem ⟨[], [], 0, 0⟩ hmem hag.hiB_lt ins hinsB) := by
  have hwf := (hg.code_get hidx hk).2
  have huse := hg.live_use hidx hk
  rw [← hins_eq] at hwf huse
  have hhiA := hag.hiA_lt
  have hhiB := hag.hiB_lt
  have hget := fun (sl : Slot) (hsl : sl.toNat < P.fns[idx].numSlots.toNat)
      (hlv : (fnLiveRow P idx k).getD sl.toNat false = true)
      (ha : Frame.SlotOk hiA sl) (hb : Frame.SlotOk hiB sl) =>
    hag.get_eq hsl hlv ha hb hhiA hhiB
  cases ins <;> try (simp at hcold)
  all_goals
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    dsimp only [LiveStepGoal, VM.stepCold, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
  case ashr | rotl | rotr =>
    rw [hget _ hwf.1.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget _ hwf.1.2 huse.2 hinsA.2.2 hinsB.2.2]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case udiv0 =>
    rw [hget _ hwf.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget _ hwf.2 huse.2 hinsA.2.2 hinsB.2.2]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case sdiv0 =>
    rw [hget _ hwf.1.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget _ hwf.1.2 huse.2 hinsA.2.2 hinsB.2.2]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case udiv | urem =>
    rw [hget _ hwf.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget _ hwf.2 huse.2 hinsA.2.2.1 hinsB.2.2.1]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case sdiv | srem =>
    rw [hget _ hwf.1.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget _ hwf.1.2 huse.2 hinsA.2.2.1 hinsB.2.2.1]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case clz | ctz | bswap =>
    rw [hget _ hwf.1.2 huse hinsA.2 hinsB.2]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case rotlI | rotrI =>
    rw [hget _ hwf.1.1.2 huse hinsA.2 hinsB.2]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case popcnt =>
    rw [hget _ hwf.2 huse hinsA.2 hinsB.2]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)

private theorem stepMem_live {P : Prog} {idx : Nat} (hg : ProgLiveGate P)
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    {pc : USize} (hpc_eq : pc.toNat = P.fns[idx].entry.toNat + k)
    (hiA hiB mem : ByteArray) (hmem : mem.size < USize.size)
    (hag : FrameLiveAgree P.fns[idx].numSlots (fnLiveRow P idx k) hiA hiB)
    (ins : Instr)
    (hins_eq : ins = (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk))
    (hinsA : VM.InstrSafe P ⟨pc, hiA, mem, [], 0⟩ ins)
    (hinsB : VM.InstrSafe P ⟨pc, hiB, mem, [], 0⟩ ins)
    (hmemOp : ins matches .ld1 .. | .ld2 .. | .ld4 .. | .ld8 .. | .ldBool ..
      | .ld8d .. | .ld4x .. | .ld1x .. | .ld8x .. | .ld4d .. | .ld1d ..
      | .st1 .. | .st2 .. | .st4 .. | .st8 ..
      | .st8d .. | .st4x .. | .st1x .. | .st8x .. | .st4d .. | .st1d ..
      | .jvgt .. | .jvge .. | .incjlt ..) :
    LiveStepGoal P idx hidx
      (VM.stepSafeAux P P.fns rfl pc hiA mem ⟨[], [], 0, 0⟩
        hmem hag.hiA_lt (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hinsA)
      (VM.stepSafeAux P P.fns rfl pc hiB mem ⟨[], [], 0, 0⟩
        hmem hag.hiB_lt (fun _ hx => by cases hx) false
        (fun h => Bool.noConfusion h) ins hinsB) := by
  have hwf := (hg.code_get hidx hk).2
  have huse := hg.live_use hidx hk
  rw [← hins_eq] at hwf huse
  have hhiA := hag.hiA_lt
  have hhiB := hag.hiB_lt
  have hget := fun (sl : Slot) (hsl : sl.toNat < P.fns[idx].numSlots.toNat)
      (hlv : (fnLiveRow P idx k).getD sl.toNat false = true)
      (ha : Frame.SlotOk hiA sl) (hb : Frame.SlotOk hiB sl) =>
    hag.get_eq hsl hlv ha hb hhiA hhiB
  cases ins <;> try (simp at hmemOp)
  all_goals
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
  case ld1 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse hinsA.2.1 hinsB.2.1)
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ldBool =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse hinsA.2.1 hinsB.2.1)
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1).1 (hinsA.2.2 hhiA hinsA.2.1).1]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld2 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse hinsA.2.1 hinsB.2.1)
    rw [ld2_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld4 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse hinsA.2.1 hinsB.2.1)
    rw [ld4_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld8 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse hinsA.2.1 hinsB.2.1)
    rw [ld8_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld8d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hget b hwf.2 huse hinsA.2.1 hinsB.2.1]
    rw [ld8_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld4x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 2) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 2) + disp).toUSize := by
      rw [hget b hwf.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget i hwf.2 huse.2 hinsA.2.2.1 hinsB.2.2.1]
    rw [ld4_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld1x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        Frame.get hiB i hinsB.2.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        Frame.get hiA i hinsA.2.2.1 hhiA + disp).toUSize := by
      rw [hget b hwf.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget i hwf.2 huse.2 hinsA.2.2.1 hinsB.2.2.1]
    rw [ld1_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1)]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld8x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 3) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 3) + disp).toUSize := by
      rw [hget b hwf.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget i hwf.2 huse.2 hinsA.2.2.1 hinsB.2.2.1]
    rw [ld8_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld4d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hget b hwf.2 huse hinsA.2.1 hinsB.2.1]
    rw [ld4_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case ld1d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hget b hwf.2 huse hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case st1 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse.2 hinsA.2.1 hinsB.2.1)
    rw [hget _ hwf.1 huse.1 hinsA.1 hinsB.1,
      st1_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st2 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse.2 hinsA.2.1 hinsB.2.1)
    rw [hget _ hwf.1 huse.1 hinsA.1 hinsB.1,
      st2_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨trivial, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st4 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse.2 hinsA.2.1 hinsB.2.1)
    rw [hget _ hwf.1 huse.1 hinsA.1 hinsB.1,
      st4_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨trivial, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st8 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hget _ hwf.2 huse.2 hinsA.2.1 hinsB.2.1)
    rw [hget _ hwf.1 huse.1 hinsA.1 hinsB.1,
      st8_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨trivial, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st8d v b disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hget b hwf.2 huse.2 hinsA.2.1 hinsB.2.1]
    rw [hget v hwf.1 huse.1 hinsA.1 hinsB.1,
      st8_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨trivial, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st4x v b i disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 2) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 2) + disp).toUSize := by
      rw [hget b hwf.1.2 huse.1.2 hinsA.2.1 hinsB.2.1,
        hget i hwf.2 huse.2 hinsA.2.2.1 hinsB.2.2.1]
    rw [hget v hwf.1.1 huse.1.1 hinsA.1 hinsB.1,
      st4_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
        (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    refine ⟨trivial, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st1x v b i disp =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        Frame.get hiB i hinsB.2.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        Frame.get hiA i hinsA.2.2.1 hhiA + disp).toUSize := by
      rw [hget b hwf.1.2 huse.1.2 hinsA.2.1 hinsB.2.1,
        hget i hwf.2 huse.2 hinsA.2.2.1 hinsB.2.2.1]
    rw [hget v hwf.1.1 huse.1.1 hinsA.1 hinsB.1,
      st1_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
        (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1)]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st8x v b i disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 3) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 3) + disp).toUSize := by
      rw [hget b hwf.1.2 huse.1.2 hinsA.2.1 hinsB.2.1,
        hget i hwf.2 huse.2 hinsA.2.2.1 hinsB.2.2.1]
    rw [hget v hwf.1.1 huse.1.1 hinsA.1 hinsB.1,
      st8_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
        (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    refine ⟨trivial, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st4d v b disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hget b hwf.2 huse.2 hinsA.2.1 hinsB.2.1]
    rw [hget v hwf.1 huse.1 hinsA.1 hinsB.1,
      st4_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    refine ⟨trivial, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case st1d v b disp =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hget b hwf.2 huse.2 hinsA.2.1 hinsB.2.1]
    rw [hget v hwf.1 huse.1 hinsA.1 hinsB.1,
      st1_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case jvgt b i tgt | jvge b i tgt =>
    have heq : (Frame.get hiB b hinsB.1 hhiB + Frame.get hiB i hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA b hinsA.1 hhiA + Frame.get hiA i hinsA.2.1 hhiA).toUSize := by
      rw [hget b hwf.1.1 huse.1 hinsA.1 hinsB.1, hget i hwf.1.2 huse.2 hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.1 hinsB.2.1) (hinsA.2.2 hhiA hinsA.1 hinsA.2.1)]
    obtain ⟨ht1, ht2, hszT, hpropT⟩ := tgt_live_step hg hidx hk hins_eq tgt hwf.2
      (by
        dsimp only [instrSuccs]; simp only [hk1, ↓reduceIte]
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    refine ite_liveStepGoal ?_ ?_
    · exact ⟨ht1, ht2, hag.mono hszT fun v hv hr' => hpropT v hv hr' rfl⟩
    · refine ⟨by omega, by omega, ?_⟩
      rw [hoff]
      exact hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl
  case incjlt i lim tgt =>
    have ha1 : Frame.SlotOk hiA i := hinsA.1
    have ha2 : Frame.SlotOk hiA lim := hinsA.2
    have hb1 : Frame.SlotOk hiB i := hinsB.1
    have hb2 : Frame.SlotOk hiB lim := hinsB.2
    have hvi : Frame.get hiB i hb1 hhiB + 1 = Frame.get hiA i ha1 hhiA + 1 :=
      congrArg (· + 1) (hget i hwf.1.1 huse.1 ha1 hb1)
    let midRow : Array Bool := Array.ofFn (n := P.fns[idx].numSlots.toNat) fun v =>
      (fnLiveRow P idx k).getD v.val false || decide (v.val = i.toNat)
    have hmid_sz : midRow.size = P.fns[idx].numSlots.toNat := by simp [midRow]
    have hmid_get : ∀ v, v < P.fns[idx].numSlots.toNat →
        midRow.getD v false = ((fnLiveRow P idx k).getD v false || decide (v = i.toNat)) := by
      intro v hv
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hmid_sz]; exact hv)]
      simp [midRow]
    have hag_mid : FrameLiveAgree P.fns[idx].numSlots midRow
        (Frame.set hiA i (Frame.get hiA i ha1 hhiA + 1) ha1 hhiA)
        (Frame.set hiB i (Frame.get hiB i hb1 hhiB + 1) hb1 hhiB) := by
      rw [hvi]
      exact hag.set hmid_sz _ ha1 hb1 hhiA hhiB fun v hv hm hne => by
        rw [hmid_get v hv] at hm; simpa [hne] using hm
    have hlimA : Frame.SlotOk (Frame.set hiA i (Frame.get hiA i ha1 hhiA + 1) ha1 hhiA) lim := by
      unfold Frame.SlotOk; rw [Frame.set_size]; exact ha2
    have hlimB : Frame.SlotOk (Frame.set hiB i (Frame.get hiB i hb1 hhiB + 1) hb1 hhiB) lim := by
      unfold Frame.SlotOk; rw [Frame.set_size]; exact hb2
    have hvlim := hag_mid.get_eq hwf.1.2 (by rw [hmid_get _ hwf.1.2, huse.2]; simp)
      hlimA hlimB (by rw [Frame.set_size]; exact hhiA) (by rw [Frame.set_size]; exact hhiB)
    obtain ⟨ht1, ht2, hszT, hpropT⟩ := tgt_live_step hg hidx hk hins_eq tgt hwf.2
      (by
        dsimp only [instrSuccs]; simp only [hk1, ↓reduceIte]
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases hcmp : Frame.get hiA i ha1 hhiA + 1 <
        Frame.get (Frame.set hiA i (Frame.get hiA i ha1 hhiA + 1) ha1 hhiA) lim hlimA
          (by rw [Frame.set_size]; exact hhiA)
    · have hcmpB : Frame.get hiB i hb1 hhiB + 1 <
          Frame.get (Frame.set hiB i (Frame.get hiB i hb1 hhiB + 1) hb1 hhiB) lim hlimB
            (by rw [Frame.set_size]; exact hhiB) := by rw [hvlim, hvi]; exact hcmp
      simp only [hcmp, hcmpB, ↓reduceIte]
      refine ⟨trivial, trivial, ht1, ht2, hag_mid.mono hszT fun v hv hr' => ?_⟩
      rw [hmid_get v hv]
      by_cases hvi_eq : v = i.toNat
      · simp [hvi_eq]
      · simp [hpropT v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hvi_eq)]
    · have hcmpB : ¬ Frame.get hiB i hb1 hhiB + 1 <
          Frame.get (Frame.set hiB i (Frame.get hiB i hb1 hhiB + 1) hb1 hhiB) lim hlimB
            (by rw [Frame.set_size]; exact hhiB) := by rw [hvlim, hvi]; exact hcmp
      simp only [hcmp, hcmpB, ↓reduceIte]
      refine ⟨trivial, trivial, by omega, by omega, ?_⟩
      rw [hoff]
      refine hag_mid.mono hsz' fun v hv hr' => ?_
      rw [hmid_get v hv]
      by_cases hvi_eq : v = i.toNat
      · simp [hvi_eq]
      · simp [hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hvi_eq)]

private theorem stepSafeAux_nonCallRet_live {P : Prog} {idx : Nat} (hg : ProgLiveGate P)
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    {pc : USize} (hpc_eq : pc.toNat = P.fns[idx].entry.toNat + k)
    (hiA hiB mem : ByteArray) (hmem : mem.size < USize.size)
    (hag : FrameLiveAgree P.fns[idx].numSlots (fnLiveRow P idx k) hiA hiB)
    (ins : Instr) (hcr : isCallOrRet ins = false)
    (hins_eq : ins = (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk))
    (hinsA : VM.InstrSafe P ⟨pc, hiA, mem, [], 0⟩ ins)
    (hinsB : VM.InstrSafe P ⟨pc, hiB, mem, [], 0⟩ ins) :
    LiveStepGoal P idx hidx
      (VM.stepSafeAux P P.fns rfl pc hiA mem ⟨[], [], 0, 0⟩
        hmem hag.hiA_lt (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hinsA)
      (VM.stepSafeAux P P.fns rfl pc hiB mem ⟨[], [], 0, 0⟩
        hmem hag.hiB_lt (fun _ hx => by cases hx) false
        (fun h => Bool.noConfusion h) ins hinsB) := by
  have hwf := (hg.code_get hidx hk).2
  have huse := hg.live_use hidx hk
  rw [← hins_eq] at hwf huse
  have hhiA := hag.hiA_lt
  have hhiB := hag.hiB_lt
  have hget := fun (sl : Slot) (hsl : sl.toNat < P.fns[idx].numSlots.toNat)
      (hlv : (fnLiveRow P idx k).getD sl.toNat false = true)
      (ha : Frame.SlotOk hiA sl) (hb : Frame.SlotOk hiB sl) =>
    hag.get_eq hsl hlv ha hb hhiA hhiB
  cases ins
  case call | callTable | callInd | ret | stackAddr | roAddr => simp [isCallOrRet] at hcr
  case trap => exact False.elim hinsA
  case ashr | rotl | rotr | rotlI | rotrI | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    exact stepCold_live hg hidx hk hpc_eq hiA hiB mem hmem hag _ hins_eq hinsA hinsB (by simp)
  case ld1 | ld2 | ld4 | ld8 | ldBool | ld8d | ld4x | ld1x | ld8x | ld4d | ld1d
     | st1 | st2 | st4 | st8 | st8d | st4x | st1x | st8x | st4d | st1d
     | jvgt | jvge | incjlt =>
    exact stepMem_live hg hidx hk hpc_eq hiA hiB mem hmem hag _ hins_eq hinsA hinsB (by simp)
  case jmp tgt =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf] at hwf ⊢
    obtain ⟨h1, h2, hsz', hprop⟩ := tgt_live_step hg hidx hk hins_eq tgt hwf
      (by dsimp only [instrSuccs]; exact List.mem_cons_self)
    exact ⟨rfl, rfl, h1, h2, hag.mono hsz' fun v hv hr' => hprop v hv hr' rfl⟩
  case movI d imm =>
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    dsimp only [LiveStepGoal, VM.stepSafeAux]
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA hinsB hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case jnz c tgt | jeqI c _ tgt | jneI c _ tgt | jtst c _ tgt | jntst c _ tgt
     | jsgt8 c tgt | jslt8 c tgt =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    rw [hget c hwf.1 huse hinsA hinsB]
    obtain ⟨hk1, hpc1, hsz1, hprop1⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    obtain ⟨ht1, ht2, hszT, hpropT⟩ := tgt_live_step hg hidx hk hins_eq tgt hwf.2
      (by
        dsimp only [instrSuccs]; simp only [hk1, ↓reduceIte]
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    refine ite_liveStepGoal ?_ ?_
    · exact ⟨ht1, ht2, hag.mono hszT fun v hv hr' => hpropT v hv hr' rfl⟩
    · have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
      refine ⟨by omega, by omega, ?_⟩
      rw [hoff]
      exact hag.mono hsz1 fun v hv hr' => hprop1 v hv hr' rfl
  case jeq a b tgt | jne a b tgt | jult a b tgt | juge a b tgt =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget a hwf.1.1 huse.1 hinsA.1 hinsB.1, hget b hwf.1.2 huse.2 hinsA.2 hinsB.2]
    obtain ⟨hk1, hpc1, hsz1, hprop1⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    obtain ⟨ht1, ht2, hszT, hpropT⟩ := tgt_live_step hg hidx hk hins_eq tgt hwf.2
      (by
        dsimp only [instrSuccs]; simp only [hk1, ↓reduceIte]
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    refine ite_liveStepGoal ?_ ?_
    · exact ⟨ht1, ht2, hag.mono hszT fun v hv hr' => hpropT v hv hr' rfl⟩
    · have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
      refine ⟨by omega, by omega, ?_⟩
      rw [hoff]
      exact hag.mono hsz1 fun v hv hr' => hprop1 v hv hr' rfl
  case negM | notM | addI | subI | mulI | andI | orI | xorI | mov | zext | trunc =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    rw [hget _ hwf.2 huse hinsA.2 hinsB.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case shlI | lshrI | ashrI | sext =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    rw [hget _ hwf.1.2 huse hinsA.2 hinsB.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case cmpI =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    rw [hget _ hwf.1.1.2 huse hinsA.2 hinsB.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case addM | subM | mulM | and | or | xor =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget _ hwf.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget _ hwf.2 huse.2 hinsA.2.2 hinsB.2.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case shlM | lshr =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget _ hwf.1.1.2 huse.1 hinsA.2.1 hinsB.2.1, hget _ hwf.1.2 huse.2 hinsA.2.2 hinsB.2.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case cmp =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget _ hwf.1.1.1.2 huse.1 hinsA.2.1 hinsB.2.1,
      hget _ hwf.1.1.2 huse.2 hinsA.2.2 hinsB.2.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case select =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget _ hwf.1.1.2 huse.1.1 hinsA.2.1 hinsB.2.1,
      hget _ hwf.1.2 huse.1.2 hinsA.2.2.1 hinsB.2.2.1,
      hget _ hwf.2 huse.2 hinsA.2.2.2 hinsB.2.2.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact hag.set hsz' _ hinsA.1 hinsB.1 hhiA hhiB fun v hv hr' hne =>
      hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
  case addc =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget _ hwf.1.1.1.2 huse.1.1 hinsA.2.2.1 hinsB.2.2.1,
      hget _ hwf.1.1.2 huse.1.2 hinsA.2.2.2.1 hinsB.2.2.2.1,
      hget _ hwf.1.2 huse.2 hinsA.2.2.2.2 hinsB.2.2.2.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact liveAgree_set2 hag hsz' _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 fun v hv hr' h0 h1 =>
      hprop v hv hr' (by dsimp only [isDefSlot]; simp [h0, h1])
  case subb =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget _ hwf.1.1.2 huse.1.1 hinsA.2.2.1 hinsB.2.2.1,
      hget _ hwf.1.2 huse.1.2 hinsA.2.2.2.1 hinsB.2.2.2.1,
      hget _ hwf.2 huse.2 hinsA.2.2.2.2 hinsB.2.2.2.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact liveAgree_set2 hag hsz' _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 fun v hv hr' h0 h1 =>
      hprop v hv hr' (by dsimp only [isDefSlot]; simp [h0, h1])
  case smulw =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget _ hwf.1.1.1.2 huse.1 hinsA.2.2.1 hinsB.2.2.1,
      hget _ hwf.1.1.2 huse.2 hinsA.2.2.2 hinsB.2.2.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    refine ⟨rfl, rfl, by omega, by omega, ?_⟩
    rw [hoff]
    exact liveAgree_set2 hag hsz' _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 fun v hv hr' h0 h1 =>
      hprop v hv hr' (by dsimp only [isDefSlot]; simp [h0, h1])
  case umulw d0 d1 a b n m =>
    dsimp only [LiveStepGoal, VM.stepSafeAux, Instr.wf, forEachUse] at hwf huse ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huse
    rw [hget _ hwf.1.1.2 huse.1 hinsA.2.2.1 hinsB.2.2.1,
      hget _ hwf.1.2 huse.2 hinsA.2.2.2 hinsB.2.2.2]
    obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_eq hins_eq rfl
    have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
      refine ⟨trivial, trivial, by omega, by omega, ?_⟩
      rw [hoff]
      exact liveAgree_set2 hag hsz' _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 fun v hv hr' h0 h1 =>
        hprop v hv hr' (by dsimp only [isDefSlot]; simp [h0, h1])
    · by_cases h32 : n ≤ 32
      · simp only [h64, h32, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, trivial, by omega, by omega, ?_⟩
        rw [hoff]
        exact liveAgree_set2 hag hsz' _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 fun v hv hr' h0 h1 =>
          hprop v hv hr' (by dsimp only [isDefSlot]; simp [h0, h1])
      · simp only [h64, h32, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, trivial, by omega, by omega, ?_⟩
        rw [hoff]
        exact liveAgree_set2 hag hsz' _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 fun v hv hr' h0 h1 =>
          hprop v hv hr' (by dsimp only [isDefSlot]; simp [h0, h1])

/-! ## 4. Main Dirty-Frame Step Simulation & `BankHalts.of_safeHalts_live` -/

private theorem stepBankAux_preserves_live {P : Prog} (hg : ProgLiveGate P)
    (pc : USize) (hiA hiB mem : ByteArray) (stkA : List VM.SavedFrame) (rc : UInt16)
    (bank : CallBank) (hmem : mem.size < USize.size) (hhiA : hiA.size < USize.size)
    (hhiB : hiB.size < USize.size) (hrc_eq : bank.retCount = rc) (hbankOk : CallBankOk bank)
    (hstk : LiveStackRel P rc stkA bank.toStack)
    (hsp_eq : bank.sp = P.evalSp pc.toNat (stkA.map (·.pc.toNat)))
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk : k < P.fns[idx].codeLen.toNat)
    (hpc_k : pc.toNat = P.fns[idx].entry.toNat + k) (hfn_rc : rc = P.fns[idx].retCount)
    (hag : FrameLiveAgree P.fns[idx].numSlots (fnLiveRow P idx k) hiA hiB)
    (ins : Instr)
    (hins_eq : ins = (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk))
    (hinsA : VM.InstrSafe P ⟨pc, hiA, mem, stkA, rc⟩ ins)
    (hinsB : VM.InstrSafe P ⟨pc, hiB, mem, bank.toStack, bank.retCount⟩ ins) :
    match (VM.stepSafeAux P P.fns rfl pc hiA mem ⟨stkA, [], rc, 0⟩ hmem hhiA
            (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hinsA).toStepOut,
          stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl
            pc hiB mem bank hmem hhiB hbankOk ins hinsB with
    | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
    | .next s', .next pc' hi' mem' bank' => LiveStateRel P s' ⟨pc', hi', mem', bank'⟩
    | _, _ => False := by
  have hwf_ins : ins.wf P.fns P.fns[idx] = true := hins_eq ▸ (hg.code_get hidx hk).2
  have huse_ins :
      forEachUse P.fns P.fns[idx] ins (fun u => (fnLiveRow P idx k).getD u false) = true :=
    hins_eq ▸ hg.live_use hidx hk
  by_cases hcr : isCallOrRet ins = false
  · unfold stepBankAux
    simp only [hcr, ↓reduceDIte]
    have h1 : VM.InstrSafe P ⟨pc, hiA, mem, [], 0⟩ ins := instrSafe_nonCallRet_irrel hcr hinsA
    have h2 : VM.InstrSafe P ⟨pc, hiB, mem, [], 0⟩ ins := instrSafe_nonCallRet_irrel hcr hinsB
    rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl pc hiB mem hmem hhiB ins hcr h2]
    obtain ⟨pcA, hiA', memA, hA1, hA2⟩ := stepSafeAux_nonCallRet_next pc hiA mem
      ⟨stkA, [], rc, 0⟩ ⟨[], [], 0, 0⟩ hmem hhiA (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      ins hcr hinsA h1
    obtain ⟨pcB', hiB', memB', hB1, _⟩ := stepSafeAux_nonCallRet_next pc hiB mem
      ⟨[], [], 0, 0⟩ ⟨[], [], 0, 0⟩ hmem hhiB (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      ins hcr h2 h2
    have hlive_step := stepSafeAux_nonCallRet_live hg hidx hk hpc_k hiA hiB mem hmem
      hag ins hcr hins_eq h1 h2
    unfold LiveStepGoal at hlive_step
    rw [hA2, hB1] at hlive_step
    rw [hA1, hB1]
    exact ⟨hlive_step.1, hlive_step.2.1, hrc_eq, hbankOk, hstk,
      idx, hidx, hlive_step.2.2.1, hlive_step.2.2.2.1, hfn_rc, hlive_step.2.2.2.2⟩
  · cases ins with
    | call fnIdx argBase retBase =>
      unfold stepBankAux
      simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      dsimp only [VM.stepSafeAux]
      rw [VM.execCall_nil_toStepOut]
      have hk1 : k + 1 < P.fns[idx].codeLen.toNat :=
        hg.nonTerm_next_lt hidx hk (by rw [← hins_eq]; rfl)
      have hfn_wf := hg.fn_wf hidx
      have hpc1 : (pc + 1).toNat = P.fns[idx].entry.toNat + (k + 1) := by
        have := hg.pc_add1_toNat (pc := pc) (by omega); omega
      have hpc1_lt61 : (pc + 1).toNat < 2 ^ 61 := by
        have hcs : P.code.size < 2 ^ 32 := hg.code_lt
        omega
      have hspec := CallBank.execCallSp_spec P.fns P.fnStackBytes pc hiB bank fnIdx argBase retBase
        hhiB hbankOk hpc1_lt61 hinsB.1 (hinsB.2 hinsB.1).1 (hinsB.2 hinsB.1).2
      dsimp only at hspec
      rcases hspec with ⟨hpc', hok', hrc', hts', _, _, callee0, hcal_ge, hcal_lt, hhi'⟩
      have hfn_idx : fnIdx.toNat < P.fns.size := hinsB.1
      let callee := P.fns[fnIdx.toNat]'hfn_idx
      have hcal_wf := hg.fn_wf hfn_idx
      obtain ⟨hrow0_sz, hrow0_uninit⟩ := hg.entry_uninit hfn_idx
      have hwf_c := hwf_ins
      dsimp only [Instr.wf] at hwf_c
      rw [Array.getElem?_eq_getElem hfn_idx] at hwf_c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_c
      have huse_c := huse_ins
      dsimp only [forEachUse] at huse_c; rw [Array.getElem?_eq_getElem hfn_idx] at huse_c
      have harg_live := (rangeAll_iff argBase.toNat callee.arity.toNat _).mp huse_c
      have hsucc_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k
          ((extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk)) := by
        rw [← hins_eq]; dsimp only [instrSuccs]; simp only [hk1, ↓reduceIte]
        exact List.mem_cons_self
      obtain ⟨_, _, hpost⟩ := hg.live_succ hidx hk hsucc_mem
      have hag_cal : FrameLiveAgree callee.numSlots (fnLiveRow P fnIdx.toNat 0)
          (Frame.copySlice hiA argBase (Frame.initRegs callee.numSlots) 0 callee.arity
            (hinsA.2 hinsA.1).1 (VM.callee_slice_ok callee (hinsA.2 hinsA.1).2) hhiA
            (Frame.initRegs_lt_usize callee.numSlots))
          (Frame.copySlice hiB argBase callee0 0 callee.arity
            (hinsB.2 hinsB.1).1
            (VM.callee_slice_ok_of_size callee0 callee hcal_ge (hinsB.2 hinsB.1).2)
            hhiB hcal_lt) := by
        rw [← Frame.copyArgsFast_eq, ← Frame.copyArgsFast_eq]
        exact FrameLiveAgree.initDirty_call argBase hag hcal_ge hcal_lt hrow0_sz hrow0_uninit
          (hinsA.2 hinsA.1).1 (hinsB.2 hinsB.1).1
          (VM.callee_slice_ok callee (hinsA.2 hinsA.1).2)
          (VM.callee_slice_ok_of_size callee0 callee hcal_ge (hinsB.2 hinsB.1).2)
          hhiA hhiB hwf_c.1 (hinsA.2 hinsA.1).2
          (fun j hj => by
            dsimp only [callee] at harg_live hj
            exact harg_live (argBase.toNat + j) (by omega) (by omega))
      rw [hpc', hhi']
      refine ⟨rfl, rfl, hrc', hok', ?_, fnIdx.toNat, hfn_idx, ?_, ?_, rfl, ?_⟩
      · rw [hts']
        refine LiveStackRel.cons idx hidx k hk1 rfl hpc1 rfl hrc_eq.symm hfn_rc hwf_c.2 hag
          (fun v hv hr' hout => hpost v hv hr' ?_) (hfn_rc ▸ hstk)
        rw [← hins_eq]
        dsimp only [isDefSlot]; rw [Array.getElem?_eq_getElem hfn_idx]
        dsimp only [inRange]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : retBase.toNat ≤ v
        · exact Or.inr (fun h2 => hout ⟨h1, h2⟩)
        · exact Or.inl h1
      · rw [UInt32.toNat_toUSize]; exact Nat.le_refl _
      · rw [UInt32.toNat_toUSize]; omega
      · rw [UInt32.toNat_toUSize, Nat.sub_self]; exact hag_cal
    | callTable tblIdx idxSlot argBase retBase arity retCount =>
      rw [stepBankAux_callTable_eq]
      dsimp only [VM.stepSafeAux]
      rw [VM.execCallTable_nil_toStepOut]
      have hwf_c := hwf_ins
      dsimp only [Instr.wf] at hwf_c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_c
      have huse_c := huse_ins
      dsimp only [forEachUse] at huse_c
      simp only [Bool.and_eq_true] at huse_c
      have hv_eq : Frame.get hiB idxSlot hinsB.1 hhiB = Frame.get hiA idxSlot hinsA.1 hhiA :=
        hag.get_eq hwf_c.1.1 huse_c.1 hinsA.1 hinsB.1 hhiA hhiB
      have hvA := hinsA.2.2 hhiA hinsA.1 hinsA.2.1
      have hvB := hinsB.2.2 hhiB hinsB.1 hinsB.2.1
      let fnIdxA := (P.callTables[tblIdx.toNat]'hinsA.2.1)[
        (Frame.get hiA idxSlot hinsA.1 hhiA).toNat]'hvA.2.1
      let fnIdxB := (P.callTables[tblIdx.toNat]'hinsB.2.1)[
        (Frame.get hiB idxSlot hinsB.1 hhiB).toNat]'hvB.2.1
      have hfnIdx_eq : fnIdxB = fnIdxA := by
        dsimp only [fnIdxA, fnIdxB]; congr 1; exact congrArg UInt64.toNat hv_eq
      have hfsA := hvA.2.2 hvA.2.1
      have hcalA := hfsA.2 hfsA.1
      have hfsB := hvB.2.2 hvB.2.1
      have hcalB := hfsB.2 hfsB.1
      have hargB' : Frame.SliceOk hiB argBase (P.fns[fnIdxA.toNat]'hfsA.1).arity := by
        rw [hcalA.1]; exact hag.sliceOk_right hwf_c.1.2
      have hcall_eq :
          CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxB argBase retBase
            hhiB hbankOk hfsB.1 hcalB.2.2.1 hcalB.2.2.2 =
          CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxA argBase retBase
            hhiB hbankOk hfsA.1 hargB' hcalA.2.2.2 := by
        have hcongr : ∀ (f1 f2 : UInt32) (hf : f1 = f2)
            (h1 : f1.toNat < P.fns.size) (h2 : f2.toNat < P.fns.size)
            (ha1 : Frame.SliceOk hiB argBase (P.fns[f1.toNat]'h1).arity)
            (ha2 : Frame.SliceOk hiB argBase (P.fns[f2.toNat]'h2).arity)
            (hr1 : (P.fns[f1.toNat]'h1).arity.toNat ≤ (P.fns[f1.toNat]'h1).numSlots.toNat)
            (hr2 : (P.fns[f2.toNat]'h2).arity.toNat ≤ (P.fns[f2.toNat]'h2).numSlots.toNat),
            CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank f1 argBase retBase
              hhiB hbankOk h1 ha1 hr1 =
            CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank f2 argBase retBase
              hhiB hbankOk h2 ha2 hr2 := by
          intro f1 f2 hf _ _ _ _ _ _; subst hf; rfl
        exact hcongr fnIdxB fnIdxA hfnIdx_eq hfsB.1 hfsA.1 hcalB.2.2.1 hargB' hcalB.2.2.2
          hcalA.2.2.2
      have hk1 : k + 1 < P.fns[idx].codeLen.toNat :=
        hg.nonTerm_next_lt hidx hk (by rw [← hins_eq]; rfl)
      have hfn_wf := hg.fn_wf hidx
      have hpc1 : (pc + 1).toNat = P.fns[idx].entry.toNat + (k + 1) := by
        have := hg.pc_add1_toNat (pc := pc) (by omega); omega
      have hpc1_lt61 : (pc + 1).toNat < 2 ^ 61 := by
        have hcs : P.code.size < 2 ^ 32 := hg.code_lt
        omega
      have hspec := CallBank.execCallSp_spec P.fns P.fnStackBytes pc hiB bank fnIdxA argBase retBase
        hhiB hbankOk hpc1_lt61 hfsA.1 hargB' hcalA.2.2.2
      dsimp only at hspec
      rcases hspec with ⟨hpc', hok', hrc', hts', _, _, callee0, hcal_ge, hcal_lt, hhi'⟩
      let callee := P.fns[fnIdxA.toNat]'hfsA.1
      have hcal_wf := hg.fn_wf hfsA.1
      obtain ⟨hrow0_sz, hrow0_uninit⟩ := hg.entry_uninit hfsA.1
      have harg_live := (rangeAll_iff argBase.toNat arity.toNat _).mp huse_c.2
      have hsucc_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k
          ((extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk)) := by
        rw [← hins_eq]; dsimp only [instrSuccs]; simp only [hk1, ↓reduceIte]
        exact List.mem_cons_self
      obtain ⟨_, _, hpost⟩ := hg.live_succ hidx hk hsucc_mem
      have hag_cal : FrameLiveAgree callee.numSlots (fnLiveRow P fnIdxA.toNat 0)
          (Frame.copySlice hiA argBase (Frame.initRegs callee.numSlots) 0 callee.arity
            hcalA.2.2.1 (VM.callee_slice_ok callee hcalA.2.2.2) hhiA
            (Frame.initRegs_lt_usize callee.numSlots))
          (Frame.copySlice hiB argBase callee0 0 callee.arity
            hargB' (VM.callee_slice_ok_of_size callee0 callee hcal_ge hcalA.2.2.2)
            hhiB hcal_lt) := by
        rw [← Frame.copyArgsFast_eq, ← Frame.copyArgsFast_eq]
        exact FrameLiveAgree.initDirty_call argBase hag hcal_ge hcal_lt hrow0_sz hrow0_uninit
          hcalA.2.2.1 hargB'
          (VM.callee_slice_ok callee hcalA.2.2.2)
          (VM.callee_slice_ok_of_size callee0 callee hcal_ge hcalA.2.2.2)
          hhiA hhiB (by dsimp only [callee]; rw [hcalA.1]; exact hwf_c.1.2) hcalA.2.2.2
          (fun j hj => by
            dsimp only [callee] at hj
            rw [hcalA.1] at hj
            exact harg_live (argBase.toNat + j) (by omega) (by omega))
      change LiveStateRel P _
        ⟨(CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxB argBase retBase
            hhiB hbankOk hfsB.1 hcalB.2.2.1 hcalB.2.2.2).1,
         (CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxB argBase retBase
            hhiB hbankOk hfsB.1 hcalB.2.2.1 hcalB.2.2.2).2.1,
         mem,
         (CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxB argBase retBase
            hhiB hbankOk hfsB.1 hcalB.2.2.1 hcalB.2.2.2).2.2⟩
      rw [hcall_eq]
      dsimp only [LiveStateRel]
      rw [hpc', hhi']
      refine ⟨rfl, rfl, hrc', hok', ?_, fnIdxA.toNat, hfsA.1, ?_, ?_, rfl, ?_⟩
      · rw [hts']
        refine LiveStackRel.cons idx hidx k hk1 rfl hpc1 rfl hrc_eq.symm hfn_rc
          (by dsimp only [callee]; rw [hcalA.2.1]; exact hwf_c.2) hag
          (fun v hv hr' hout => hpost v hv hr' ?_) (hfn_rc ▸ hstk)
        rw [← hins_eq]
        dsimp only [isDefSlot, inRange]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : retBase.toNat ≤ v
        · exact Or.inr (fun h2 => hout ⟨h1, by dsimp only [callee]; rw [hcalA.2.1]; exact h2⟩)
        · exact Or.inl h1
      · rw [UInt32.toNat_toUSize]; exact Nat.le_refl _
      · rw [UInt32.toNat_toUSize]; dsimp only [fnIdxA]; exact Nat.lt_add_of_pos_right hcal_wf.1
      · rw [UInt32.toNat_toUSize, Nat.sub_self]; exact hag_cal
    | callInd ptrSlot argBase retBase arity retCount =>
      unfold stepBankAux
      simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      dsimp only [VM.stepSafeAux]
      rw [VM.execCall_nil_toStepOut]
      have hwf_c := hwf_ins
      dsimp only [Instr.wf] at hwf_c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_c
      have huse_c := huse_ins
      dsimp only [forEachUse] at huse_c
      simp only [Bool.and_eq_true] at huse_c
      have hv_eq : Frame.get hiB ptrSlot hinsB.1 hhiB = Frame.get hiA ptrSlot hinsA.1 hhiA :=
        hag.get_eq hwf_c.1.1 huse_c.1 hinsA.1 hinsB.1 hhiA hhiB
      have hvA := hinsA.2 hhiA hinsA.1
      have hvB := hinsB.2 hhiB hinsB.1
      let fnIdxA := (Frame.get hiA ptrSlot hinsA.1 hhiA >>> 3).toUInt32
      let fnIdxB := (Frame.get hiB ptrSlot hinsB.1 hhiB >>> 3).toUInt32
      have hfnIdx_eq : fnIdxB = fnIdxA := by
        dsimp only [fnIdxA, fnIdxB]; rw [hv_eq]
      have hcalA := hvA.2.2 hvA.2.1
      have hcalB := hvB.2.2 hvB.2.1
      have hargB' : Frame.SliceOk hiB argBase (P.fns[fnIdxA.toNat]'hvA.2.1).arity := by
        rw [hcalA.1]; exact hag.sliceOk_right hwf_c.1.2
      have hcall_eq :
          CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxB argBase retBase
            hhiB hbankOk hvB.2.1 hcalB.2.2.1 hcalB.2.2.2 =
          CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxA argBase retBase
            hhiB hbankOk hvA.2.1 hargB' hcalA.2.2.2 := by
        have hcongr : ∀ (f1 f2 : UInt32) (hf : f1 = f2)
            (h1 : f1.toNat < P.fns.size) (h2 : f2.toNat < P.fns.size)
            (ha1 : Frame.SliceOk hiB argBase (P.fns[f1.toNat]'h1).arity)
            (ha2 : Frame.SliceOk hiB argBase (P.fns[f2.toNat]'h2).arity)
            (hr1 : (P.fns[f1.toNat]'h1).arity.toNat ≤ (P.fns[f1.toNat]'h1).numSlots.toNat)
            (hr2 : (P.fns[f2.toNat]'h2).arity.toNat ≤ (P.fns[f2.toNat]'h2).numSlots.toNat),
            CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank f1 argBase retBase
              hhiB hbankOk h1 ha1 hr1 =
            CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank f2 argBase retBase
              hhiB hbankOk h2 ha2 hr2 := by
          intro f1 f2 hf _ _ _ _ _ _; subst hf; rfl
        exact hcongr fnIdxB fnIdxA hfnIdx_eq hvB.2.1 hvA.2.1 hcalB.2.2.1 hargB' hcalB.2.2.2
          hcalA.2.2.2
      have hk1 : k + 1 < P.fns[idx].codeLen.toNat :=
        hg.nonTerm_next_lt hidx hk (by rw [← hins_eq]; rfl)
      have hfn_wf := hg.fn_wf hidx
      have hpc1 : (pc + 1).toNat = P.fns[idx].entry.toNat + (k + 1) := by
        have := hg.pc_add1_toNat (pc := pc) (by omega); omega
      have hpc1_lt61 : (pc + 1).toNat < 2 ^ 61 := by
        have hcs : P.code.size < 2 ^ 32 := hg.code_lt
        omega
      have hspec := CallBank.execCallSp_spec P.fns P.fnStackBytes pc hiB bank fnIdxA argBase retBase
        hhiB hbankOk hpc1_lt61 hvA.2.1 hargB' hcalA.2.2.2
      dsimp only at hspec
      rcases hspec with ⟨hpc', hok', hrc', hts', _, _, callee0, hcal_ge, hcal_lt, hhi'⟩
      let callee := P.fns[fnIdxA.toNat]'hvA.2.1
      have hcal_wf := hg.fn_wf hvA.2.1
      obtain ⟨hrow0_sz, hrow0_uninit⟩ := hg.entry_uninit hvA.2.1
      have harg_live := (rangeAll_iff argBase.toNat arity.toNat _).mp huse_c.2
      have hsucc_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k
          ((extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk)) := by
        rw [← hins_eq]; dsimp only [instrSuccs]; simp only [hk1, ↓reduceIte]
        exact List.mem_cons_self
      obtain ⟨_, _, hpost⟩ := hg.live_succ hidx hk hsucc_mem
      have hag_cal : FrameLiveAgree callee.numSlots (fnLiveRow P fnIdxA.toNat 0)
          (Frame.copySlice hiA argBase (Frame.initRegs callee.numSlots) 0 callee.arity
            hcalA.2.2.1 (VM.callee_slice_ok callee hcalA.2.2.2) hhiA
            (Frame.initRegs_lt_usize callee.numSlots))
          (Frame.copySlice hiB argBase callee0 0 callee.arity
            hargB' (VM.callee_slice_ok_of_size callee0 callee hcal_ge hcalA.2.2.2)
            hhiB hcal_lt) := by
        rw [← Frame.copyArgsFast_eq, ← Frame.copyArgsFast_eq]
        exact FrameLiveAgree.initDirty_call argBase hag hcal_ge hcal_lt hrow0_sz hrow0_uninit
          hcalA.2.2.1 hargB'
          (VM.callee_slice_ok callee hcalA.2.2.2)
          (VM.callee_slice_ok_of_size callee0 callee hcal_ge hcalA.2.2.2)
          hhiA hhiB (by dsimp only [callee]; rw [hcalA.1]; exact hwf_c.1.2) hcalA.2.2.2
          (fun j hj => by
            dsimp only [callee] at hj
            rw [hcalA.1] at hj
            exact harg_live (argBase.toNat + j) (by omega) (by omega))
      change LiveStateRel P _
        ⟨(CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxB argBase retBase
            hhiB hbankOk hvB.2.1 hcalB.2.2.1 hcalB.2.2.2).1,
         (CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxB argBase retBase
            hhiB hbankOk hvB.2.1 hcalB.2.2.1 hcalB.2.2.2).2.1,
         mem,
         (CallBank.execCallSp P.fns P.fnStackBytes pc hiB bank fnIdxB argBase retBase
            hhiB hbankOk hvB.2.1 hcalB.2.2.1 hcalB.2.2.2).2.2⟩
      rw [hcall_eq]
      dsimp only [LiveStateRel]
      rw [hpc', hhi']
      refine ⟨rfl, rfl, hrc', hok', ?_, fnIdxA.toNat, hvA.2.1, ?_, ?_, rfl, ?_⟩
      · rw [hts']
        refine LiveStackRel.cons idx hidx k hk1 rfl hpc1 rfl hrc_eq.symm hfn_rc
          (by dsimp only [callee]; rw [hcalA.2.1]; exact hwf_c.2) hag
          (fun v hv hr' hout => hpost v hv hr' ?_) (hfn_rc ▸ hstk)
        rw [← hins_eq]
        dsimp only [isDefSlot, inRange]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : retBase.toNat ≤ v
        · exact Or.inr (fun h2 => hout ⟨h1, by dsimp only [callee]; rw [hcalA.2.1]; exact h2⟩)
        · exact Or.inl h1
      · rw [UInt32.toNat_toUSize]; exact Nat.le_refl _
      · rw [UInt32.toNat_toUSize]; dsimp only [fnIdxA]; exact Nat.lt_add_of_pos_right hcal_wf.1
      · rw [UInt32.toNat_toUSize, Nat.sub_self]; exact hag_cal
    | ret resBase =>
      unfold stepBankAux
      simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      dsimp only [VM.stepSafeAux]
      have hwf_r := hwf_ins
      dsimp only [Instr.wf] at hwf_r
      simp only [decide_eq_true_eq] at hwf_r
      have huse_r := huse_ins
      dsimp only [forEachUse] at huse_r
      have hres_live := (rangeAll_iff resBase.toNat P.fns[idx].retCount.toNat _).mp huse_r
      generalize htsB : bank.toStack = tsB at hstk
      cases hstk with
      | nil =>
        have hret := CallBank.execRetSp_nil P.fns P.fnStackBytes pc hiB mem bank resBase
          hhiB hbankOk hinsB.1 hinsB.2 htsB
        rw [hret]
        unfold VM.execRet
        dsimp only [VM.LoopOut.toStepOut]
        refine ⟨?_, rfl⟩
        have hrc_congr : ∀ (rc1 rc2 : UInt16) (hr : rc1 = rc2)
            (h1 : Frame.SliceOk hiB resBase rc1) (h2 : Frame.SliceOk hiB resBase rc2),
            Frame.readSlice hiB resBase rc1 h1 hhiB = Frame.readSlice hiB resBase rc2 h2 hhiB := by
          intro rc1 rc2 hr h1 h2; subst hr; rfl
        rw [hrc_congr _ _ hrc_eq _ (hrc_eq ▸ hinsB.1)]
        exact Frame.readSlice_liveAgree hag resBase rc
          hinsA.1 (hrc_eq ▸ hinsB.1) hhiA hhiB (hfn_rc.symm ▸ hwf_r)
          (fun j hj => hres_live (resBase.toNat + j) (by omega) (by rw [← hfn_rc]; omega))
      | cons cidx hcidx ck hck1 hspc hspc_eq hsrb hsrc hcfn_rc hcrb_le hsag hcpost hrest =>
        rename_i sa sb ra rb
        obtain ⟨bank', hret, hok', hrc', hts', _⟩ :=
          CallBank.execRetSp_cons P.fns P.fnStackBytes pc hiB mem bank resBase
            hhiB hbankOk hinsB.1 hinsB.2 htsB
        rw [hret]
        unfold VM.execRet
        dsimp only [VM.LoopOut.toStepOut]
        rw [Frame.copyRetFast_eq]
        have hcongr : ∀ (rb1 rb2 rc1 rc2 : UInt16) (hrb : rb1 = rb2) (hrc'' : rc1 = rc2)
            (h1 : Frame.SliceOk hiB resBase rc1) (h2 : Frame.SliceOk hiB resBase rc2)
            (h3 : Frame.SliceOk sb.hi rb1 rc1) (h4 : Frame.SliceOk sb.hi rb2 rc2),
            Frame.copySlice hiB resBase sb.hi rb1 rc1 h1 h3 hhiB hsag.hiB_lt =
            Frame.copySlice hiB resBase sb.hi rb2 rc2 h2 h4 hhiB hsag.hiB_lt := by
          intro rb1 rb2 rc1 rc2 hrb hrc'' h1 h2 h3 h4; subst hrb; subst hrc''; rfl
        rw [hcongr _ _ _ _ hsrb.symm hrc_eq _ (hrc_eq ▸ hinsB.1) _
          (hsrb.symm ▸ hrc_eq ▸ (htsB ▸ hinsB.2).2)]
        have hag_ret : FrameLiveAgree P.fns[cidx].numSlots (fnLiveRow P cidx (ck + 1))
            (Frame.copySlice hiA resBase sa.hi sa.retBase rc hinsA.1 hinsA.2.2 hhiA hinsA.2.1)
            (Frame.copySlice hiB resBase sb.hi sa.retBase rc (hrc_eq ▸ hinsB.1)
              (hsrb.symm ▸ hrc_eq ▸ (htsB ▸ hinsB.2).2) hhiB hsag.hiB_lt) :=
          Frame.copySlice_liveAgree resBase sa.retBase rc hag hsag (hg.row_sz hcidx hck1)
            hinsA.1 (hrc_eq ▸ hinsB.1) hinsA.2.2 (hsrb.symm ▸ hrc_eq ▸ (htsB ▸ hinsB.2).2)
            hhiA hhiB hsag.hiA_lt hsag.hiB_lt (hfn_rc.symm ▸ hwf_r) hcrb_le
            (fun j hj => hres_live (resBase.toNat + j) (by omega) (by rw [← hfn_rc]; omega))
            hcpost
        have hoff_c : sa.pc.toNat - P.fns[cidx].entry.toNat = ck + 1 := by omega
        refine ⟨hspc.symm, rfl, hrc'.trans hsrc.symm, hok',
          hts'.symm ▸ (hcfn_rc.symm ▸ hrest), cidx, hcidx, by dsimp only; omega,
          by dsimp only; omega, hcfn_rc, ?_⟩
        dsimp only
        rw [hoff_c]; exact hag_ret
    | stackAddr d off =>
      unfold stepBankAux
      simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      dsimp only [VM.stepSafeAux, VM.stepCold, VM.LoopOut.toStepOut]
      obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_k hins_eq rfl
      have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
      rw [hsp_eq]
      refine ⟨rfl, rfl, hrc_eq, hbankOk, hstk, idx, hidx,
        by dsimp only; omega, by dsimp only; omega, hfn_rc, ?_⟩
      dsimp only
      rw [hoff]
      exact hag.set hsz' _ hinsA hinsB hhiA hhiB fun v hv hr' hne =>
        hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
    | roAddr d off =>
      unfold stepBankAux
      simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      obtain ⟨hk1, hpc1, hsz', hprop⟩ := nonTerm_live_step hg hidx hk hpc_k hins_eq rfl
      have hoff : (pc + 1).toNat - P.fns[idx].entry.toNat = k + 1 := by omega
      refine ⟨rfl, rfl, hrc_eq, hbankOk, hstk, idx, hidx,
        by dsimp only; omega, by dsimp only; omega, hfn_rc, ?_⟩
      dsimp only
      rw [hoff]
      exact hag.set hsz' _ hinsA hinsB hhiA hhiB fun v hv hr' hne =>
        hprop v hv hr' (by dsimp only [isDefSlot]; exact beq_false_of_ne hne)
    | _ => simp [isCallOrRet] at hcr

/-- Single-step lockstep simulation for `CallBank` in dirty-frame mode (`ProgLiveGate P` +
`LiveStateRel P`), allowing unzeroed recycled frames on `call` via `Fuse.checkFnLiveEntry`. -/
public theorem stepBank_preserves_live {P : Prog} (hg : ProgLiveGate P)
    {s : VM.State} {c : BankCfg}
    (hs : VM.SafeStep P s) (hlive : LiveStateRel P s c)
    (hsp_eq : c.bank.sp = P.evalSp c.pc.toNat (c.bank.toStack.map (·.pc.toNat))) :
    ∃ (hc : BankSafe P c),
      match VM.stepSafe P s hs, stepBank P c hc with
      | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
      | .next s', .next pc' hi' mem' bank' => LiveStateRel P s' ⟨pc', hi', mem', bank'⟩
      | _, _ => False := by
  rcases hlive with ⟨hpc_eq, hmem_eq, hrc_eq, hbankOk, hstk, idx, hidx, hge, hlt, hfn_rc, hag⟩
  let k := s.pc.toNat - P.fns[idx].entry.toNat
  have hk : k < P.fns[idx].codeLen.toNat := by omega
  have hpc_k : s.pc.toNat = P.fns[idx].entry.toNat + k := by omega
  obtain ⟨hcode_some, hwf_ins⟩ := hg.code_get hidx hk
  have huse_ins := hg.live_use hidx hk
  let ins0 := (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk)
  have hcode_eq : P.code[s.pc.toNat]'hs.hpc = ins0 := by
    have hge_c : P.code[P.fns[idx].entry.toNat + k]? = some (P.code[s.pc.toNat]'hs.hpc) := by
      rw [← hpc_k]; exact Array.getElem?_eq_getElem hs.hpc
    rw [hge_c] at hcode_some
    exact Option.some.inj hcode_some
  have hc : BankSafe P c :=
    ⟨hpc_eq.symm ▸ hs.hpc, hmem_eq.symm ▸ hs.hmem, hag.hiB_lt, hbankOk,
      by
        have hce : P.code[c.pc.toNat]'(hpc_eq.symm ▸ hs.hpc) = ins0 := by
          have : P.code[c.pc.toNat]'(hpc_eq.symm ▸ hs.hpc) = P.code[s.pc.toNat]'hs.hpc := by
            congr 1; exact congrArg USize.toNat hpc_eq
          exact this.trans hcode_eq
        rw [hce]
        exact instrSafe_of_live hidx hpc_eq hmem_eq hrc_eq hfn_rc hstk hag ins0
          hwf_ins huse_ins (hcode_eq ▸ hs.hins)⟩
  refine ⟨hc, ?_⟩
  rcases s with ⟨pc, hiA, mem, stkA, rc⟩
  rcases c with ⟨pcB, hiB, memB, bank⟩
  dsimp only [BankCfg.toState] at hpc_eq hmem_eq hrc_eq hbankOk hstk hge hlt hfn_rc hag hc hsp_eq ⊢
  subst pcB; subst memB
  rw [← hstk.map_pc] at hsp_eq
  exact stepBankAux_preserves_live hg pc hiA hiB mem stkA rc bank hs.hmem hs.hhi hc.hhi
    hrc_eq hbankOk hstk hsp_eq hidx hk hpc_k hfn_rc hag
    (P.code[pc.toNat]'hs.hpc) hcode_eq hs.hins hc.hins

/-- Single-step lockstep simulation for a non-call/non-ret instruction in dirty-frame mode,
preserving the exact function index `idx` inside `LiveStateRel`. -/
public theorem stepBank_preserves_live_nonCallRet {P : Prog} (hg : ProgLiveGate P)
    {s : VM.State} {c : BankCfg} (hs : VM.SafeStep P s)
    (hpc_eq : c.pc = s.pc) (hmem_eq : c.mem = s.mem) (hrc_eq : c.bank.retCount = s.retCount)
    (hbankOk : CallBankOk c.bank) (hstk : LiveStackRel P s.retCount s.stk c.bank.toStack)
    {idx : Nat} (hidx : idx < P.fns.size)
    (hge : P.fns[idx].entry.toNat ≤ s.pc.toNat)
    (hlt : s.pc.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat)
    (hfn_rc : s.retCount = P.fns[idx].retCount)
    (hag : FrameLiveAgree P.fns[idx].numSlots
      (fnLiveRow P idx (s.pc.toNat - P.fns[idx].entry.toNat)) s.hi c.hi)
    (hcr : isCallOrRet (P.code[s.pc.toNat]'hs.hpc) = false) :
    ∃ (hc : BankSafe P c),
      match VM.stepSafe P s hs, stepBank P c hc with
      | .next s', .next pc' hi' mem' bank' =>
        pc' = s'.pc ∧ mem' = s'.mem ∧ bank'.retCount = s'.retCount ∧ CallBankOk bank' ∧
        LiveStackRel P s'.retCount s'.stk bank'.toStack ∧
        P.fns[idx].entry.toNat ≤ s'.pc.toNat ∧
        s'.pc.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
        s'.retCount = P.fns[idx].retCount ∧
        FrameLiveAgree P.fns[idx].numSlots
          (fnLiveRow P idx (s'.pc.toNat - P.fns[idx].entry.toNat)) s'.hi hi'
      | _, _ => False := by
  let k := s.pc.toNat - P.fns[idx].entry.toNat
  have hk : k < P.fns[idx].codeLen.toNat := by omega
  have hpc_k : s.pc.toNat = P.fns[idx].entry.toNat + k := by omega
  obtain ⟨hcode_some, hwf_ins⟩ := hg.code_get hidx hk
  have huse_ins := hg.live_use hidx hk
  let ins0 := (extractSlice P.code P.fns[idx])[k]'(by rw [extractSlice_size]; exact hk)
  have hcode_eq : P.code[s.pc.toNat]'hs.hpc = ins0 := by
    have hge_c : P.code[P.fns[idx].entry.toNat + k]? = some (P.code[s.pc.toNat]'hs.hpc) := by
      rw [← hpc_k]; exact Array.getElem?_eq_getElem hs.hpc
    rw [hge_c] at hcode_some
    exact Option.some.inj hcode_some
  have hc : BankSafe P c :=
    ⟨hpc_eq.symm ▸ hs.hpc, hmem_eq.symm ▸ hs.hmem, hag.hiB_lt, hbankOk,
      by
        have hce : P.code[c.pc.toNat]'(hpc_eq.symm ▸ hs.hpc) = ins0 := by
          have : P.code[c.pc.toNat]'(hpc_eq.symm ▸ hs.hpc) = P.code[s.pc.toNat]'hs.hpc := by
            congr 1; exact congrArg USize.toNat hpc_eq
          exact this.trans hcode_eq
        rw [hce]
        exact instrSafe_of_live hidx hpc_eq hmem_eq hrc_eq hfn_rc hstk hag ins0
          hwf_ins huse_ins (hcode_eq ▸ hs.hins)⟩
  refine ⟨hc, ?_⟩
  rcases s with ⟨pc, hiA, mem, stkA, rc⟩
  rcases c with ⟨pcB, hiB, memB, bank⟩
  dsimp only [BankCfg.toState] at hpc_eq hmem_eq hrc_eq hbankOk hstk hge hlt hfn_rc hag hc hcr
  dsimp only [BankCfg.toState] at hcode_eq ⊢
  subst pcB; subst memB
  unfold VM.stepSafe stepBank stepBankAux
  dsimp only [Array.uget]
  simp only [hcr, ↓reduceDIte]
  rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl pc hiB mem hs.hmem hc.hhi _ hcr]
  have h1 : VM.InstrSafe P ⟨pc, hiA, mem, [], 0⟩ (P.code[pc.toNat]'hs.hpc) :=
    instrSafe_nonCallRet_irrel hcr hs.hins
  have h2 : VM.InstrSafe P ⟨pc, hiB, mem, [], 0⟩ (P.code[pc.toNat]'hs.hpc) :=
    instrSafe_nonCallRet_irrel hcr hc.hins
  obtain ⟨pcA, hiA', memA, hA1, hA2⟩ := stepSafeAux_nonCallRet_next pc hiA mem
    ⟨stkA, [], rc, 0⟩ ⟨[], [], 0, 0⟩ hs.hmem hs.hhi
    (fun _ hx => by cases hx) (fun _ hx => by cases hx)
    (P.code[pc.toNat]'hs.hpc) hcr hs.hins h1
  obtain ⟨pcB', hiB', memB', hB1, _⟩ := stepSafeAux_nonCallRet_next pc hiB mem
    ⟨[], [], 0, 0⟩ ⟨[], [], 0, 0⟩ hs.hmem hc.hhi (fun _ hx => by cases hx) (fun _ hx => by cases hx)
    (P.code[pc.toNat]'hs.hpc) hcr h2 h2
  have hlive_step := stepSafeAux_nonCallRet_live hg hidx hk hpc_k hiA hiB mem hs.hmem
    hag (P.code[pc.toNat]'hs.hpc) hcr hcode_eq h1 h2
  unfold LiveStepGoal at hlive_step
  rw [hA2, hB1] at hlive_step
  rw [hA1, hB1]
  exact ⟨hlive_step.1, hlive_step.2.1, hrc_eq, hbankOk, hstk,
    hlive_step.2.2.1, hlive_step.2.2.2.1, hfn_rc, hlive_step.2.2.2.2⟩

public theorem bankHaltsIn_of_safeHaltsIn_live {P : Prog} (hg : ProgLiveGate P) :
    ∀ {n : Nat} {s : VM.State} {c : BankCfg},
      VM.SafeHaltsIn P n s → LiveStateRel P s c → BankSpRel P c → BankHaltsIn P n c
  | 0, s, c, .zero hs hdone, hl, hspRel => by
    obtain ⟨rs, mem, hd⟩ := hdone
    obtain ⟨hc, hmatch⟩ := stepBank_preserves_live hg hs hl hspRel.sp_eq
    rw [hd] at hmatch
    cases hB : stepBank P c hc with
    | next _ _ _ _ => rw [hB] at hmatch; exact False.elim hmatch
    | done rsB memB => exact .zero hc ⟨rsB, memB, hB⟩
  | n + 1, s, c, .succ hs hnext, hl, hspRel => by
    obtain ⟨hc, hmatch⟩ := stepBank_preserves_live hg hs hl hspRel.sp_eq
    have hspNext := stepBank_preserves_bankSpRel hc hspRel
    refine .succ hc fun pc' hi' mem' bank' hB => ?_
    rw [hB] at hmatch hspNext
    cases hA : VM.stepSafe P s hs with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s' =>
      rw [hA] at hmatch
      exact bankHaltsIn_of_safeHaltsIn_live hg (hnext s' hA) hmatch hspNext

/-- Construct initial `LiveStateRel` for dirty-frame execution starting with an empty call stack
inside a valid function `P.fns[idx]`. -/
public theorem LiveStateRel.of_init_empty {P : Prog} (hg : ProgLiveGate P)
    {pc : USize} {hi mem : ByteArray} {retCount : UInt16}
    {idx : Nat} (hidx : idx < P.fns.size)
    (hge : P.fns[idx].entry.toNat ≤ pc.toNat)
    (hlt : pc.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat)
    (hrc : retCount = P.fns[idx].retCount)
    (hhi_ge : P.fns[idx].numSlots.toNat * 8 ≤ hi.size)
    (hhi_lt : hi.size < USize.size) (sp : UInt64 := 0) :
    LiveStateRel P ⟨pc, hi, mem, [], retCount⟩
      ⟨pc, hi, mem, CallBank.initEmpty retCount sp⟩ := by
  have hk : pc.toNat - P.fns[idx].entry.toNat < P.fns[idx].codeLen.toNat := by omega
  refine ⟨rfl, rfl, rfl, CallBank.initEmpty_ok retCount sp,
    by dsimp only; rw [CallBank.initEmpty_toStack retCount sp]; exact .nil retCount,
    idx, hidx, hge, hlt, hrc,
    FrameLiveAgree.of_refl hhi_ge hhi_lt (hg.row_sz hidx hk)⟩

public theorem BankHalts.of_safeHalts_live {P : Prog} (hg : ProgLiveGate P)
    {pc : USize} {hi mem : ByteArray} {retCount : UInt16}
    {idx : Nat} (hidx : idx < P.fns.size)
    (hge : P.fns[idx].entry.toNat ≤ pc.toNat)
    (hlt : pc.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat)
    (hrc : retCount = P.fns[idx].retCount)
    (hhi_ge : P.fns[idx].numSlots.toNat * 8 ≤ hi.size)
    (h : VM.SafeHalts P ⟨pc, hi, mem, [], retCount⟩)
    (hfsb0 : P.fnStackBytes = #[] := by rfl) :
    BankHalts P ⟨pc, hi, mem, CallBank.initEmpty retCount⟩ := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, bankHaltsIn_of_safeHaltsIn_live hg hn
    (LiveStateRel.of_init_empty hg hidx hge hlt hrc hhi_ge
      (VM.SafeHalts.safeStep ⟨n, hn⟩).hhi) ?_⟩
  exact Or.inl ⟨by simp [Prog.stackActive, stackLayoutOk, hfsb0], hfsb0, rfl,
    fun _ hk => absurd hk (by simp [CallBank.initEmpty, flatDepth])⟩

/-! ## 5. Unified `PackStateRel` -/

/-- Liveness-gated refinement relation between `VM.State` (`runSafeSlow`) and `BankCfg`
(`Pack64VM` / `CallBank`): pairs `BankSpRel P c` (guest stack-pointer tracking) with
`ProgLiveGate P` and `LiveStateRel P s c`. -/
@[expose] public def PackStateRel (P : Prog) (s : VM.State) (c : BankCfg) : Prop :=
  BankSpRel P c ∧ ProgLiveGate P ∧ LiveStateRel P s c

public theorem stepBank_preserves_packStateRel {P : Prog} {s : VM.State} {c : BankCfg}
    (hs : VM.SafeStep P s) (hrel : PackStateRel P s c) :
    ∃ (hc : BankSafe P c),
      match VM.stepSafe P s hs, stepBank P c hc with
      | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
      | .next s', .next pc' hi' mem' bank' => PackStateRel P s' ⟨pc', hi', mem', bank'⟩
      | _, _ => False := by
  obtain ⟨hspRel, hg, hlive⟩ := hrel
  obtain ⟨hc, hmatch⟩ := stepBank_preserves_live hg hs hlive hspRel.sp_eq
  have hspNext := stepBank_preserves_bankSpRel hc hspRel
  refine ⟨hc, ?_⟩
  cases hA : VM.stepSafe P s hs with
  | done _ _ =>
    cases hB : stepBank P c hc with
    | done _ _ => rw [hA, hB] at hmatch; exact hmatch
    | next _ _ _ _ => rw [hA, hB] at hmatch; exact hmatch
  | next s' =>
    cases hB : stepBank P c hc with
    | done _ _ => rw [hA, hB] at hmatch; exact hmatch
    | next pc' hi' mem' bank' =>
      rw [hA, hB] at hmatch; rw [hB] at hspNext; dsimp only at hmatch hspNext ⊢
      exact ⟨hspNext, hg, hmatch⟩

end LeanQbe.T.FastInterp
