/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr

/-!
# Function Code-Range Closure (`LeanQbe.T.FastInterp.ProgClosed`)

Pure `Prog` / `Instr` definitions and structural lemmas (`Instr.isTerminator`, `FnInfo.closed`,
`Prog.closed`, `prog_wf_fn_props`, `prog_closed_fn`, `wfRange_getElem`, `closed_next_in_range`,
`pc_add_one_toNat`) decoupled from `VM` / `Frame` / `Mem` / `ByteArrayLE` so pure `AVM` pass proofs
(`Fuse*Lemmas`, `CleanJmp*Lemmas`, `SlotAllocWfLemmas`) do not depend on `LeanQbeByteArrayLE`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Function Code-Range Closure (`Prog.closed`) & `Prog.wf` Helpers -/

/-- Instructions that never fall through to `pc + 1`. -/
@[expose] public def Instr.isTerminator : Instr → Bool
  | .jmp _ | .ret _ | .trap => true
  | _ => false

/-- Check that `fn`'s last instruction is a terminator (`jmp` / `ret` / `trap`), so sequential
execution cannot fall off the end of `[fn.entry, fn.entry + fn.codeLen)`. -/
@[expose] public def FnInfo.closed (code : Array Instr) (fn : FnInfo) : Bool :=
  match code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
  | some ins => ins.isTerminator
  | none => false

/-- Decidable check that every function in `P` ends with a terminator. -/
@[expose] public def Prog.closed (P : Prog) : Bool :=
  P.fns.all (FnInfo.closed P.code)

public theorem array_all_mem {α : Type} {xs : Array α} {p : α → Bool}
    (h : xs.all p = true) {x : α} (hx : x ∈ xs.toList) : p x = true := by
  have hl : xs.toList.all p = true := by simpa [Array.all_toList] using h
  exact List.all_eq_true.mp hl x hx

public theorem prog_wf_fn_props {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    P.code.size < 2 ^ 32 ∧
    0 < fn.codeLen.toNat ∧
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
    fn.arity.toNat ≤ fn.numSlots.toNat ∧
    wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true] at hwf
  obtain ⟨⟨⟨⟨_, hcsz⟩, _⟩, _⟩, hall⟩ := hwf
  have hfn_wf := array_all_mem hall hfn
  simp only [Bool.and_eq_true] at hfn_wf
  obtain ⟨⟨⟨hlen, hbound⟩, har⟩, hwfr⟩ := hfn_wf
  exact ⟨decide_eq_true_eq.mp hcsz, decide_eq_true_eq.mp hlen,
    decide_eq_true_eq.mp hbound, decide_eq_true_eq.mp har, hwfr⟩

public theorem prog_closed_fn {P : Prog} {fn : FnInfo}
    (hclosed : P.closed = true) (hfn : fn ∈ P.fns.toList) :
    FnInfo.closed P.code fn = true :=
  array_all_mem hclosed hfn

public theorem wfRange_getElem {code : Array Instr} {fns : Array FnInfo} {fn : FnInfo} :
    ∀ (start count pc : Nat),
      wfRange code fns fn start count = true →
      start ≤ pc → pc < start + count →
      ∃ ins, code[pc]? = some ins ∧ ins.wf fns fn = true
  | _, 0, _, _, hle, hlt => by omega
  | start, k + 1, pc, hwfr, hle, hlt => by
    unfold wfRange at hwfr
    cases hget : code[start]? with
    | none => simp [hget] at hwfr
    | some ins =>
      simp only [hget, Bool.and_eq_true] at hwfr
      by_cases heq : pc = start
      · subst heq; exact ⟨ins, hget, hwfr.1⟩
      · exact wfRange_getElem (start + 1) k pc hwfr.2 (by omega) (by omega)

public theorem closed_next_in_range {P : Prog} {fn : FnInfo} {pc : Nat} {ins : Instr}
    (hclosed : FnInfo.closed P.code fn = true)
    (hlen : 0 < fn.codeLen.toNat)
    (_hle : fn.entry.toNat ≤ pc) (hlt : pc < fn.entry.toNat + fn.codeLen.toNat)
    (hget : P.code[pc]? = some ins) (hnot : ins.isTerminator = false) :
    pc + 1 < fn.entry.toNat + fn.codeLen.toNat := by
  by_cases hlt' : pc + 1 < fn.entry.toNat + fn.codeLen.toNat
  · exact hlt'
  · have heq : pc = fn.entry.toNat + fn.codeLen.toNat - 1 := by omega
    unfold FnInfo.closed at hclosed
    rw [← heq, hget] at hclosed
    simp [hnot] at hclosed

public theorem pc_add_one_toNat {P : Prog} {pc : USize}
    (hlt : pc.toNat < P.code.size) (hcsz : P.code.size < 2 ^ 32) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hlt1 : 1 < 2 ^ System.Platform.numBits := by omega
  have hltp : pc.toNat + 1 < 2 ^ System.Platform.numBits := by
    have hpc : pc.toNat < USize.size := pc.toBitVec.isLt
    omega
  have h1 : (1 : USize).toNat = 1 := by
    rw [USize.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt]
  simpa [USize.size] using hltp

/-! ## 2. Contiguous Function Partition & `Prog.evalSp` Preservation Lemmas -/

public theorem checkFnContigLoop_ge (fns : Array FnInfo) (idx curEntry j : Nat)
    (hloop : checkFnContigLoop fns idx curEntry = true)
    (hle : idx ≤ j) (hj : j < fns.size) :
    curEntry ≤ fns[j].entry.toNat ∧ 0 < fns[j].codeLen.toNat := by
  have hidx : idx < fns.size := Nat.lt_of_le_of_lt hle hj
  unfold checkFnContigLoop at hloop
  simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hloop
  rcases hloop with ⟨⟨hlen, hentry⟩, hrec⟩
  by_cases heq : j = idx
  · subst heq
    exact ⟨by omega, hlen⟩
  · have ⟨hle', hlen'⟩ :=
      checkFnContigLoop_ge fns (idx + 1) (curEntry + fns[idx].codeLen.toNat) j hrec (by omega) hj
    exact ⟨by omega, hlen'⟩
termination_by fns.size - idx

public theorem pcStackBytesLoop_eq_of_contig (fns : Array FnInfo)
    (fnStackBytes : Array UInt32) (pc idx curEntry j : Nat)
    (hloop : checkFnContigLoop fns idx curEntry = true)
    (hle : idx ≤ j) (hj : j < fns.size)
    (hge : fns[j].entry.toNat ≤ pc) (hlt : pc < fns[j].entry.toNat + fns[j].codeLen.toNat) :
    pcStackBytesLoop fns fnStackBytes pc idx = fnStackBytes.getD j 0 := by
  have hidx : idx < fns.size := Nat.lt_of_le_of_lt hle hj
  have hloop' := hloop
  unfold checkFnContigLoop at hloop'
  simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hloop'
  rcases hloop' with ⟨⟨_, hentry⟩, hrec⟩
  unfold pcStackBytesLoop
  simp only [hidx, ↓reduceDIte]
  by_cases heq : j = idx
  · subst heq
    have hcond : (decide (fns[j].entry.toNat ≤ pc) &&
        decide (pc < fns[j].entry.toNat + fns[j].codeLen.toNat)) = true := by
      simp [hge, hlt]
    simp [hcond]
  · have ⟨hle', _⟩ :=
      checkFnContigLoop_ge fns (idx + 1) (curEntry + fns[idx].codeLen.toNat) j hrec (by omega) hj
    have hnot : ¬(pc < fns[idx].entry.toNat + fns[idx].codeLen.toNat) := by omega
    have hcond : (decide (fns[idx].entry.toNat ≤ pc) &&
        decide (pc < fns[idx].entry.toNat + fns[idx].codeLen.toNat)) = false := by
      simp [hnot]
    simp only [hcond]
    exact pcStackBytesLoop_eq_of_contig fns fnStackBytes pc (idx + 1)
      (curEntry + fns[idx].codeLen.toNat) j hrec (by omega) hj hge hlt
termination_by fns.size - idx

public theorem pcStackBytes_eq_of_stackLayoutOk {fns : Array FnInfo}
    {fnStackBytes : Array UInt32} {j pc : Nat}
    (hok : stackLayoutOk fns fnStackBytes = true) (hj : j < fns.size)
    (hge : fns[j].entry.toNat ≤ pc) (hlt : pc < fns[j].entry.toNat + fns[j].codeLen.toNat) :
    pcStackBytes fns fnStackBytes pc = fnStackBytes.getD j 0 := by
  unfold stackLayoutOk at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨hne, _⟩, hcontig⟩
  unfold pcStackBytes
  rw [hne]
  exact pcStackBytesLoop_eq_of_contig fns fnStackBytes pc 0 0 j hcontig (Nat.zero_le _) hj hge hlt

private theorem checkFnContigLoop_walk (fns : Array FnInfo) (idx cur k : Nat)
    (hl : checkFnContigLoop fns idx cur = true) (hle : idx ≤ k) (hk : k < fns.size) :
    ∃ curK, checkFnContigLoop fns k curK = true := by
  by_cases heq : idx = k
  · subst heq; exact ⟨cur, hl⟩
  · have hidx : idx < fns.size := by omega
    unfold checkFnContigLoop at hl
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true] at hl
    exact checkFnContigLoop_walk fns (idx + 1) (cur + fns[idx].codeLen.toNat) k hl.2 (by omega) hk
termination_by fns.size - idx

public theorem contig_range_unique {fns : Array FnInfo} {i j pc : Nat}
    (hcontig : checkFnContig fns = true)
    (hi : i < fns.size) (hj : j < fns.size)
    (hge_i : fns[i].entry.toNat ≤ pc) (hlt_i : pc < fns[i].entry.toNat + fns[i].codeLen.toNat)
    (hge_j : fns[j].entry.toNat ≤ pc) (hlt_j : pc < fns[j].entry.toNat + fns[j].codeLen.toNat) :
    i = j := by
  have hstep : ∀ (a b cur : Nat), checkFnContigLoop fns a cur = true →
      a < b → (ha : a < fns.size) → (hb : b < fns.size) →
      fns[a].entry.toNat + fns[a].codeLen.toNat ≤ fns[b].entry.toNat := by
    intro a b cur hl hab ha hb
    unfold checkFnContigLoop at hl
    simp only [ha, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hl
    have ⟨hle, _⟩ :=
      checkFnContigLoop_ge fns (a + 1) (cur + fns[a].codeLen.toNat) b hl.2 (by omega) hb
    have hent : fns[a].entry.toNat = cur := hl.1.2
    omega
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨curI, hlI⟩ := checkFnContigLoop_walk fns 0 0 i hcontig (Nat.zero_le _) hi
    have := hstep i j curI hlI hij hi hj
    omega
  · rfl
  · obtain ⟨curJ, hlJ⟩ := checkFnContigLoop_walk fns 0 0 j hcontig (Nat.zero_le _) hj
    have := hstep j i curJ hlJ hji hj hi
    omega

private theorem checkFnContigLoop_of_prefix (fns : Array FnInfo) (prefixFn : Nat → Nat)
    (hstep : ∀ i (hi : i < fns.size),
      0 < fns[i].codeLen.toNat ∧
      fns[i].entry.toNat = prefixFn i ∧
      prefixFn (i + 1) = prefixFn i + fns[i].codeLen.toNat)
    (idx : Nat) :
    checkFnContigLoop fns idx (prefixFn idx) = true := by
  unfold checkFnContigLoop
  by_cases h : idx < fns.size
  · obtain ⟨hpos, hent, hnxt⟩ := hstep idx h
    simp only [h, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hpos, hent⟩, hnxt ▸ checkFnContigLoop_of_prefix fns prefixFn hstep (idx + 1)⟩
  · simp [h]
termination_by fns.size - idx

public theorem checkFnContig_of_prefix (fns : Array FnInfo) (prefixFn : Nat → Nat)
    (h0 : prefixFn 0 = 0)
    (hstep : ∀ i (hi : i < fns.size),
      0 < fns[i].codeLen.toNat ∧
      fns[i].entry.toNat = prefixFn i ∧
      prefixFn (i + 1) = prefixFn i + fns[i].codeLen.toNat) :
    checkFnContig fns = true := by
  unfold checkFnContig
  simpa [h0] using checkFnContigLoop_of_prefix fns prefixFn hstep 0

private theorem foldl_codeLen_eq_prefix (fns : Array FnInfo) (prefixFn : Nat → Nat)
    (hstep : ∀ i (hi : i < fns.size), prefixFn (i + 1) = prefixFn i + fns[i].codeLen.toNat) :
    ∀ (xs : List FnInfo) (k : Nat),
      xs = fns.toList.drop k → k ≤ fns.size →
      xs.foldl (fun acc fn => acc + fn.codeLen.toNat) (prefixFn k) = prefixFn fns.size
  | [], k, hxs, _ => by
    have hk : k = fns.size := by
      have hlen := congrArg List.length hxs
      simp only [List.length_nil, List.length_drop, Array.length_toList] at hlen
      omega
    subst hk; rfl
  | fn :: rest, k, hxs, _ => by
    have hk : k < fns.size := by
      have hlen := congrArg List.length hxs
      simp only [List.length_cons, List.length_drop, Array.length_toList] at hlen
      omega
    have hfn : fn = fns[k] := by
      have hhead : (fns.toList.drop k)[0]? = some fn := by rw [← hxs]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at hhead
      have hg : fns.toList[k]? = some fns[k] := by
        rw [List.getElem?_eq_getElem (Array.length_toList ▸ hk)]; rfl
      rw [hg] at hhead
      exact (Option.some.inj hhead).symm
    have hrest : rest = fns.toList.drop (k + 1) := by
      have htl := congrArg List.tail hxs
      simpa [List.tail_drop] using htl
    simp only [List.foldl_cons, hfn, ← hstep k hk]
    exact foldl_codeLen_eq_prefix fns prefixFn hstep rest (k + 1) hrest (by omega)

public theorem totalFnCodeLen_eq_prefix (fns : Array FnInfo) (prefixFn : Nat → Nat)
    (h0 : prefixFn 0 = 0)
    (hstep : ∀ i (hi : i < fns.size), prefixFn (i + 1) = prefixFn i + fns[i].codeLen.toNat) :
    totalFnCodeLen fns = prefixFn fns.size := by
  unfold totalFnCodeLen
  rw [← Array.foldl_toList, ← h0]
  exact foldl_codeLen_eq_prefix fns prefixFn hstep fns.toList 0 (by simp) (Nat.zero_le _)

public theorem checkFnCover_of_prefix (fns : Array FnInfo) (codeSize : Nat)
    (prefixFn : Nat → Nat) (h0 : prefixFn 0 = 0)
    (hstep : ∀ i (hi : i < fns.size),
      0 < fns[i].codeLen.toNat ∧
      fns[i].entry.toNat = prefixFn i ∧
      prefixFn (i + 1) = prefixFn i + fns[i].codeLen.toNat)
    (hend : prefixFn fns.size = codeSize) :
    checkFnCover fns codeSize = true := by
  unfold checkFnCover
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨checkFnContig_of_prefix fns prefixFn h0 hstep,
    (totalFnCodeLen_eq_prefix fns prefixFn h0 fun i hi => (hstep i hi).2.2).trans hend⟩

private theorem fn_of_checkFnCover_loop (fns : Array FnInfo) (pc idx cur : Nat)
    (hl : checkFnContigLoop fns idx cur = true)
    (hge : cur ≤ pc)
    (hlt : pc < (fns.toList.drop idx).foldl (fun acc fn => acc + fn.codeLen.toNat) cur) :
    ∃ j : Nat, ∃ hj : j < fns.size,
      fns[j].entry.toNat ≤ pc ∧ pc < fns[j].entry.toNat + fns[j].codeLen.toNat := by
  by_cases h : idx < fns.size
  · unfold checkFnContigLoop at hl
    simp only [h, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
    rcases hl with ⟨⟨_, hent⟩, hrec⟩
    have hdrop : fns.toList.drop idx = fns[idx] :: fns.toList.drop (idx + 1) := by
      have hd := (List.getElem_cons_drop (Array.length_toList ▸ h)).symm
      rwa [show fns.toList[idx]'(Array.length_toList ▸ h) = fns[idx] from rfl] at hd
    rw [hdrop, List.foldl_cons] at hlt
    by_cases hcur : pc < cur + fns[idx].codeLen.toNat
    · exact ⟨idx, h, by omega, by omega⟩
    · exact fn_of_checkFnCover_loop fns pc (idx + 1) (cur + fns[idx].codeLen.toNat)
        hrec (by omega) hlt
  · have hge_sz : fns.size ≤ idx := Nat.le_of_not_lt h
    have hnil : fns.toList.drop idx = [] :=
      List.drop_eq_nil_of_le (by simpa using hge_sz)
    rw [hnil, List.foldl_nil] at hlt
    omega
termination_by fns.size - idx

public theorem fn_of_checkFnCover {fns : Array FnInfo} {codeSize pc : Nat}
    (hcov : checkFnCover fns codeSize = true) (hpc : pc < codeSize) :
    ∃ idx : Nat, ∃ hidx : idx < fns.size,
      fns[idx].entry.toNat ≤ pc ∧ pc < fns[idx].entry.toNat + fns[idx].codeLen.toNat := by
  unfold checkFnCover at hcov
  simp only [Bool.and_eq_true, beq_iff_eq] at hcov
  obtain ⟨hcontig, htot⟩ := hcov
  have hfold : totalFnCodeLen fns =
      (fns.toList.foldl (fun acc fn => acc + fn.codeLen.toNat) 0) := by
    unfold totalFnCodeLen; rw [← Array.foldl_toList]
  apply fn_of_checkFnCover_loop fns pc 0 0 hcontig (Nat.zero_le _)
  simpa [← hfold, htot] using hpc

/-- Agreement of active stack-slab metadata between two `Prog`s across an optimizer pass. -/
@[expose] public def SameStackMeta (P P' : Prog) : Prop :=
  (P.stackActive = false ∧ P'.stackActive = false) ∨
  (P.stackActive = true ∧ P'.stackActive = true ∧
    P'.fnStackBytes = P.fnStackBytes ∧ P'.spInit = P.spInit)

/-- Pair of PCs located inside the same function index `idx` of `P` and `P'`. -/
@[expose] public def PcPairRel (P P' : Prog) (pc pc' : Nat) : Prop :=
  ∃ idx : Nat, ∃ h1 : idx < P.fns.size, ∃ h2 : idx < P'.fns.size,
    P.fns[idx].entry.toNat ≤ pc ∧ pc < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
    P'.fns[idx].entry.toNat ≤ pc' ∧ pc' < P'.fns[idx].entry.toNat + P'.fns[idx].codeLen.toNat

/-- Pointwise `PcPairRel` over caller return-PC lists. -/
public inductive PcListRel (P P' : Prog) : List Nat → List Nat → Prop where
  | nil : PcListRel P P' [] []
  | cons {x y : Nat} {xs ys : List Nat} :
      PcPairRel P P' x y → PcListRel P P' xs ys → PcListRel P P' (x :: xs) (y :: ys)

public theorem sameStackMeta_refl (P : Prog) : SameStackMeta P P := by
  cases h : P.stackActive
  · exact Or.inl ⟨h, h⟩
  · exact Or.inr ⟨h, h, rfl, rfl⟩

public theorem sameStackMeta_of_same_fns {P P' : Prog}
    (hfns : P'.fns = P.fns)
    (hfsb : P'.fnStackBytes = P.fnStackBytes)
    (hsp : P'.spInit = P.spInit) :
    SameStackMeta P P' := by
  have hsa : P'.stackActive = P.stackActive := by
    simp [Prog.stackActive, hfns, hfsb]
  cases h : P.stackActive
  · exact Or.inl ⟨h, hsa.trans h⟩
  · exact Or.inr ⟨h, hsa.trans h, hfsb, hsp⟩

public theorem sameStackMeta_of_both_contig {P P' : Prog}
    (hsz : P'.fns.size = P.fns.size)
    (hc1 : checkFnContig P.fns = true)
    (hc2 : checkFnContig P'.fns = true)
    (hfsb : P'.fnStackBytes = P.fnStackBytes)
    (hsp : P'.spInit = P.spInit) :
    SameStackMeta P P' := by
  have hsa : P'.stackActive = P.stackActive := by
    simp [Prog.stackActive, stackLayoutOk, hsz, hc1, hc2, hfsb]
  cases h : P.stackActive
  · exact Or.inl ⟨h, hsa.trans h⟩
  · exact Or.inr ⟨h, hsa.trans h, hfsb, hsp⟩

public theorem sameStackMeta_of_gated {P P' : Prog}
    (hsz : P'.fns.size = P.fns.size)
    (hc2 : checkFnContig P'.fns = true)
    (hfsb : P'.fnStackBytes = if P.stackActive then P.fnStackBytes else #[])
    (hsp : P'.spInit = if P.stackActive then P.spInit else 0) :
    SameStackMeta P P' := by
  cases h : P.stackActive
  · refine Or.inl ⟨h, ?_⟩
    have hfsb0 : P'.fnStackBytes = #[] := by rw [hfsb]; simp [h]
    simp [Prog.stackActive, stackLayoutOk, hfsb0]
  · have hfsb1 : P'.fnStackBytes = P.fnStackBytes := by rw [hfsb]; simp [h]
    have hsp1 : P'.spInit = P.spInit := by rw [hsp]; simp [h]
    refine Or.inr ⟨h, ?_, hfsb1, hsp1⟩
    have hok : stackLayoutOk P.fns P.fnStackBytes = true := h
    unfold stackLayoutOk at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    unfold Prog.stackActive stackLayoutOk
    simp [hfsb1, hsz, hc2, hok.1.1, hok.1.2]

public theorem SameStackMeta.evalSp_eq {P P' : Prog} (hsm : SameStackMeta P P')
    {pc pc' : Nat} {stkPcs stkPcs' : List Nat}
    (hpc : PcPairRel P P' pc pc')
    (hstk : PcListRel P P' stkPcs stkPcs') :
    P'.evalSp pc' stkPcs' = P.evalSp pc stkPcs := by
  rcases hsm with ⟨ha, ha'⟩ | ⟨ha, ha', hfsb, hsp⟩
  · unfold Prog.evalSp evalSpAt
    have h1 : stackLayoutOk P.fns P.fnStackBytes = false := ha
    have h2 : stackLayoutOk P'.fns P'.fnStackBytes = false := ha'
    simp [h1, h2]
  · have hok : stackLayoutOk P.fns P.fnStackBytes = true := ha
    have hok' : stackLayoutOk P'.fns P'.fnStackBytes = true := ha'
    have hpc_eq : ∀ {q q'}, PcPairRel P P' q q' →
        pcStackBytes P'.fns P'.fnStackBytes q' = pcStackBytes P.fns P.fnStackBytes q := by
      rintro q q' ⟨idx, h1, h2, hge1, hlt1, hge2, hlt2⟩
      rw [pcStackBytes_eq_of_stackLayoutOk hok h1 hge1 hlt1,
        pcStackBytes_eq_of_stackLayoutOk hok' h2 hge2 hlt2, hfsb]
    have hsum_eq : ∀ {xs ys}, PcListRel P P' xs ys →
        sumStackBytes P'.fns P'.fnStackBytes ys = sumStackBytes P.fns P.fnStackBytes xs := by
      intro xs ys hfor
      induction hfor with
      | nil => rfl
      | cons hr _ ih =>
        simp only [sumStackBytes, hpc_eq hr, ih]
    unfold Prog.evalSp evalSpAt
    simp only [hok, hok', ↓reduceIte, hsp, hpc_eq hpc, hsum_eq hstk]

end LeanQbe.T.FastInterp
