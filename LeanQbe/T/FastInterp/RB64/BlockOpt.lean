/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.BlockOptCheck
public import LeanQbe.T.FastInterp.RB64.OptPasses

/-!
# Validated Unified Mid-Tier Block Optimizer (`LeanQbe.T.FastInterp.RB64.BlockOpt`)

M1-clean, A7-clean (`0` `FastInterp.Instr`/`CallBank` imports, `0` proof imports) top-level driver
pairing the untrusted 3-stage optimizer (`RB64.OptPasses`) with the single trusted symbolic block
validator (`RB64.checkProgOpt`):

* `optProg`: sequential validated optimizer (`FuseCore ≫ CleanJmp ≫ FuseAmode`, with optional
  `truncSt4` peepholes and `protFn` kernel-protection callback). Returns `P` unchanged on failure.
* `optProgWithStats`: returns `(optProg, passedCheck, truncSt4Stats)` for benchmarking/testing.
* `optProgPar`: certified LPT-balanced `Task.spawn` parallel optimizer returning bit-identical
  output to `optProg` (`optProgPar_eq` proved with `<= std3` in `RB64.BlockOptLemmas`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## 1. Sequential Validated Driver (`optProg`, `optProgWithStats`) -/

/-- Run the untrusted 3-stage optimizer and validate its output with `checkProgOpt`, returning
`(resultProg, checkPassed, truncSt4Stats)`. -/
def optProgWithStats (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    Prog × Bool × TruncSt4Stats :=
  if !P.wf || !P.closed || P.fns.size == 0 || 2 ^ 32 ≤ optTotalCodeLen P then
    (P, true, {})
  else
    let (P', certs, stats) := optProgWithCerts P truncSt4 protFn
    if checkProgOpt P P' certs then (P', true, stats) else (P, false, {})

/-- Top-level verified unified mid-tier optimizer on `RB64.Prog` (`FuseCore ≫ CleanJmp ≫ FuseAmode`
+ optional `FUSEAMODE-TRUNC-ST4`), validated in one pass by `RB64.checkProgOpt`. -/
def optProg (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) : Prog :=
  if !P.wf || !P.closed || P.fns.size == 0 || 2 ^ 32 ≤ optTotalCodeLen P then P
  else
    let (P', certs, _) := optProgWithCerts P truncSt4 protFn
    if checkProgOpt P P' certs then P' else P

/-! ## 2. Certified LPT-Parallel Driver (`optProgPar`) -/

/-- Greedy Longest-Processing-Time-first bucket scheduler over scalar function costs. -/
def lptAssignOpt (costs : Array Nat) (numBuckets : Nat) : Array (Array Nat) := Id.run do
  let k := max 1 numBuckets
  let n := costs.size
  let idxs := (Array.range n).qsort fun i j =>
    let ci := costs.getD i 0
    let cj := costs.getD j 0
    if ci != cj then ci > cj else i < j
  let mut bCosts := Array.replicate k 0
  let mut buckets : Array (Array Nat) := Array.replicate k #[]
  for idx in idxs do
    let mut best := 0
    let mut bestC := bCosts.getD 0 0
    for b in [1:k] do
      let c := bCosts.getD b 0
      if c < bestC then
        best := b
        bestC := c
    buckets := buckets.modify best (·.push idx)
    bCosts := bCosts.setIfInBounds best (bestC + costs.getD idx 0)
  return buckets

/-- Input work item for `parEvalFinLptOpt` carrying `item = mkItem idx`. -/
structure ParFinInOpt {δ : Type} (n : Nat) (mkItem : Fin n → δ) where
  idx : Fin n
  item : δ
  hItem : item = mkItem idx

/-- Output work item for `parEvalFinLptOpt` carrying `val = g idx`. -/
structure ParFinDoneOpt {α : Type} (n : Nat) (g : Fin n → α) where
  idx : Fin n
  val : α
  hVal : val = g idx

/-- Certified LPT-balanced `Task.spawn` array evaluator returning
`{ arr // arr = Array.ofFn g }`. -/
def parEvalFinLptOpt {α δ : Type} (workers threshold : Nat)
    (costs : Array Nat) (n : Nat) (g : Fin n → α) (mkItem : Fin n → δ)
    (mkWorker : Unit → { f : δ → α // ∀ i : Fin n, f (mkItem i) = g i }) :
    { arr : Array α // arr = Array.ofFn g } :=
  if workers ≤ 1 || n < threshold then
    ⟨Array.ofFn g, rfl⟩
  else
    let buckets := lptAssignOpt costs workers
    let tasks := buckets.map fun (rawB : Array Nat) =>
      let b : Array (ParFinInOpt n mkItem) := rawB.filterMap fun i =>
        if h : i < n then
          let fi : Fin n := ⟨i, h⟩
          some ⟨fi, mkItem fi, rfl⟩
        else none
      Task.spawn fun () =>
        let wf := mkWorker ()
        b.map fun (p : ParFinInOpt n mkItem) =>
          (⟨p.1, wf.1 p.2, by rw [p.3, wf.2 p.1]⟩ : ParFinDoneOpt n g)
    let slots := Id.run do
      let mut out : Array (Option (ParFinDoneOpt n g)) := Array.replicate n none
      for t in tasks do
        for d in t.get do
          out := out.setIfInBounds d.idx.1 (some d)
      return out
    let arr : Array α := Array.ofFn fun i : Fin n =>
      match slots[i.1]? with
      | some (some d) => if d.idx = i then d.val else g i
      | _ => g i
    have hEq : arr = Array.ofFn g := by
      dsimp only [arr]
      congr 1
      funext i
      split
      · next d _ =>
        split
        · next hIdx => rw [d.hVal, hIdx]
        · rfl
      · rfl
    ⟨arr, hEq⟩

/-- Clone `FnInfo` scalars to avoid cross-core atomic refcount contention. -/
def cloneFnInfoOpt (fn : FnInfo) : FnInfo :=
  ⟨UInt32.ofNat fn.entry.toNat, UInt32.ofNat fn.codeLen.toNat,
   UInt16.ofNat fn.arity.toNat, UInt16.ofNat fn.retCount.toNat,
   UInt16.ofNat fn.numSlots.toNat⟩

theorem cloneFnInfoOpt_eq (fn : FnInfo) : cloneFnInfoOpt fn = fn := by
  cases fn; simp [cloneFnInfoOpt]

theorem map_cloneFnInfoOpt_eq (fns : Array FnInfo) : fns.map cloneFnInfoOpt = fns := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp [cloneFnInfoOpt_eq]

/-- Parallel Stage 1 (`fuseCoreFn0`) over `Fin P.fns.size`. -/
def optStage1Par (P : Prog) (costs : Array Nat) (rawSlices : Array (Array Instr))
    (hRaw : rawSlices.size = P.fns.size)
    (hSlice : ∀ i : Fin P.fns.size,
      rawSlices[i.1]'(Nat.lt_of_lt_of_eq i.2 hRaw.symm) = extractSlice P.code P.fns[i.1])
    (workers threshold : Nat) : Array (Array Instr × Array (Option Nat) × Bool) :=
  let mk1 : Fin P.fns.size → FnInfo × Array Instr := fun i =>
    (cloneFnInfoOpt P.fns[i.1], rawSlices[i.1]'(Nat.lt_of_lt_of_eq i.2 hRaw.symm))
  let w1 : Unit → { f : FnInfo × Array Instr → Array Instr × Array (Option Nat) × Bool //
      ∀ i : Fin P.fns.size, f (mk1 i) = optStage1Fn P i } := fun () =>
    let fnsL := P.fns.map cloneFnInfoOpt
    have hF : fnsL = P.fns := map_cloneFnInfoOpt_eq P.fns
    ⟨fun p => fuseCoreFn0 fnsL (cloneFnInfoOpt p.1) p.2,
     fun i => by simp [hF, mk1, optStage1Fn, hSlice i, cloneFnInfoOpt_eq]⟩
  (parEvalFinLptOpt workers threshold costs P.fns.size (optStage1Fn P) mk1 w1).1

/-- Parallel Stage 2 (`cleanFnSlice0Mapped`) over `Fin nFns`. -/
def optStage2Par (nFns : Nat) (costs : Array Nat) (fns1 : Array FnInfo)
    (slices1 : Array (Array Instr)) (truncSt4 : Bool) (workers threshold : Nat) :
    Array (Array Instr × Array (Option Nat)) :=
  let mk2 : Fin nFns → FnInfo × Array Instr := fun i =>
    (cloneFnInfoOpt (fns1.getD i.1 default), slices1.getD i.1 #[])
  let w2 : Unit → { f : FnInfo × Array Instr → Array Instr × Array (Option Nat) //
      ∀ i : Fin nFns, f (mk2 i) = optStage2Fn nFns fns1 slices1 truncSt4 i } := fun () =>
    let fnsL := fns1.map cloneFnInfoOpt
    have hF : fnsL = fns1 := map_cloneFnInfoOpt_eq fns1
    ⟨fun p => cleanFnSlice0Mapped fnsL (cloneFnInfoOpt p.1) p.2 truncSt4,
     fun i => by simp [hF, mk2, optStage2Fn, cloneFnInfoOpt_eq]⟩
  (parEvalFinLptOpt workers threshold costs nFns (optStage2Fn nFns fns1 slices1 truncSt4) mk2 w2).1

/-- Parallel Stage 3a (`foldAmodeSliceRaw`) over `Fin nFns`. -/
def optStage3aPar (nFns : Nat) (costs : Array Nat) (P2 : Prog)
    (slices2 : Array (Array Instr)) (prot joins2 : Array (Array Bool)) (wholeFn : Array Bool)
    (truncSt4 : Bool) (workers threshold : Nat) : Array (Array Instr × Bool × TruncSt4Stats) :=
  let mk3a : Fin nFns → FnInfo × Array Instr × Array Bool × Array Bool × Bool := fun i =>
    (cloneFnInfoOpt (P2.fns.getD i.1 default), slices2.getD i.1 #[],
     prot.getD i.1 #[], joins2.getD i.1 #[], wholeFn.getD i.1 false)
  let w3a : Unit → { f : FnInfo × Array Instr × Array Bool × Array Bool × Bool →
      Array Instr × Bool × TruncSt4Stats //
      ∀ i : Fin nFns, f (mk3a i) =
        optStage3aFn nFns P2 slices2 prot joins2 wholeFn truncSt4 i } :=
    fun () =>
      let fnsL := P2.fns.map cloneFnInfoOpt
      have hF : fnsL = P2.fns := map_cloneFnInfoOpt_eq P2.fns
      ⟨fun p =>
        let fn2 := cloneFnInfoOpt p.1
        let sl2 := p.2.1
        if p.2.2.2.2 then (sl2, false, {})
        else
          let sl2Glob := remapFnSlice sl2 0 fn2.entry.toNat
          let (foldedGlob, chg, st) :=
            foldAmodeSliceRaw fnsL fn2 sl2Glob p.2.2.1 truncSt4 p.2.2.2.1
          if chg then (remapFnSlice foldedGlob fn2.entry.toNat 0, true, st) else (sl2, false, {}),
       fun i => by simp [hF, mk3a, optStage3aFn, cloneFnInfoOpt_eq]⟩
  (parEvalFinLptOpt workers threshold costs nFns
    (optStage3aFn nFns P2 slices2 prot joins2 wholeFn truncSt4) mk3a w3a).1

/-- Parallel Stage 3b (`peepholeScalar` + `elimDeadSlice3Mapped`) over `Fin nFns`. -/
def optStage3bPar (nFns : Nat) (costs : Array Nat) (P2 : Prog)
    (slices3Fold : Array (Array Instr)) (prot joins2 : Array (Array Bool)) (wholeFn : Array Bool)
    (truncSt4 : Bool) (workers threshold : Nat) : Array (Array Instr × Array (Option Nat)) :=
  let mk3b : Fin nFns → FnInfo × Array Instr × Array Bool × Array Bool × Bool := fun i =>
    (cloneFnInfoOpt (P2.fns.getD i.1 default), slices3Fold.getD i.1 #[],
     prot.getD i.1 #[], joins2.getD i.1 #[], wholeFn.getD i.1 false)
  let w3b : Unit → { f : FnInfo × Array Instr × Array Bool × Array Bool × Bool →
      Array Instr × Array (Option Nat) //
      ∀ i : Fin nFns, f (mk3b i) =
        optStage3bFn nFns P2 slices3Fold prot joins2 wholeFn truncSt4 i } :=
    fun () =>
      let fnsL := P2.fns.map cloneFnInfoOpt
      have hF : fnsL = P2.fns := map_cloneFnInfoOpt_eq P2.fns
      ⟨fun p =>
        let fn2 := cloneFnInfoOpt p.1
        let sl := p.2.1
        if p.2.2.2.2 then (sl, idOptMap sl.size)
        else optStage3bBody fnsL fn2 sl p.2.2.1 p.2.2.2.1 truncSt4,
       fun i => by simp [hF, mk3b, optStage3bFn, cloneFnInfoOpt_eq]⟩
  (parEvalFinLptOpt workers threshold costs nFns
    (optStage3bFn nFns P2 slices3Fold prot joins2 wholeFn truncSt4) mk3b w3b).1

/-- Parallel Stage 4 (`buildFnOptCert`) over `Fin P.fns.size`. -/
def optStageCertPar (P : Prog) (costs : Array Nat) (rawSlices : Array (Array Instr))
    (hRaw : rawSlices.size = P.fns.size)
    (hSlice : ∀ i : Fin P.fns.size,
      rawSlices[i.1]'(Nat.lt_of_lt_of_eq i.2 hRaw.symm) = extractSlice P.code P.fns[i.1])
    (slices3 : Array (Array Instr)) (maps1 maps2 maps3 : Array (Array (Option Nat)))
    (truncSt4 : Bool) (workers threshold : Nat) : Array FnOptCert :=
  let mkCert : Fin P.fns.size → FnInfo × Array Instr × Array Instr × Array (Option Nat) := fun i =>
    let fn := P.fns[i.1]
    let src0 := rebaseSlice0 fn.entry.toNat fn.codeLen.toNat
      (rawSlices[i.1]'(Nat.lt_of_lt_of_eq i.2 hRaw.symm))
    let dst0 := slices3.getD i.1 #[]
    let fullMap := composeOptMap
      (composeOptMap (maps1.getD i.1 #[]) (maps2.getD i.1 #[]))
      (maps3.getD i.1 #[])
    (cloneFnInfoOpt fn, src0, dst0, fullMap)
  let wCert : Unit → { f : FnInfo × Array Instr × Array Instr × Array (Option Nat) → FnOptCert //
      ∀ i : Fin P.fns.size, f (mkCert i) =
        optStageCertFn P slices3 maps1 maps2 maps3 truncSt4 i } :=
    fun () =>
      let fnsL := P.fns.map cloneFnInfoOpt
      have hF : fnsL = P.fns := map_cloneFnInfoOpt_eq P.fns
      ⟨fun p => buildFnOptCert fnsL (cloneFnInfoOpt p.1) p.2.1 p.2.2.1 p.2.2.2 truncSt4,
       fun i => by simp [hF, mkCert, optStageCertFn, hSlice i, cloneFnInfoOpt_eq]⟩
  (parEvalFinLptOpt workers threshold costs P.fns.size
    (optStageCertFn P slices3 maps1 maps2 maps3 truncSt4) mkCert wCert).1

/-- Per-function parallel `optProg` returning bit-identical output to `optProg`
(`optProgPar_eq` proved in `RB64.BlockOptLemmas`). -/
def optProgPar (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    (workers : Nat := 24) (threshold : Nat := 16) : Prog :=
  if !P.wf || !P.closed || P.fns.size == 0 || 2 ^ 32 ≤ optTotalCodeLen P then P
  else if workers ≤ 1 || P.fns.size < threshold then optProg P truncSt4 protFn
  else
    let nFns := P.fns.size
    let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
    let rawSlices := P.fns.map (extractSlice P.code)
    have hRaw : rawSlices.size = nFns := Array.size_map
    have hSlice : ∀ i : Fin nFns,
        rawSlices[i.1]'(Nat.lt_of_lt_of_eq i.2 hRaw.symm) = extractSlice P.code P.fns[i.1] :=
      fun i => by simp [rawSlices]
    let stage1 := optStage1Par P costs rawSlices hRaw hSlice workers threshold
    let (slices1, maps1, fns1) := optStage1Finish P stage1
    let stage2 := optStage2Par nFns costs fns1 slices1 truncSt4 workers threshold
    let (P2, slices2, maps2) := optStage2Finish P slices1 fns1 stage2
    let joins2 := computeStage2Joins P slices2 maps1 maps2 truncSt4
    let (prot, wholeFn) := protFn P2
    let stage3Fold :=
      optStage3aPar nFns costs P2 slices2 prot joins2 wholeFn truncSt4 workers threshold
    let slices3Fold := stage3Fold.map (·.1)
    let stage3Elim :=
      optStage3bPar nFns costs P2 slices3Fold prot joins2 wholeFn truncSt4 workers threshold
    let slices3 := stage3Elim.map (·.1)
    let maps3 := stage3Elim.map (·.2)
    let P3 := Prog.copyStackMeta P (packSlicesZero P.fnNames P2.fns slices3 P.callTables)
    let certs := optStageCertPar P costs rawSlices hRaw hSlice slices3 maps1 maps2 maps3
      truncSt4 workers threshold
    if checkProgOpt P P3 certs then P3 else P

end LeanQbe.T.FastInterp.RB64
