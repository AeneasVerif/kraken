module

public import LeanQbe.T.FastInterp.IrPrepass
public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.SlotAlloc
public import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.CodeAtLemmas

/-!
# FastInterp Parallel Compilation and Optimization (`LeanQbe.T.FastInterp.ParallelCompile`)

Deterministic `Task.spawn`-parallel wrappers for per-function FastInterp compilation passes:
* `fiPrepassNoInlPar` / `fiPrepassPar`: parallel `fiPrepassFn` over `Module.fns`;
* `compilePar`: two-pass parallel `reifyCheckFnErr` + `size` prefix-sum + parallel
  `compileTFlatStep` (`1x reifyFunc` per fn, verified via `CodeLemmas.emit_length`);
* `slotAllocPar`: LPT-scheduled parallel `computeLiveHints` + `checkFnLive` + `chooseSlotFn`;
* `fusePar`: LPT-scheduled parallel `computeLiveHints` + `checkFnLive` + `scanSlice` +
  `verifyScan`.

Each wrapper embeds subtype witnesses (`{ v // v = spec i }`) inside `Task` results so the main
thread reconstructs the exact sequential output (`_eq` theorems proved with zero extra axioms,
`≤ std3`, `0` `unsafe`), reusing 100% of existing `Verified6` soundness theorems unchanged while
isolating per-worker `FnInfo` tables and instruction slices to avoid cross-core atomic refcount
contention.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

universe u v

/-- Minimum function count required before spawning parallel worker tasks. -/
@[expose] public def defaultParThreshold : Nat := 16

/-- Default worker task bucket count for `Task.spawn` parallel passes. -/
@[expose] public def defaultParWorkers : Nat := 24

/-! ## Certified Parallel Bucket Combinators -/

/-- Element of `xs` paired with its index and membership witness for parallel list mapping. -/
public structure ParListItem {α : Type u} (xs : List α) where
  idx : Nat
  elem : α
  hMem : xs[idx]? = some elem

/-- Worker output element for `parMapListCore` carrying `xs[idx]?.map g = some out`. -/
public structure ParListDone {α : Type u} {β : Type v} (xs : List α) (g : α → β) where
  idx : Nat
  out : β
  hOut : xs[idx]?.map g = some out

public theorem drop_head_eq_getElem? {α : Type u} (xs : List α) (k : Nat) (y : α)
    (ys : List α) (h : xs.drop k = y :: ys) : xs[k]? = some y := by
  have h0 : (xs.drop k)[0]? = some y := by rw [h]; rfl
  simpa [List.getElem?_drop] using h0

public theorem drop_tail_step {α : Type u} (xs : List α) (k : Nat) (y : α) (ys : List α)
    (h : xs.drop k = y :: ys) : xs.drop (k + 1) = ys := by
  have h1 : (xs.drop k).tail = ys := by rw [h]; rfl
  simpa [List.tail_drop] using h1

@[expose] public def groupListStridedAux {α : Type u} (xs : List α) (kBucket : Nat)
    (hk : 0 < kBucket) : (k : Nat) → (ys : List α) → xs.drop k = ys →
    Array (Array (ParListItem xs)) → Array (Array (ParListItem xs))
  | _, [], _, buckets => buckets
  | k, y :: ys, hDrop, buckets =>
    let b := k % kBucket
    let hGet : xs[k]? = some y := drop_head_eq_getElem? xs k y ys hDrop
    let item : ParListItem xs := ⟨k, y, hGet⟩
    let buckets' := buckets.modify b (·.push item)
    groupListStridedAux xs kBucket hk (k + 1) ys (drop_tail_step xs k y ys hDrop) buckets'

@[expose] public def rebuildMappedList {α : Type u} {β : Type v} (xs : List α) (g : α → β)
    (slots : Array (Option (ParListDone xs g))) :
    (i : Nat) → (hi : i ≤ xs.length) → (acc : List β) → acc = (xs.drop i).map g →
    { ys : List β // ys = xs.map g }
  | 0, _, acc, hAcc => ⟨acc, by simpa using hAcc⟩
  | i + 1, hi, acc, hAcc =>
    let hLt : i < xs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi
    let x := xs[i]'hLt
    let outVal : β :=
      match slots[i]? with
      | some (some d) => if d.idx = i then d.out else g x
      | _ => g x
    have hOutVal : outVal = g x := by
      dsimp only [outVal]
      split
      · next d _ =>
        split
        · next hIdx =>
          have hSome : xs[i]?.map g = some d.out := hIdx ▸ d.hOut
          have hGet : xs[i]? = some x := List.getElem?_eq_getElem hLt
          rw [hGet, Option.map_some] at hSome
          exact (Option.some.inj hSome).symm
        · rfl
      · rfl
    have hCons : outVal :: acc = (xs.drop i).map g := by
      rw [hOutVal, hAcc, ← List.map_cons, List.getElem_cons_drop hLt]
    rebuildMappedList xs g slots i (Nat.le_of_lt hLt) (outVal :: acc) hCons

/-- Map `g` over `xs` across `workers` strided `Task.spawn` buckets, returning
`{ ys // ys = xs.map g }` with zero axioms beyond standard Lean foundations. -/
@[expose] public def parMapListCore {α : Type u} {β : Type v}
    (workers threshold : Nat) (g : α → β)
    (mkWorker : Unit → { f : α → β // ∀ a, f a = g a }) (xs : List α) :
    { ys : List β // ys = xs.map g } :=
  if workers ≤ 1 || xs.length < threshold then
    ⟨xs.map g, rfl⟩
  else
    let hk : 0 < max 1 workers := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 workers)
    let buckets :=
      groupListStridedAux xs (max 1 workers) hk 0 xs rfl (Array.replicate (max 1 workers) #[])
    let tasks := buckets.map fun (b : Array (ParListItem xs)) =>
      Task.spawn (fun () =>
        let wf := mkWorker ()
        b.map fun (item : ParListItem xs) =>
          let v := wf.1 item.elem
          (⟨item.idx, v, by
            rw [item.hMem, Option.map_some]
            exact congrArg some (wf.2 item.elem).symm⟩ : ParListDone xs g))
    let slots := Id.run do
      let mut out : Array (Option (ParListDone xs g)) := Array.replicate xs.length none
      for t in tasks do
        for d in t.get do
          out := out.setIfInBounds d.idx (some d)
      return out
    rebuildMappedList xs g slots xs.length (Nat.le_refl _) [] (by simp)

/-- Greedy Longest-Processing-Time-first bucket scheduler over scalar function costs. -/
@[expose] public def lptAssign (costs : Array Nat) (numBuckets : Nat) : Array (Array Nat) :=
    Id.run do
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

/-- Input bucket item for `parEvalFinLptCore` carrying `item = mkItem idx`. -/
public structure ParFinIn {δ : Type} (n : Nat) (mkItem : Fin n → δ) where
  idx : Fin n
  item : δ
  hItem : item = mkItem idx

/-- Worker output element for `parEvalFinLptCore` carrying `val = g idx`. -/
public structure ParFinDone {α : Type} (n : Nat) (g : Fin n → α) where
  idx : Fin n
  val : α
  hVal : val = g idx

/-- Evaluate `g : Fin n → α` across LPT-balanced `Task.spawn` buckets using `mkItem` and per-task
isolated state initialized by `mkWorker`. -/
@[expose] public def parEvalFinLptCore {α δ : Type} (workers threshold : Nat)
    (costs : Array Nat) (n : Nat) (g : Fin n → α) (mkItem : Fin n → δ)
    (mkWorker : Unit → { f : δ → α // ∀ i : Fin n, f (mkItem i) = g i }) :
    { arr : Array α // arr = Array.ofFn g } :=
  if workers ≤ 1 || n < threshold then
    ⟨Array.ofFn g, rfl⟩
  else
    let buckets := lptAssign costs workers
    let tasks := buckets.map fun (rawB : Array Nat) =>
      let b : Array (ParFinIn n mkItem) := rawB.filterMap fun i =>
        if h : i < n then
          let fi : Fin n := ⟨i, h⟩
          some ⟨fi, mkItem fi, rfl⟩
        else none
      Task.spawn (fun () =>
        let wf := mkWorker ()
        b.map fun (p : ParFinIn n mkItem) =>
          (⟨p.1, wf.1 p.2, by rw [p.3, wf.2 p.1]⟩ : ParFinDone n g))
    let slots := Id.run do
      let mut out : Array (Option (ParFinDone n g)) := Array.replicate n none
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
        · next h => exact h ▸ d.hVal
        · rfl
      · rfl
    ⟨arr, hEq⟩

/-! ## Parallel `IrPrepass` -/

/-- Parallel variant of `fiPrepassNoInl` mapping `fiPrepassFn` across `M.fns`. -/
@[expose] public def fiPrepassNoInlPar (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Module :=
  let res :=
    parMapListCore workers threshold fiPrepassFn (fun () => ⟨fiPrepassFn, fun _ => rfl⟩) M.fns
  { M with fns := res.1 }

/-- `fiPrepassNoInlPar` produces a `Module` equal to `fiPrepassNoInl M`. -/
public theorem fiPrepassNoInlPar_eq (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    fiPrepassNoInlPar M workers threshold = fiPrepassNoInl M := by
  dsimp only [fiPrepassNoInlPar, fiPrepassNoInl, Module.mapFns]
  have h := (parMapListCore workers threshold fiPrepassFn
    (fun () => ⟨fiPrepassFn, fun _ => rfl⟩) M.fns).2
  rw [h]

/-- Parallel variant of `fiPrepass`: runs `M.inlinePlan plan` sequentially, then maps
`fiPrepassFn` in parallel across the resulting function list. -/
@[expose] public def fiPrepassPar (plan : InlPlan) (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Module :=
  fiPrepassNoInlPar (M.inlinePlan plan) workers threshold

/-- `fiPrepassPar` produces the exact same `Module` as `fiPrepass plan M`. -/
public theorem fiPrepassPar_eq (plan : InlPlan) (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    fiPrepassPar plan M workers threshold = fiPrepass plan M := by
  dsimp only [fiPrepassPar, fiPrepass]
  exact fiPrepassNoInlPar_eq (M.inlinePlan plan) workers threshold

/-! ## Parallel `FastInterp.compile` -/

@[expose] public def cloneTy : Ty → Ty
  | .bool => .bool
  | .bits n => .bits (n + 0)
  | t => t

public theorem cloneTy_eq (t : Ty) : cloneTy t = t := by
  cases t <;> rfl

@[expose] public def cloneTyList : List Ty → List Ty
  | [] => []
  | t :: ts => cloneTy t :: cloneTyList ts

public theorem cloneTyList_eq (ts : List Ty) : cloneTyList ts = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [cloneTyList, cloneTy_eq, ih]

@[expose] public def cloneSig (s : SigEntry) : SigEntry :=
  (s.1, cloneTyList s.2.1, cloneTyList s.2.2)

public theorem cloneSig_eq (s : SigEntry) : cloneSig s = s := by
  rcases s with ⟨nm, as, rs⟩
  simp [cloneSig, cloneTyList_eq]

public theorem map_cloneSig_eq (sigs : List SigEntry) :
    sigs.map cloneSig = sigs := by
  induction sigs with
  | nil => rfl
  | cons s ss ih => simp [cloneSig_eq, ih]

@[expose] public def cloneFnEntry (e : FnEntry) : FnEntry :=
  (e.1, e.2.1 + 0, cloneTyList e.2.2.1, cloneTyList e.2.2.2)

public theorem cloneFnEntry_eq (e : FnEntry) : cloneFnEntry e = e := by
  rcases e with ⟨nm, idx, as, rs⟩
  simp [cloneFnEntry, cloneTyList_eq]

public theorem map_cloneFnEntry_eq (ft : List FnEntry) :
    ft.map cloneFnEntry = ft := by
  induction ft with
  | nil => rfl
  | cons e es ih => simp [cloneFnEntry_eq, ih]

@[expose] public def cloneFnMetaElem (p : Nat × Nat) : Nat × Nat :=
  (p.1 + 0, p.2 + 0)

public theorem cloneFnMetaElem_eq (p : Nat × Nat) : cloneFnMetaElem p = p := by
  rcases p with ⟨a, r⟩
  rfl

public theorem map_cloneFnMetaElem_eq (fm : Array (Nat × Nat)) :
    fm.map cloneFnMetaElem = fm := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp [cloneFnMetaElem_eq]

@[expose] public def cloneSymList : List Sym → List Sym
  | [] => []
  | s :: ss => s :: cloneSymList ss

public theorem cloneSymList_eq (ss : List Sym) : cloneSymList ss = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [cloneSymList, ih]

@[expose] public def cloneCallTableKey (k : CallTableKey) : CallTableKey :=
  (⟨k.1.name, cloneSymList k.1.targets⟩, cloneTyList k.2.1, cloneTyList k.2.2)

public theorem cloneCallTableKey_eq (k : CallTableKey) : cloneCallTableKey k = k := by
  rcases k with ⟨⟨nm, tgts⟩, as, rs⟩
  simp [cloneCallTableKey, cloneSymList_eq, cloneTyList_eq]

public theorem map_cloneCallTableKey_eq (ct : List CallTableKey) :
    ct.map cloneCallTableKey = ct := by
  induction ct with
  | nil => rfl
  | cons k ks ih => simp [cloneCallTableKey_eq, ih]

@[expose] public def checkAndSizeFn (sigs : List SigEntry) (fn : Fn) :
    Except CompileError (TFlatFn × Nat) :=
  match reifyCheckFnErr sigs fn with
  | .error e => .error e
  | .ok ff => .ok (ff, size { depth := ff.as.length, lbls := [] } ff.body)

@[expose] public def emitAtTFlatFn (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (ctTable : List CallTableKey := []) (p : TFlatFn × Nat) :
    Except CompileError (Array Instr × FnInfo × String) :=
  compileTFlatStep fnTable fnMeta p.2 p.1 ctTable

@[expose] public def checkPass1Seq :
    List (Except CompileError (TFlatFn × Nat)) → Nat →
    Except CompileError (List TFlatFn × List (TFlatFn × Nat) × Nat)
  | [], cur => .ok ([], [], cur)
  | res :: ress, cur =>
    match res with
    | .error e => .error e
    | .ok (ff, sz) =>
      match checkPass1Seq ress (cur + sz) with
      | .error e => .error e
      | .ok (flatRest, entriesRest, tot) => .ok (ff :: flatRest, (ff, cur) :: entriesRest, tot)

@[expose] public def foldPass2Seq (callTables : Array (Array UInt32) := #[]) :
    List (Except CompileError (Array Instr × FnInfo × String)) →
    Array Instr → Array FnInfo → Array String → Except CompileError Prog
  | [], codeAcc, infoAcc, nameAcc =>
    if !(codeAcc.size < 2 ^ 32 && infoAcc.size < 2 ^ 32 && callTables.size < 2 ^ 32) then
      .error .codeOverflow
    else
      .ok { code := codeAcc, fns := infoAcc, fnNames := nameAcc, callTables := callTables }
  | res :: ress, codeAcc, infoAcc, nameAcc =>
    match res with
    | .error e => .error e
    | .ok (codeArr, info, nm) =>
      foldPass2Seq callTables ress (codeAcc ++ codeArr) (infoAcc.push info) (nameAcc.push nm)

@[expose] public def mkPass1Worker (sigs : List SigEntry) (_ : Unit) :
    { f : Fn → Except CompileError (TFlatFn × Nat) // ∀ a, f a = checkAndSizeFn sigs a } :=
  let sigsL := sigs.map cloneSig
  have hs : sigsL = sigs := map_cloneSig_eq sigs
  ⟨checkAndSizeFn sigsL, fun a => by rw [hs]⟩

@[expose] public def mkPass2Worker (fnTable : List FnEntry) (fnMeta : Array (Nat × Nat))
    (ctTable : List CallTableKey := []) (_ : Unit) :
    { f : TFlatFn × Nat → Except CompileError (Array Instr × FnInfo × String) //
      ∀ a, f a = emitAtTFlatFn fnTable fnMeta ctTable a } :=
  let ftL := fnTable.map cloneFnEntry
  let fmL := fnMeta.map cloneFnMetaElem
  let ctL := ctTable.map cloneCallTableKey
  have hft : ftL = fnTable := map_cloneFnEntry_eq fnTable
  have hfm : fmL = fnMeta := map_cloneFnMetaElem_eq fnMeta
  have hct : ctL = ctTable := map_cloneCallTableKey_eq ctTable
  ⟨emitAtTFlatFn ftL fmL ctL, fun a => by rw [hft, hfm, hct]⟩

/-- Parallel two-pass compiler matching `FastInterp.compile M` (`1x reifyFunc` per function):
1. Reifies, validates, and computes function code sizes in parallel (`Task.spawn`), then scans
   errors in function order and computes exact `entry` offsets via prefix sum;
2. Emits function bytecode from the pre-reified `TFlatFn`s with true `entry` offsets and computes
   `numSlots` in parallel, then assembles `Prog` sequentially. -/
@[expose] public def compilePar (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    Except CompileError Prog :=
  if !M.externs.isEmpty then
    .error (.hasExterns (M.externs.map (·.name)))
  else if !M.checkNamesNodup then
    .error .duplicateFnNames
  else if workers ≤ 1 || M.fns.length < threshold then
    FastInterp.compile M
  else
    let sigs := M.fns.map Fn.sig
    let pass1 := parMapListCore workers threshold (checkAndSizeFn sigs) (mkPass1Worker sigs) M.fns
    match checkPass1Seq pass1.1 0 with
    | .error e => .error e
    | .ok (flatFns, fnEntries, totCode) =>
      let fnTable := flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
      let fnMeta := (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray
      let ctKeys := collectFnsCallTables flatFns
      let callTables := resolveCallTables fnTable ctKeys
      let pass2 := parMapListCore workers threshold (emitAtTFlatFn fnTable fnMeta ctKeys)
        (mkPass2Worker fnTable fnMeta ctKeys) fnEntries
      foldPass2Seq callTables pass2.1 (Array.mkEmpty totCode)
        (Array.mkEmpty M.fns.length) (Array.mkEmpty M.fns.length)

private theorem checkPass1Seq_err (sigs : List SigEntry) :
    ∀ (fns : List Fn) (cur : Nat) (e : CompileError),
      checkPass1Seq (fns.map (checkAndSizeFn sigs)) cur = .error e →
      reifyCheckFns sigs fns = .error e := by
  intro fns
  induction fns with
  | nil =>
    intro cur e h
    simp [checkPass1Seq] at h
  | cons fn rest ih =>
    intro cur e h
    dsimp only [reifyCheckFns]
    simp only [List.map_cons, checkPass1Seq, checkAndSizeFn] at h
    cases hchk : reifyCheckFnErr sigs fn with
    | error e' =>
      simp only [hchk] at h ⊢
      exact congrArg Except.error (Except.error.inj h)
    | ok ff =>
      simp only [hchk] at h ⊢
      cases h1 : checkPass1Seq (rest.map (checkAndSizeFn sigs))
          (cur + size { depth := ff.as.length, lbls := [] } ff.body) with
      | error e'' =>
        simp only [h1] at h
        rw [ih _ _ h1]
        exact congrArg Except.error (Except.error.inj h)
      | ok p1 =>
        simp only [h1] at h
        contradiction

private theorem checkPass1Seq_ok (sigs : List SigEntry) :
    ∀ (fns : List Fn) (cur : Nat) (flatFns : List TFlatFn)
      (fnEntries : List (TFlatFn × Nat)) (tot : Nat),
      checkPass1Seq (fns.map (checkAndSizeFn sigs)) cur = .ok (flatFns, fnEntries, tot) →
      reifyCheckFns sigs fns = .ok flatFns ∧
        ∀ fnTable fnMeta ctTable callTables codeAcc infoAcc nameAcc, codeAcc.size = cur →
          foldPass2Seq callTables (fnEntries.map (emitAtTFlatFn fnTable fnMeta ctTable))
              codeAcc infoAcc nameAcc =
            compileTFlatFnsLoop fnTable fnMeta ctTable callTables flatFns
              codeAcc infoAcc nameAcc := by
  intro fns
  induction fns with
  | nil =>
    intro cur flatFns fnEntries tot h
    simp only [List.map_nil, checkPass1Seq] at h
    obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj h
    constructor
    · rfl
    · intro fnTable fnMeta ctTable callTables codeAcc infoAcc nameAcc _
      simp only [List.map_nil, foldPass2Seq, compileTFlatFnsLoop]
  | cons fn rest ih =>
    intro cur flatFns fnEntries tot h
    dsimp only [reifyCheckFns]
    simp only [List.map_cons, checkPass1Seq, checkAndSizeFn] at h
    cases hchk : reifyCheckFnErr sigs fn with
    | error e' =>
      simp only [hchk] at h
      contradiction
    | ok ff =>
      simp only [hchk] at h
      cases h1 : checkPass1Seq (rest.map (checkAndSizeFn sigs))
          (cur + size { depth := ff.as.length, lbls := [] } ff.body) with
      | error e' =>
        simp only [h1] at h
        contradiction
      | ok p1 =>
        rcases p1 with ⟨flatRest, restEntries, tot1⟩
        simp only [h1] at h
        obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj h
        obtain ⟨hReifyRest, hLoopRest⟩ := ih _ _ _ _ h1
        constructor
        · rw [hReifyRest]
        · intro fnTable fnMeta ctTable callTables codeAcc infoAcc nameAcc hSzAcc
          simp only [List.map_cons, foldPass2Seq, emitAtTFlatFn, compileTFlatFnsLoop]
          have hCur : cur = codeAcc.size := hSzAcc.symm
          rw [← hCur]
          cases hStep : compileTFlatStep fnTable fnMeta cur ff ctTable with
          | error e => rfl
          | ok res =>
            rcases res with ⟨codeArr, info, nm⟩
            dsimp only [compileTFlatStep] at hStep
            split at hStep; · cases hStep
            split at hStep; · cases hStep
            obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj hStep
            have hNewSz : (codeAcc ++ (emit cur
                { depth := ff.as.length, lbls := [], fnTable := fnTable,
                  ctTable := ctTable } ff.body).toArray).size =
                cur + size { depth := ff.as.length, lbls := [] } ff.body := by
              rw [Array.size_append, hSzAcc, List.size_toArray]
              exact congrArg (cur + ·) (emit_length cur _ ff.body)
            exact hLoopRest fnTable fnMeta ctTable callTables _ _ _ hNewSz

private theorem array_mkEmpty_eq_empty {α : Type} (n : Nat) :
    (Array.mkEmpty n : Array α) = #[] := by
  apply Array.ext'
  rfl

/-- `compilePar` produces the exact same `Except CompileError Prog` as `FastInterp.compile M`. -/
public theorem compilePar_eq (M : Module)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    compilePar M workers threshold = FastInterp.compile M := by
  dsimp only [compilePar]
  by_cases hext : !M.externs.isEmpty
  · simp only [hext, ↓reduceIte, FastInterp.compile]
  · simp only [hext, Bool.false_eq_true, ↓reduceIte]
    by_cases hdup : !M.checkNamesNodup
    · simp only [hdup, ↓reduceIte, FastInterp.compile, hext, Bool.false_eq_true]
    · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
      by_cases hsmall : workers ≤ 1 || M.fns.length < threshold
      · simp [hsmall, FastInterp.compile, hext, hdup]
      · simp only [hsmall, Bool.false_eq_true, ↓reduceIte, FastInterp.compile, hext, hdup]
        have hp1 : (parMapListCore workers threshold (checkAndSizeFn (M.fns.map Fn.sig))
            (mkPass1Worker (M.fns.map Fn.sig)) M.fns).1 =
            M.fns.map (checkAndSizeFn (M.fns.map Fn.sig)) :=
          (parMapListCore workers threshold _ _ M.fns).2
        rw [hp1]
        cases h1 : checkPass1Seq (M.fns.map (checkAndSizeFn (M.fns.map Fn.sig))) 0 with
        | error e =>
          have herr := checkPass1Seq_err (M.fns.map Fn.sig) M.fns 0 e h1
          rw [herr]
        | ok p1 =>
          rcases p1 with ⟨flatFns, fnEntries, totCode⟩
          obtain ⟨hReifyOk, hLoop⟩ := checkPass1Seq_ok (M.fns.map Fn.sig)
            M.fns 0 flatFns fnEntries totCode h1
          let fnTable := flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
          let fnMeta := (flatFns.map fun fn => (fn.as.length, fn.rs.length)).toArray
          let ctKeys := collectFnsCallTables flatFns
          let callTables := resolveCallTables fnTable ctKeys
          have hp2 : (parMapListCore workers threshold (emitAtTFlatFn fnTable fnMeta ctKeys)
              (mkPass2Worker fnTable fnMeta ctKeys) fnEntries).1 =
              fnEntries.map (emitAtTFlatFn fnTable fnMeta ctKeys) :=
            (parMapListCore workers threshold _ _ fnEntries).2
          rw [hReifyOk]
          dsimp only
          rw [hp2, array_mkEmpty_eq_empty, array_mkEmpty_eq_empty, array_mkEmpty_eq_empty]
          exact hLoop fnTable fnMeta ctKeys callTables #[] #[] #[] rfl

/-! ## Parallel `FastInterp.slotAlloc` and `FastInterp.fuse` -/

@[expose] public def cloneFnInfo (fn : FnInfo) : FnInfo :=
  ⟨UInt32.ofNat fn.entry.toNat, UInt32.ofNat fn.codeLen.toNat,
   UInt16.ofNat fn.arity.toNat, UInt16.ofNat fn.retCount.toNat,
   UInt16.ofNat fn.numSlots.toNat⟩

public theorem cloneFnInfo_eq (fn : FnInfo) : cloneFnInfo fn = fn := by
  cases fn
  simp [cloneFnInfo]

public theorem map_cloneFnInfo_eq (fns : Array FnInfo) :
    fns.map cloneFnInfo = fns := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp [cloneFnInfo_eq]

/-- Per-function worker work item carrying a cloned `FnInfo` and disjoint instruction slice. -/
public structure ParFnItem where
  fn : FnInfo
  slice : Array Instr

@[expose] public def slotFnStep (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Option (FnSlotBuild × Bool) :=
  let liveIn := computeLiveHints fns fn slice
  if !(checkFnLive fns fn slice liveIn) then
    none
  else
    match chooseSlotFn fns fn slice liveIn with
    | none => none
    | some (out, chg) => some (⟨fn, out.newNumSlots, out.pre, out.pcMap⟩, chg)

@[expose] public def slotAllocWorker (fns : Array FnInfo) (slices : Array (Array Instr))
    (hSlices : slices.size = fns.size) (_ : Unit) :
    { f : ParFnItem → Option (FnSlotBuild × Bool) //
      ∀ i : Fin fns.size,
        f ⟨cloneFnInfo fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩ =
          slotFnStep fns fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)) } :=
  let fnsL := fns.map cloneFnInfo
  have hFns : fnsL = fns := map_cloneFnInfo_eq fns
  ⟨fun it => slotFnStep fnsL (cloneFnInfo it.fn) it.slice,
   fun i => by simp [hFns, cloneFnInfo_eq]⟩

@[expose] public def foldSlotBuilds (P : Prog) (res : Array (Option (FnSlotBuild × Bool)))
    (hRes : res.size = P.fns.size) :
    (i : Nat) → Array FnSlotBuild → Nat → Bool → Option (Array FnSlotBuild × Nat)
  | i, builds, tot, anyChg =>
    if h : i < P.fns.size then
      match res[i]'(Nat.lt_of_lt_of_eq h hRes.symm) with
      | none => none
      | some (b, chg) =>
        foldSlotBuilds P res hRes (i + 1) (builds.push b) (tot + b.pre.size) (anyChg || chg)
    else if anyChg && tot < 2 ^ 32 then some (builds, tot) else none
  termination_by i => P.fns.size - i
  decreasing_by omega

private theorem foldSlotBuilds_eq_buildAllSlotFns (P : Prog)
    (res : Array (Option (FnSlotBuild × Bool))) (hRes : res.size = P.fns.size)
    (hSpec : ∀ (i : Nat) (hi : i < P.fns.size),
      res[i]'(Nat.lt_of_lt_of_eq hi hRes.symm) =
        slotFnStep P.fns P.fns[i] (extractSlice P.code P.fns[i])) :
    ∀ (i : Nat) (builds : Array FnSlotBuild) (tot : Nat) (anyChg : Bool),
      foldSlotBuilds P res hRes i builds tot anyChg =
        buildAllSlotFns P i builds tot anyChg := by
  intro i
  induction hInd : P.fns.size - i generalizing i with
  | zero =>
    intro builds tot anyChg
    have hGe : ¬ i < P.fns.size := by omega
    rw [foldSlotBuilds, buildAllSlotFns]
    simp only [hGe, ↓reduceDIte]
  | succ k ih =>
    intro builds tot anyChg
    by_cases hLt : i < P.fns.size
    · rw [foldSlotBuilds, buildAllSlotFns]
      simp only [hLt, ↓reduceDIte]
      rw [hSpec i hLt]
      dsimp only [slotFnStep]
      cases hLive : checkFnLive P.fns P.fns[i] (extractSlice P.code P.fns[i])
          (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hCh : chooseSlotFn P.fns P.fns[i] (extractSlice P.code P.fns[i])
            (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) with
        | none => rfl
        | some outChg =>
          rcases outChg with ⟨out, chg⟩
          exact ih (i + 1) (by omega) _ _ _
    · rw [foldSlotBuilds, buildAllSlotFns]
      simp only [hLt, ↓reduceDIte]

/-- Parallel `slotAlloc`: LPT-balances per-function live-range hinting, live verification, and
slot allocation across `workers` tasks with per-worker `FnInfo` tables and pre-sliced code arrays,
then emits bytecode sequentially with `emitAllSlotFns`. -/
@[expose] public def slotAllocPar (P : Prog)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else if workers ≤ 1 || P.fns.size < threshold then FastInterp.slotAlloc P
  else
    let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
    let slices := P.fns.map (extractSlice P.code)
    have hSlices : slices.size = P.fns.size := Array.size_map
    let g : Fin P.fns.size → Option (FnSlotBuild × Bool) := fun i =>
      slotFnStep P.fns P.fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm))
    let mkItem : Fin P.fns.size → ParFnItem := fun i =>
      ⟨cloneFnInfo P.fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩
    let res := parEvalFinLptCore workers threshold costs P.fns.size g mkItem
      (slotAllocWorker P.fns slices hSlices)
    have hSz : res.1.size = P.fns.size := by
      rw [res.2, Array.size_ofFn]
    match foldSlotBuilds P res.1 hSz 0 (Array.mkEmpty P.fns.size) 0 false with
    | none => P
    | some (builds, _) =>
      Prog.copyStackMeta P (emitAllSlotFns P.fnNames builds 0 0 #[] #[] P.callTables)

/-- `slotAllocPar` returns the exact bit-identical `Prog` as `FastInterp.slotAlloc P`. -/
public theorem slotAllocPar_eq (P : Prog)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    slotAllocPar P workers threshold = FastInterp.slotAlloc P := by
  dsimp only [slotAllocPar]
  split
  · next h => simp [FastInterp.slotAlloc, h]
  · next h =>
    split
    · rfl
    · simp only [FastInterp.slotAlloc, h, Bool.false_eq_true, ↓reduceIte]
      let slices := P.fns.map (extractSlice P.code)
      have hSlices : slices.size = P.fns.size := Array.size_map
      let g : Fin P.fns.size → Option (FnSlotBuild × Bool) := fun i =>
        slotFnStep P.fns P.fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm))
      let mkItem : Fin P.fns.size → ParFnItem := fun i =>
        ⟨cloneFnInfo P.fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩
      let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
      let res := parEvalFinLptCore workers threshold costs P.fns.size g mkItem
        (slotAllocWorker P.fns slices hSlices)
      have hRes : res.1.size = P.fns.size := by rw [res.2, Array.size_ofFn]
      have hSpec : ∀ (i : Nat) (hi : i < P.fns.size),
          res.1[i]'(Nat.lt_of_lt_of_eq hi hRes.symm) =
            slotFnStep P.fns P.fns[i] (extractSlice P.code P.fns[i]) := by
        intro i hi
        have hEq := res.2
        simp [hEq, g, slices]
      change (match foldSlotBuilds P res.1 hRes 0 (Array.mkEmpty P.fns.size) 0 false with
        | none => P
        | some (builds, _) =>
          Prog.copyStackMeta P (emitAllSlotFns P.fnNames builds 0 0 #[] #[] P.callTables)) =
        match buildAllSlotFns P 0 #[] 0 false with
        | none => P
        | some (builds, _) =>
          Prog.copyStackMeta P (emitAllSlotFns P.fnNames builds 0 0 #[] #[] P.callTables)
      rw [array_mkEmpty_eq_empty,
        foldSlotBuilds_eq_buildAllSlotFns P res.1 hRes hSpec 0 #[] 0 false]

@[expose] public def fuseFnStep (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Option (FnBuild × Bool) :=
  let liveIn := computeLiveHints fns fn slice
  if !(checkFnLive fns fn slice liveIn) then
    none
  else
    let targets := computeTargets fn.entry.toNat slice
    let fs := scanSlice targets slice liveIn fn.entry.toNat
    if !(verifyScan fns fn slice liveIn fs.pre fs.pcMap fs.bounds) then
      none
    else
      some (⟨fn, slice, liveIn, fs.pre, fs.pcMap, fs.bounds⟩, fs.didFuse)

@[expose] public def fuseWorker (fns : Array FnInfo) (slices : Array (Array Instr))
    (hSlices : slices.size = fns.size) (_ : Unit) :
    { f : ParFnItem → Option (FnBuild × Bool) //
      ∀ i : Fin fns.size,
        f ⟨cloneFnInfo fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩ =
          fuseFnStep fns fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)) } :=
  let fnsL := fns.map cloneFnInfo
  have hFns : fnsL = fns := map_cloneFnInfo_eq fns
  ⟨fun it => fuseFnStep fnsL (cloneFnInfo it.fn) it.slice,
   fun i => by simp [hFns, cloneFnInfo_eq]⟩

@[expose] public def foldFuseBuilds (P : Prog) (res : Array (Option (FnBuild × Bool)))
    (hRes : res.size = P.fns.size) :
    (i : Nat) → Array FnBuild → Nat → Bool → Option (Array FnBuild × Nat)
  | i, builds, tot, anyFused =>
    if h : i < P.fns.size then
      match res[i]'(Nat.lt_of_lt_of_eq h hRes.symm) with
      | none => none
      | some (b, fused) =>
        foldFuseBuilds P res hRes (i + 1) (builds.push b) (tot + b.pre.size) (anyFused || fused)
    else if anyFused && tot < 2 ^ 32 then some (builds, tot) else none
  termination_by i => P.fns.size - i
  decreasing_by omega

private theorem foldFuseBuilds_eq_buildAllFns (P : Prog)
    (res : Array (Option (FnBuild × Bool))) (hRes : res.size = P.fns.size)
    (hSpec : ∀ (i : Nat) (hi : i < P.fns.size),
      res[i]'(Nat.lt_of_lt_of_eq hi hRes.symm) =
        fuseFnStep P.fns P.fns[i] (extractSlice P.code P.fns[i])) :
    ∀ (i : Nat) (builds : Array FnBuild) (tot : Nat) (anyFused : Bool),
      foldFuseBuilds P res hRes i builds tot anyFused =
        buildAllFns P i builds tot anyFused := by
  intro i
  induction hInd : P.fns.size - i generalizing i with
  | zero =>
    intro builds tot anyFused
    have hGe : ¬ i < P.fns.size := by omega
    rw [foldFuseBuilds, buildAllFns]
    simp only [hGe, ↓reduceDIte]
  | succ k ih =>
    intro builds tot anyFused
    by_cases hLt : i < P.fns.size
    · rw [foldFuseBuilds, buildAllFns]
      simp only [hLt, ↓reduceDIte]
      rw [hSpec i hLt]
      dsimp only [fuseFnStep]
      cases hLive : checkFnLive P.fns P.fns[i] (extractSlice P.code P.fns[i])
          (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let targets := computeTargets P.fns[i].entry.toNat (extractSlice P.code P.fns[i])
        let fs := scanSlice targets (extractSlice P.code P.fns[i])
          (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) P.fns[i].entry.toNat
        cases hVer : verifyScan P.fns P.fns[i] (extractSlice P.code P.fns[i])
            (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]))
            fs.pre fs.pcMap fs.bounds with
        | false => simp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) (by omega) _ _ _
    · rw [foldFuseBuilds, buildAllFns]
      simp only [hLt, ↓reduceDIte]

/-- Parallel `fuse`: LPT-balances per-function live hinting, live checking, peephole fusion scan,
and scan verification across `workers` tasks, then emits fused code sequentially. -/
@[expose] public def fuseCorePar (P : Prog)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else if workers ≤ 1 || P.fns.size < threshold then fuseCore P
  else
    let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
    let slices := P.fns.map (extractSlice P.code)
    have hSlices : slices.size = P.fns.size := Array.size_map
    let g : Fin P.fns.size → Option (FnBuild × Bool) := fun i =>
      fuseFnStep P.fns P.fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm))
    let mkItem : Fin P.fns.size → ParFnItem := fun i =>
      ⟨cloneFnInfo P.fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩
    let res := parEvalFinLptCore workers threshold costs P.fns.size g mkItem
      (fuseWorker P.fns slices hSlices)
    have hSz : res.1.size = P.fns.size := by
      rw [res.2, Array.size_ofFn]
    match foldFuseBuilds P res.1 hSz 0 (Array.mkEmpty P.fns.size) 0 false with
    | none => P
    | some (builds, _) =>
      Prog.copyStackMeta P (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables)

/-- `fuseCorePar` returns the exact bit-identical `Prog` as `fuseCore P`. -/
public theorem fuseCorePar_eq (P : Prog)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    fuseCorePar P workers threshold = fuseCore P := by
  dsimp only [fuseCorePar]
  split
  · next h => simp [fuseCore, h]
  · next h =>
    split
    · rfl
    · simp only [fuseCore, h, Bool.false_eq_true, ↓reduceIte]
      let slices := P.fns.map (extractSlice P.code)
      have hSlices : slices.size = P.fns.size := Array.size_map
      let g : Fin P.fns.size → Option (FnBuild × Bool) := fun i =>
        fuseFnStep P.fns P.fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm))
      let mkItem : Fin P.fns.size → ParFnItem := fun i =>
        ⟨cloneFnInfo P.fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩
      let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
      let res := parEvalFinLptCore workers threshold costs P.fns.size g mkItem
        (fuseWorker P.fns slices hSlices)
      have hRes : res.1.size = P.fns.size := by rw [res.2, Array.size_ofFn]
      have hSpec : ∀ (i : Nat) (hi : i < P.fns.size),
          res.1[i]'(Nat.lt_of_lt_of_eq hi hRes.symm) =
            fuseFnStep P.fns P.fns[i] (extractSlice P.code P.fns[i]) := by
        intro i hi
        have hEq := res.2
        simp [hEq, g, slices]
      change (match foldFuseBuilds P res.1 hRes 0 (Array.mkEmpty P.fns.size) 0 false with
        | none => P
        | some (builds, _) =>
          Prog.copyStackMeta P (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables)) =
        match buildAllFns P 0 #[] 0 false with
        | none => P
        | some (builds, _) =>
          Prog.copyStackMeta P (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables)
      rw [array_mkEmpty_eq_empty, foldFuseBuilds_eq_buildAllFns P res.1 hRes hSpec 0 #[] 0 false]

@[expose] public def cleanJmpWorker (fns : Array FnInfo) (slices : Array (Array Instr))
    (hSlices : slices.size = fns.size) (_ : Unit) :
    { f : ParFnItem → Array Instr //
      ∀ i : Fin fns.size,
        f ⟨cloneFnInfo fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩ =
          cleanFnSlice0 fns fns[i.1]
            (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)) } :=
  let fnsL := fns.map cloneFnInfo
  have hFns : fnsL = fns := map_cloneFnInfo_eq fns
  ⟨fun it => cleanFnSlice0 fnsL (cloneFnInfo it.fn) it.slice,
   fun i => by simp [hFns, cloneFnInfo_eq]⟩

@[expose] public def cleanProgJmpsPar (P : Prog)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 || 2 ^ 32 ≤ totalCodeLen P then P
  else if workers ≤ 1 || P.fns.size < threshold then cleanProgJmps P
  else
    let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
    let slices := P.fns.map (extractSlice P.code)
    have hSlices : slices.size = P.fns.size := Array.size_map
    let g : Fin P.fns.size → Array Instr := fun i =>
      cleanFnSlice0 P.fns P.fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm))
    let mkItem : Fin P.fns.size → ParFnItem := fun i =>
      ⟨cloneFnInfo P.fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩
    let res := parEvalFinLptCore workers threshold costs P.fns.size g mkItem
      (cleanJmpWorker P.fns slices hSlices)
    let out := packSlicesFor P res.1
    if out.wf && progClosed out then out else P

/-- `cleanProgJmpsPar` returns the exact bit-identical `Prog` as `cleanProgJmps P`. -/
public theorem cleanProgJmpsPar_eq (P : Prog)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    cleanProgJmpsPar P workers threshold = cleanProgJmps P := by
  dsimp only [cleanProgJmpsPar]
  split
  · next h => simp [cleanProgJmps, h]
  · next h =>
    split
    · rfl
    · simp only [cleanProgJmps, h, Bool.false_eq_true, ↓reduceIte]
      let slices := P.fns.map (extractSlice P.code)
      have hSlices : slices.size = P.fns.size := Array.size_map
      let g : Fin P.fns.size → Array Instr := fun i =>
        cleanFnSlice0 P.fns P.fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm))
      let mkItem : Fin P.fns.size → ParFnItem := fun i =>
        ⟨cloneFnInfo P.fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩
      let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
      let res := parEvalFinLptCore workers threshold costs P.fns.size g mkItem
        (cleanJmpWorker P.fns slices hSlices)
      have hRes : res.1 = cleanSlicesSeq P := by
        rw [res.2]
        unfold cleanSlicesSeq
        simp [g, slices]
      rw [hRes]

@[expose] public def fusePar (P : Prog)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else fuseAmode (cleanProgJmpsPar (fuseCorePar P workers threshold) workers threshold)

/-- `fusePar` returns the exact bit-identical `Prog` as `FastInterp.fuse P`. -/
public theorem fusePar_eq (P : Prog)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) :
    fusePar P workers threshold = FastInterp.fuse P := by
  dsimp only [fusePar, FastInterp.fuse]
  split
  · rfl
  · rw [fuseCorePar_eq P workers threshold, cleanProgJmpsPar_eq (fuseCore P) workers threshold]

end LeanQbe.T.FastInterp
