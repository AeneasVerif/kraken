module

public import LeanQbe.T.FlatInterp
public import LeanQbe.T.Native.InterpArena
public import LeanQbe.T.Native.Portable
public import Std.Data.HashMap.Basic
import Std.Data.HashMap.Lemmas
import LeanQbe.T.OpsLemmas

/-!
# Fast Array-Stack & Indexed-Module `TFlat` Virtual Machine (`LeanQbe.T.Native.InterpVM`)

Pure-Lean (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`) fast QBE `TFlat` VM over
`ArenaMem` multi-region `ByteArray`s, oldest-first `Array` de Bruijn value stacks with `O(1)`
`shrink` on jumps, pre-reified `FlatFn` tables with `Std.HashMap Sym Nat` dispatch, and exact
lockstep simulation against `specInterpFlat` on `List` stacks + `Kraken.Mem 64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open LeanQbe.T

/-! ## 1. Pre-Reified, Pre-Indexed `FlatModule` -/

/-- Pre-reified closed `TFlat` function record. -/
public abbrev FlatFn := LeanQbe.T.TFlatFn

/-- Reify a PHOAS `Fn` into a `FlatFn`. -/
@[expose] public def FlatFn.ofFn (fn : Fn) : FlatFn :=
  ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

/-- Insert array entries back-to-front so the earliest matching symbol wins in `HashMap`. -/
@[expose] public def buildFnIndexLoop (fns : Array FlatFn) :
    Nat → Std.HashMap Sym Nat → Std.HashMap Sym Nat
  | 0, m => m
  | i + 1, m =>
    let fn := fns[i]!
    buildFnIndexLoop fns i (m.insert fn.name i)

/-- Build a symbol-to-array-index `HashMap` favoring the first entry in `fns`. -/
@[expose] public def buildFnIndex (fns : Array FlatFn) : Std.HashMap Sym Nat :=
  buildFnIndexLoop fns fns.size (Std.HashMap.emptyWithCapacity fns.size)

/-- Pre-reified, `HashMap`-indexed module table. -/
public structure FlatModule where
  fns : Array FlatFn
  index : Std.HashMap Sym Nat := buildFnIndex fns
  index_eq : index = buildFnIndex fns := by rfl

public instance : Inhabited FlatModule :=
  ⟨⟨#[], buildFnIndex #[], rfl⟩⟩

/-- Build a `FlatModule` once from a PHOAS `Module`. -/
@[expose] public def FlatModule.ofModule (M : Module) : FlatModule :=
  let fns := (M.fns.map FlatFn.ofFn).toArray
  ⟨fns, buildFnIndex fns, rfl⟩

/-- Specification relation tying a `FlatModule` back to its source `Module`. -/
@[expose] public def FlatModule.Refines (fm : FlatModule) (M : Module) : Prop :=
  fm.fns.toList = M.fns.map FlatFn.ofFn

public theorem FlatModule.ofModule_refines (M : Module) :
    (FlatModule.ofModule M).Refines M := by
  simp [FlatModule.Refines, FlatModule.ofModule]

/-- `O(1)` symbol-indexed function lookup used at runtime. -/
@[expose] public def lookupFnFast (fm : FlatModule) (f : Sym) (as bs : List Ty) :
    Option (TFlat bs) :=
  match fm.index[f]? with
  | some idx =>
    match fm.fns[idx]? with
    | some fn =>
      if fn.name == f then
        if Ty.listBeq fn.as as && Ty.listBeq fn.rs bs then
          match listTyDecEq fn.rs bs with
          | isTrue hrs => some (hrs ▸ fn.body)
          | isFalse _ => none
        else none
      else none
    | none => none
  | none => none

/-- Linear array lookup stopping on the first function matching `f` (kernel-reduction friendly,
no `HashMap`/`String.hash` evaluation). -/
@[expose] public def lookupFnLinearLoop (fns : Array FlatFn) (i : Nat) (f : Sym)
    (as bs : List Ty) : Option (TFlat bs) :=
  if h : i < fns.size then
    let fn := fns[i]
    if fn.name == f then
      if Ty.listBeq fn.as as && Ty.listBeq fn.rs bs then
        match listTyDecEq fn.rs bs with
        | isTrue hrs => some (hrs ▸ fn.body)
        | isFalse _ => none
      else none
    else
      lookupFnLinearLoop fns (i + 1) f as bs
  else none
termination_by fns.size - i

/-- Linear symbol lookup over `fm.fns` (provably equal to `lookupFnFast`). -/
@[expose] public def lookupFnLinear (fm : FlatModule) (f : Sym) (as bs : List Ty) :
    Option (TFlat bs) :=
  lookupFnLinearLoop fm.fns 0 f as bs

@[expose] public def lookupFnIdxLinear (fns : Array FlatFn) (i : Nat) (f : Sym) : Option Nat :=
  if h : i < fns.size then
    if fns[i].name == f then some i else lookupFnIdxLinear fns (i + 1) f
  else none
termination_by fns.size - i

private theorem lookupFnIdxLinear_step (fns : Array FlatFn) (i : Nat) (f : Sym) :
    lookupFnIdxLinear fns i f =
      if h : i < fns.size then
        if _ : fns[i].name == f then some i else lookupFnIdxLinear fns (i + 1) f
      else none := by
  delta lookupFnIdxLinear lookupFnIdxLinear._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem lookupFnLinearLoop_step (fns : Array FlatFn) (i : Nat) (f : Sym)
    (as bs : List Ty) :
    lookupFnLinearLoop fns i f as bs =
      if h : i < fns.size then
        let fn := fns[i]
        if _ : fn.name == f then
          if Ty.listBeq fn.as as && Ty.listBeq fn.rs bs then
            match listTyDecEq fn.rs bs with
            | isTrue hrs => some (hrs ▸ fn.body)
            | isFalse _ => none
          else none
        else lookupFnLinearLoop fns (i + 1) f as bs
      else none := by
  delta lookupFnLinearLoop lookupFnLinearLoop._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem buildFnIndexLoop_spec (fns : Array FlatFn) (k : Nat) (hk : k ≤ fns.size)
    (m : Std.HashMap Sym Nat) (hm : ∀ s : Sym, m[s]? = lookupFnIdxLinear fns k s) :
    ∀ s : Sym, (buildFnIndexLoop fns k m)[s]? = lookupFnIdxLinear fns 0 s := by
  induction k generalizing m with
  | zero =>
    intro s
    simpa [buildFnIndexLoop] using hm s
  | succ k ih =>
    have hlt : k < fns.size := by omega
    apply ih (by omega)
    intro s
    rw [getElem!_pos fns k hlt, Std.HashMap.getElem?_insert, hm s]
    by_cases hnm : fns[k].name == s
    · rw [ite_true_of hnm]
      conv => rhs; rw [lookupFnIdxLinear_step]
      simp only [hlt, ↓reduceDIte, hnm]
    · rw [ite_false_of hnm]
      conv => rhs; rw [lookupFnIdxLinear_step]
      simp only [hlt, ↓reduceDIte]
      simp only [hnm, Bool.false_eq_true, ↓reduceDIte]

public theorem buildFnIndex_eq (fns : Array FlatFn) (f : Sym) :
    (buildFnIndex fns)[f]? = lookupFnIdxLinear fns 0 f := by
  apply buildFnIndexLoop_spec fns fns.size (Nat.le_refl _)
  intro s
  rw [Std.HashMap.getElem?_emptyWithCapacity, lookupFnIdxLinear_step]
  simp

private theorem lookupFnIdxLinear_spec (fns : Array FlatFn) (i : Nat) (f : Sym)
    (as bs : List Ty) :
    lookupFnLinearLoop fns i f as bs =
      match lookupFnIdxLinear fns i f with
      | some idx =>
        match fns[idx]? with
        | some fn =>
          if fn.name == f then
            if Ty.listBeq fn.as as && Ty.listBeq fn.rs bs then
              match listTyDecEq fn.rs bs with
              | isTrue hrs => some (hrs ▸ fn.body)
              | isFalse _ => none
            else none
          else none
        | none => none
      | none => none := by
  by_cases hi : i < fns.size
  · rw [lookupFnLinearLoop_step, lookupFnIdxLinear_step]
    simp only [hi, ↓reduceDIte]
    by_cases hnm : fns[i].name == f
    · simp [hnm, Array.getElem?_eq_getElem hi]
    · simp only [hnm, Bool.false_eq_true, ↓reduceDIte]
      exact lookupFnIdxLinear_spec fns (i + 1) f as bs
  · rw [lookupFnLinearLoop_step, lookupFnIdxLinear_step]
    simp [hi]
termination_by fns.size - i

public theorem lookupFnFast_eq_linear (fm : FlatModule) (f : Sym) (as bs : List Ty) :
    lookupFnFast fm f as bs = lookupFnLinear fm f as bs := by
  unfold lookupFnFast lookupFnLinear
  rw [fm.index_eq, buildFnIndex_eq, lookupFnIdxLinear_spec]

private theorem lookupFnLinearLoop_find?_eq (fns : List Fn) (i : Nat) (arr : Array FlatFn)
    (harr : arr.toList = fns.map FlatFn.ofFn) (hi : i ≤ fns.length)
    (hnd : ((fns.drop i).map Fn.name).Nodup) (f : Sym) (as bs : List Ty) :
    lookupFnLinearLoop arr i f as bs =
      Option.join (((fns.drop i).find? fun fn =>
        fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs).map
        (fun fn =>
          match listTyDecEq fn.rs bs with
          | isTrue hrs => some (hrs ▸ reifyFunc fn.body)
          | isFalse _ => none)) := by
  have harr_sz : arr.size = fns.length := by
    rw [← Array.length_toList, harr, List.length_map]
  by_cases hilt : i < fns.length
  · have hdrop : fns.drop i = fns[i] :: fns.drop (i + 1) := List.drop_eq_getElem_cons hilt
    have hi_arr : i < arr.size := by omega
    have h1 : (fns.map FlatFn.ofFn)[i]'(by rw [List.length_map]; exact hilt) =
        FlatFn.ofFn fns[i] := List.getElem_map ..
    have h2 : arr.toList[i]'(by rw [Array.length_toList]; exact hi_arr) =
        (fns.map FlatFn.ofFn)[i]'(by rw [List.length_map]; exact hilt) :=
      list_getElem_eq_of_eq harr i _ _
    have hget : arr[i] = FlatFn.ofFn fns[i] := by
      rw [← Array.getElem_toList hi_arr, h2, h1]
    rw [lookupFnLinearLoop_step]
    simp only [hi_arr, ↓reduceDIte, hdrop]
    suffices H : ∀ x : FlatFn, x = FlatFn.ofFn fns[i] →
        (if x.name == f then
          if Ty.listBeq x.as as && Ty.listBeq x.rs bs then
            match listTyDecEq x.rs bs with
            | isTrue hrs => some (hrs ▸ x.body)
            | isFalse _ => none
          else none
        else lookupFnLinearLoop arr (i + 1) f as bs) =
        Option.join ((List.find?
          (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs)
          (fns[i] :: fns.drop (i + 1))).map
          (fun fn =>
            match listTyDecEq fn.rs bs with
            | isTrue hrs => some (hrs ▸ reifyFunc fn.body)
            | isFalse _ => none)) from H arr[i] hget
    intro x hx; subst hx
    dsimp only [FlatFn.ofFn]
    by_cases hnm : fns[i].name == f
    · have hf_eq : fns[i].name = f := beq_iff_eq.mp hnm
      rw [hdrop, List.map_cons, List.nodup_cons] at hnd
      have hnone_tail :
          ((fns.drop (i + 1)).find? fun fn =>
            fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = none := by
        rw [List.find?_eq_none]
        intro g hg
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hgn _
        exact hnd.1 (hf_eq ▸ List.mem_map.mpr ⟨g, hg, hgn.1⟩)
      simp only [hnm, ↓reduceIte]
      by_cases hsig : (Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
      · simp only [hsig, ↓reduceIte]
        rw [List.find?_cons_of_pos (by
          change (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
          simp [hnm, hsig])]
        simp
        cases listTyDecEq fns[i].rs bs <;> rfl
      · have hfsig : (Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = false :=
          Bool.eq_false_iff.mpr hsig
        simp only [hsig]
        rw [List.find?_cons_of_neg (by
          change ¬ (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
          rw [Bool.and_assoc, hfsig, Bool.and_false]; simp), hnone_tail]
        rfl
    · simp only [hnm]
      rw [List.find?_cons_of_neg (by
        change ¬ (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
        simp [hnm])]
      rw [hdrop, List.map_cons, List.nodup_cons] at hnd
      exact lookupFnLinearLoop_find?_eq fns (i + 1) arr harr (by omega) hnd.2 f as bs
  · have heq : i = fns.length := by omega
    subst heq
    rw [lookupFnLinearLoop_step]
    have hi_arr : ¬ fns.length < arr.size := by omega
    simp only [hi_arr, ↓reduceDIte, List.drop_length, List.find?, Option.map_none]
    rfl
termination_by fns.length - i

public theorem lookupFnLinear_of_mem {fm : FlatModule} {M : Module}
    (href : fm.Refines M) (hnd : M.namesNodup) {fn : Fn} (hfn : fn ∈ M.fns) :
    lookupFnLinear fm fn.name fn.as fn.rs = some (reifyFunc fn.body) := by
  have hnd_fns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hnd).1
  have hspec := lookupFnLinearLoop_find?_eq M.fns 0 fm.fns href (Nat.zero_le _) hnd_fns
    fn.name fn.as fn.rs
  simp only [List.drop_zero] at hspec
  have hfind := lookupFn_find?_eq M.fns fn hnd_fns hfn
  unfold lookupFnLinear
  rw [hspec, hfind]
  dsimp only [Option.map, Option.join]
  cases hdec : listTyDecEq fn.rs fn.rs with
  | isTrue _ => rfl
  | isFalse hne => exact absurd rfl hne

/-! ## 2. `Array` De Bruijn Stack, Group Frames, and Core VM -/

/-- Fast group frame storing block bodies oldest-first and captured stack depth. -/
public structure FastGroupFrame (rs : List Ty) where
  entries : Array ((_ts : List Ty) × TFlat rs)
  savedDepth : Nat

/-- Fast `ArenaMem` VM execution result. -/
public inductive FastInterpResult (rs : List Ty) where
  | ok (res : Tup Val rs) (arena : ArenaMem)
  | outOfFuel
  | ub
  | exit (f : Sym) {as : List Ty} (args : Tup Val as) (arena : ArenaMem)

/-- `O(1)` de Bruijn variable lookup in oldest-first stack `vs`. -/
@[expose] public def lookupVArray (vs : Array ((t : Ty) × Val t)) (t : Ty) (i : Nat) :
    Option (Val t) :=
  if h : i < vs.size then
    let e := vs[vs.size - 1 - i]'(by omega)
    match tyDecEq e.1 t with
    | isTrue hty => some (hty ▸ e.2)
    | isFalse _ => none
  else
    none

/-- Fast operand evaluation over `Array`. -/
@[expose] public def evalArgArray (vs : Array ((t : Ty) × Val t)) {t : Ty} :
    Arg K t → Option (Val t)
  | .var i => lookupVArray vs t i
  | .imm c => some c

/-- Fast operand-tuple evaluation over `Array`. -/
@[expose] public def evalArgsArray (vs : Array ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) => do
    let v ← evalArgArray vs a
    let vs' ← evalArgsArray vs as
    some (v, vs')

/-- Fast operation evaluation over `Array`. -/
@[expose] public def evalOpArray (vs : Array ((t : Ty) × Val t)) {rs : List Ty}
    (op : Op K rs) : Option (Tup Val rs) := do
  let args ← evalArgsArray vs op.args
  op.code.eval? args

/-- Push a `Tup` oldest-first onto `arr`. -/
@[expose] public def pushTupArray {α : Type} {f : α → Type} :
    {as : List α} → Tup f as → Array ((a : α) × f a) → Array ((a : α) × f a)
  | [], (), arr => arr
  | a :: _, (x, xs), arr => pushTupArray xs (arr.push ⟨a, x⟩)

/-- Push `TBlocks` oldest-first onto `arr`. -/
@[expose] public def pushTBlocksArray {rs : List Ty} : {sig : List (List Ty)} →
    TBlocks rs sig → Array ((_ts : List Ty) × TFlat rs) → Array ((_ts : List Ty) × TFlat rs)
  | [], .nil, arr => arr
  | _ :: _, .cons (ts := ts) b bs, arr => pushTBlocksArray bs (arr.push ⟨ts, b⟩)

/-- `O(1)` label lookup returning target `(ts, body, savedDepth, targetFrames)`. -/
@[expose] public def lookupLabelFast {rs : List Ty} : List (FastGroupFrame rs) → Nat →
    Option ((_ts : List Ty) × TFlat rs × Nat × List (FastGroupFrame rs))
  | [], _ => none
  | frame :: rest, j =>
    if h : j < frame.entries.size then
      let e := frame.entries[frame.entries.size - 1 - j]'(by omega)
      some ⟨e.1, e.2, frame.savedDepth, frame :: rest⟩
    else
      lookupLabelFast rest (j - frame.entries.size)

/-- Kernel-reducible array prefix shrink (`⟨xs.toList.take n⟩`) agreeing with `Array.shrink`. -/
@[expose] public def shrinkArrayKernel (xs : Array ((t : Ty) × Val t)) (n : Nat) :
    Array ((t : Ty) × Val t) :=
  ⟨xs.toList.take n⟩

public theorem shrinkArrayKernel_eq_shrink (xs : Array ((t : Ty) × Val t)) (n : Nat) :
    shrinkArrayKernel xs n = xs.shrink n := by
  rw [← Array.toList_inj, Array.toList_shrink]; rfl

/-- Shared fuel-indexed `TFlat` VM parameterized over function lookup (`lookupFnFast` at runtime
or `lookupFnLinear` for kernel proofs) and stack shrink (`Array.shrink` vs `shrinkArrayKernel`).
Strict tail recursion on `.let_`, `.load`, `.store`, `.jnz`, `.jump`, and `.group`. -/
@[expose, specialize 1 2] public def interpFlatCore
    (lookup : Sym → (as bs : List Ty) → Option (TFlat bs))
    (shrinkFn : Array ((t : Ty) × Val t) → Nat → Array ((t : Ty) × Val t))
    (fuel : Nat) {rs : List Ty}
    (ls : List (FastGroupFrame rs)) (vs : Array ((t : Ty) × Val t))
    (tf : TFlat rs) (arena : ArenaMem) : FastInterpResult rs :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match evalOpArray vs op with
      | some r => interpFlatCore lookup shrinkFn fuel ls (pushTupArray r vs) k arena
      | none => .ub
    | .load t a k =>
      match evalArgArray vs a with
      | some a_val =>
        match arena.loadVal t a_val with
        | some v => interpFlatCore lookup shrinkFn fuel ls (vs.push ⟨t, v⟩) k arena
        | none => .ub
      | none => .ub
    | .store (t := t) v a k =>
      match evalArgArray vs v, evalArgArray vs a with
      | some v_val, some a_val =>
        match arena.storeMem t a_val v_val with
        | some arena' => interpFlatCore lookup shrinkFn fuel ls vs k arena'
        | none => .ub
      | _, _ => .ub
    | .call f (as := as) bs args k _ =>
      match evalArgsArray vs args with
      | some vargs =>
        match lookup f as bs with
        | some calleeTf =>
          match interpFlatCore lookup shrinkFn fuel [] (pushTupArray vargs #[]) calleeTf arena
          with
          | .ok rets arena' =>
            interpFlatCore lookup shrinkFn fuel ls (pushTupArray rets vs) k arena'
          | .outOfFuel => .outOfFuel
          | .ub => .ub
          | .exit sym eargs arena' => .exit sym eargs arena'
        | none => .ub
      | none => .ub
    | .callTable tbl (as := as) bs idx args k =>
      match evalArgArray vs idx, evalArgsArray vs args with
      | some vidx, some vargs =>
        match tbl.targets[vidx.toNat]? with
        | some f =>
          match lookup f as bs with
          | some calleeTf =>
            match interpFlatCore lookup shrinkFn fuel [] (pushTupArray vargs #[]) calleeTf arena
            with
            | .ok rets arena' =>
              interpFlatCore lookup shrinkFn fuel ls (pushTupArray rets vs) k arena'
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs arena' => .exit sym eargs arena'
          | none => .ub
        | none => .ub
      | _, _ => .ub
    | .stackalloc _ _ _ _ _ => .outOfFuel
    | .jnz c t e =>
      match evalArgArray vs c with
      | some true => interpFlatCore lookup shrinkFn fuel ls vs t arena
      | some false => interpFlatCore lookup shrinkFn fuel ls vs e arena
      | none => .ub
    | .jump (ts := ts) j args =>
      match evalArgsArray vs args with
      | some vargs =>
        match lookupLabelFast ls j with
        | some ⟨ts', b, savedDepth, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            let vargs' : Tup Val ts' := hts ▸ vargs
            interpFlatCore lookup shrinkFn fuel ls_tgt
              (pushTupArray vargs' (shrinkFn vs savedDepth)) b arena
          | isFalse _ => .ub
        | none => .ub
      | none => .ub
    | .ret vs' =>
      match evalArgsArray vs vs' with
      | some rets => .ok rets arena
      | none => .ub
    | .exit f args =>
      match evalArgsArray vs args with
      | some eargs => .exit f eargs arena
      | none => .ub
    | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ => .ub
    | .hlt => .ub
    | .group bodies k =>
      let frame : FastGroupFrame rs := ⟨pushTBlocksArray bodies #[], vs.size⟩
      interpFlatCore lookup shrinkFn fuel (frame :: ls) vs k arena

/-- Runtime fast interpreter (`lookupFnFast`, `Array.shrink`). -/
@[expose] public def interpFlatFast (fm : FlatModule) (fuel : Nat) {rs : List Ty}
    (ls : List (FastGroupFrame rs)) (vs : Array ((t : Ty) × Val t))
    (tf : TFlat rs) (arena : ArenaMem) : FastInterpResult rs :=
  interpFlatCore (lookupFnFast fm) Array.shrink fuel ls vs tf arena

/-- Kernel-friendly interpreter (`lookupFnLinear`, `shrinkArrayKernel`). -/
@[expose] public def interpFlatKernel (fm : FlatModule) (fuel : Nat) {rs : List Ty}
    (ls : List (FastGroupFrame rs)) (vs : Array ((t : Ty) × Val t))
    (tf : TFlat rs) (arena : ArenaMem) : FastInterpResult rs :=
  interpFlatCore (lookupFnLinear fm) shrinkArrayKernel fuel ls vs tf arena

/-! ## 3. Native Entry Execution & Probe Helpers -/

/-- Outcome of fast `ByteArray` interpreter execution (shared by PR-2 `runExec` / `probeExec`). -/
public inductive InterpBAResult where
  | ok (rc : UInt64) (outs : Array ByteArray)
  | outOfFuel
  | ub
  | badAbi
  deriving BEq, Inhabited

/-- Outcome of spec-level / kernel interpreter execution returning `NativeObs`. -/
public inductive InterpCallResult where
  | ok (obs : NativeObs)
  | outOfFuel
  | ub
  | badAbi
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Map `ByteArray` interpreter result to `NativeObs`-based `InterpCallResult`. -/
@[expose] public def InterpBAResult.toCallResult : InterpBAResult → InterpCallResult
  | .ok rc outs => .ok ⟨rc.toBitVec, outs.map (·.data.toList)⟩
  | .outOfFuel => .outOfFuel
  | .ub => .ub
  | .badAbi => .badAbi

/-- Evaluate all `NativeArg`s against `arena`. -/
@[expose] public def evalNativeArgsArena (arena : ArenaMem) (numInputs : Nat) :
    (args : List NativeArg) → Tup Val (nativeSig args)
  | [] => ()
  | a :: rest => (arena.evalNativeArg numInputs a, evalNativeArgsArena arena numInputs rest)

/-- Fast compiled interpreter returning `UInt64 × Array ByteArray` for `abi.outs`. -/
@[expose] public def interpFlatCallBA (fm : FlatModule) (fn : Sym) (abi : NativeAbi)
    (inputs : Array ByteArray) (fuel : Nat) : InterpBAResult :=
  if abi.wellFormed inputs.size && arenaFits inputs abi.scratch then
    match lookupFnFast fm fn (nativeSig abi.args.toList) [i64] with
    | some body =>
      let arena0 := ArenaMem.init inputs abi.scratch
      let args := evalNativeArgsArena arena0 inputs.size abi.args.toList
      match interpFlatFast fm fuel [] (pushTupArray args #[]) body arena0 with
      | .ok rets arena' =>
        let reads := abi.outs.map fun (j, len) => (j, 0, len)
        match arena'.readSlices inputs.size reads with
        | some outs => .ok (UInt64.ofBitVec rets.1) outs
        | none => .badAbi
      | .outOfFuel => .outOfFuel
      | .ub => .ub
      | .exit _ _ _ => .ub
    | none => .badAbi
  else
    .badAbi

/-- Dynamic scratch-slice probe interpreter (`probeExec` backend for PR-2). -/
@[expose] public def interpFlatProbeBA (fm : FlatModule) (fn : Sym) (abi : NativeAbi)
    (inputs : Array ByteArray) (reads : Array (Nat × Nat × Nat)) (fuel : Nat) :
    InterpBAResult :=
  if abi.wellFormed inputs.size && arenaFits inputs abi.scratch then
    match lookupFnFast fm fn (nativeSig abi.args.toList) [i64] with
    | some body =>
      let arena0 := ArenaMem.init inputs abi.scratch
      let args := evalNativeArgsArena arena0 inputs.size abi.args.toList
      match interpFlatFast fm fuel [] (pushTupArray args #[]) body arena0 with
      | .ok rets arena' =>
        match arena'.readSlices inputs.size reads with
        | some outs => .ok (UInt64.ofBitVec rets.1) outs
        | none => .badAbi
      | .outOfFuel => .outOfFuel
      | .ub => .ub
      | .exit _ _ _ => .ub
    | none => .badAbi
  else
    .badAbi

/-- Kernel-reduction interpreter (`lookupFnLinear`, zero `Std.HashMap`). -/
@[expose] public def interpFlatCallKernel (fm : FlatModule) (fn : Sym) (abi : NativeAbi)
    (ins : NativeInputs) (fuel : Nat) : InterpCallResult :=
  let inputs := inputsToByteArrays ins
  if abi.wellFormed inputs.size && arenaFits inputs abi.scratch then
    match lookupFnLinear fm fn (nativeSig abi.args.toList) [i64] with
    | some body =>
      let arena0 := ArenaMem.init inputs abi.scratch
      let args := evalNativeArgsArena arena0 inputs.size abi.args.toList
      match interpFlatKernel fm fuel [] (pushTupArray args #[]) body arena0 with
      | .ok rets arena' =>
        match arena'.readOuts inputs.size abi.outs with
        | some outs => .ok ⟨rets.1, outs⟩
        | none => .badAbi
      | .outOfFuel => .outOfFuel
      | .ub => .ub
      | .exit _ _ _ => .ub
    | none => .badAbi
  else
    .badAbi

/-! ## 4. Lockstep Simulation Against Spec `List`-Stack + `Kraken.Mem 64` VM -/

/-- Memory bases & lengths invariant preserved by `ArenaMem.storeMem`. -/
@[expose] public def ArenaSameBases (a b : ArenaMem) : Prop :=
  ∃ hsz : b.regions.size = a.regions.size,
    ∀ (k : Nat) (hk : k < a.regions.size),
      (b.regions[k]'(hsz ▸ hk)).1 = a.regions[k].1 ∧
      (b.regions[k]'(hsz ▸ hk)).2.size = a.regions[k].2.size

public theorem ArenaSameBases.refl (a : ArenaMem) : ArenaSameBases a a :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

public theorem ArenaSameBases.trans {a b c : ArenaMem}
    (hab : ArenaSameBases a b) (hbc : ArenaSameBases b c) : ArenaSameBases a c := by
  obtain ⟨hsab, hkab⟩ := hab
  obtain ⟨hsbc, hkbc⟩ := hbc
  refine ⟨hsbc.trans hsab, fun k hk => ?_⟩
  have hkb : k < b.regions.size := hsab ▸ hk
  exact ⟨(hkbc k hkb).1.trans (hkab k hk).1, (hkbc k hkb).2.trans (hkab k hk).2⟩

/-- Combined simulation memory invariant relative to initial `base`. -/
@[expose] public def MemInv (base arena : ArenaMem) (m : Mem 64) : Prop :=
  ArenaRefines arena m ∧ ArenaSameBases base arena

/-- Exposed `pushTBlocks` over `List` matching `FlatInterp.pushTBlocks`. -/
@[expose] public def specPushTBlocks {rs : List Ty} : {sig : List (List Ty)} →
    TBlocks rs sig → List ((_ts : List Ty) × TFlat rs) → List ((_ts : List Ty) × TFlat rs)
  | [], .nil, acc => acc
  | _ :: _, .cons (ts := ts) b bs, acc => specPushTBlocks bs (⟨ts, b⟩ :: acc)

/-- Construct a `GroupFrame` from `TBlocks` and current list environment `vs`. -/
@[expose] public def specGroupFrame {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t)) : GroupFrame rs :=
  ⟨specPushTBlocks bodies [], vs⟩

/-- Exposed label lookup on `List (GroupFrame rs)`. -/
@[expose] public def specLookupLabel {rs : List Ty} : List (GroupFrame rs) → Nat →
    Option ((_ts : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (GroupFrame rs))
  | [], _ => none
  | frame :: rest, j =>
    if j < frame.entries.length then
      match listGet? frame.entries j with
      | some ⟨ts, b⟩ => some ⟨ts, b, frame.vs, frame :: rest⟩
      | none => none
    else
      specLookupLabel rest (j - frame.entries.length)

/-- Exposed operand evaluation on `List`. -/
@[expose] public def specEvalArg (vs : List ((t : Ty) × Val t)) {t : Ty} :
    Arg K t → Option (Val t)
  | .var i => lookupV vs t i
  | .imm c => some c

/-- Exposed operand-tuple evaluation on `List`. -/
@[expose] public def specEvalArgs (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) => do
    let v ← specEvalArg vs a
    let vs' ← specEvalArgs vs as
    some (v, vs')

/-- Exposed operation evaluation on `List`. -/
@[expose] public def specEvalOp (vs : List ((t : Ty) × Val t)) {rs : List Ty}
    (op : Op K rs) : Option (Tup Val rs) := do
  let args ← specEvalArgs vs op.args
  op.code.eval? args

/-- Spec-side `List`/`Kraken.Mem 64` interpreter over `FlatModule` (all 64 `OpCode`s). -/
@[expose] public def specInterpFlat (fm : FlatModule) (fuel : Nat) {rs : List Ty}
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : InterpResult rs :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match specEvalOp vs op with
      | some r => specInterpFlat fm fuel ls (pushTup r vs) k m
      | none => .ub
    | .load t a k =>
      match specEvalArg vs a with
      | some a_val =>
        match loadVal m t a_val with
        | some v => specInterpFlat fm fuel ls (⟨t, v⟩ :: vs) k m
        | none => .ub
      | none => .ub
    | .store (t := t) v a k =>
      match specEvalArg vs v, specEvalArg vs a with
      | some v_val, some a_val =>
        match m.loadInt a_val t.bytes with
        | some _ => specInterpFlat fm fuel ls vs k (storeMem m t a_val v_val)
        | none => .ub
      | _, _ => .ub
    | .call f (as := as) bs args k _ =>
      match specEvalArgs vs args with
      | some vargs =>
        match lookupFnLinear fm f as bs with
        | some calleeTf =>
          match specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m with
          | .ok rets m' => specInterpFlat fm fuel ls (pushTup rets vs) k m'
          | .outOfFuel => .outOfFuel
          | .ub => .ub
          | .exit sym eargs m' => .exit sym eargs m'
        | none => .ub
      | none => .ub
    | .callTable tbl (as := as) bs idx args k =>
      match specEvalArg vs idx, specEvalArgs vs args with
      | some vidx, some vargs =>
        match tbl.targets[vidx.toNat]? with
        | some f =>
          match lookupFnLinear fm f as bs with
          | some calleeTf =>
            match specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m with
            | .ok rets m' => specInterpFlat fm fuel ls (pushTup rets vs) k m'
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m' => .exit sym eargs m'
          | none => .ub
        | none => .ub
      | _, _ => .ub
    | .stackalloc _ _ _ _ _ => .outOfFuel
    | .jnz c t e =>
      match specEvalArg vs c with
      | some true => specInterpFlat fm fuel ls vs t m
      | some false => specInterpFlat fm fuel ls vs e m
      | none => .ub
    | .jump (ts := ts) j args =>
      match specEvalArgs vs args with
      | some vargs =>
        match specLookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            let vargs' : Tup Val ts' := hts ▸ vargs
            specInterpFlat fm fuel ls_tgt (pushTup vargs' vs_tgt) b m
          | isFalse _ => .ub
        | none => .ub
      | none => .ub
    | .ret vs' =>
      match specEvalArgs vs vs' with
      | some rets => .ok rets m
      | none => .ub
    | .exit f args =>
      match specEvalArgs vs args with
      | some eargs => .exit f eargs m
      | none => .ub
    | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ => .ub
    | .hlt => .ub
    | .group bodies k =>
      let frame := specGroupFrame bodies vs
      specInterpFlat fm fuel (frame :: ls) vs k m

/-- Result simulation between `FastInterpResult` and spec `InterpResult`. -/
@[expose] public def FastInterpResult.Refines (base : ArenaMem) {rs : List Ty} :
    FastInterpResult rs → InterpResult rs → Prop
  | .ok res arena, .ok res' m' => res = res' ∧ MemInv base arena m'
  | .outOfFuel, .outOfFuel => True
  | .ub, .ub => True
  | .exit f (as := as) args arena, .exit f' (as := as') args' m' =>
    ∃ (_hf : f = f') (has : as = as'), (has ▸ args) = args' ∧ MemInv base arena m'
  | _, _ => False

private theorem castTy_eq_tyDecEq {V : Ty → Type} : ∀ (a b : Ty) (v : V a),
    castTy a b v =
      match tyDecEq a b with
      | isTrue h => some (h ▸ v)
      | isFalse _ => none
  | .bool, .bool, _ => rfl
  | .bits m, .bits n, v => by
    dsimp only [castTy, tyDecEq]
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  | .float f, .float g, v => by
    dsimp only [castTy, tyDecEq]
    by_cases h : f = g
    · subst h; simp
    · simp [h]
  | .pair a1 b1, .pair a2 b2, v => by
    dsimp only [castTy]
    conv => rhs; dsimp only [tyDecEq]
    cases h1 : tyDecEq a1 a2 with
    | isFalse _ => simp
    | isTrue ha =>
      subst ha
      cases h2 : tyDecEq b1 b2 with
      | isFalse _ => simp
      | isTrue hb => subst hb; simp
  | .bool, .bits _, _ | .bool, .float _, _ | .bool, .pair _ _, _
  | .bits _, .bool, _ | .bits _, .float _, _ | .bits _, .pair _ _, _
  | .float _, .bool, _ | .float _, .bits _, _ | .float _, .pair _ _, _
  | .pair _ _, .bool, _ | .pair _ _, .bits _, _ | .pair _ _, .float _, _ => rfl

private theorem listGet?_eq_getElem? {α : Type} : ∀ (l : List α) (i : Nat),
    listGet? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => listGet?_eq_getElem? rest i

private theorem listGet?_reverse {α : Type} (xs : Array α) (i : Nat) :
    listGet? xs.toList.reverse i =
      if h : i < xs.size then some (xs[xs.size - 1 - i]'(by omega)) else none := by
  rw [listGet?_eq_getElem?]
  by_cases hi : i < xs.size
  · have hlen : i < xs.toList.reverse.length := by
      rw [List.length_reverse, Array.length_toList]; exact hi
    rw [List.getElem?_eq_getElem hlen, List.getElem_reverse, Array.getElem_toList,
      dite_true_of hi]
    congr 2
  · have hge : xs.toList.reverse.length ≤ i := by
      rw [List.length_reverse, Array.length_toList]; omega
    rw [List.getElem?_eq_none hge, dite_false_of hi]

public theorem lookupVArray_eq_lookupV (vs : Array ((t : Ty) × Val t)) (t : Ty) (i : Nat) :
    lookupVArray vs t i = lookupV vs.toList.reverse t i := by
  unfold lookupVArray lookupV
  rw [listGet?_reverse]
  by_cases hi : i < vs.size
  · rw [dite_true_of hi, dite_true_of hi]
    dsimp only
    rw [castTy_eq_tyDecEq]
    cases tyDecEq (vs[vs.size - 1 - i]'(by omega)).1 t <;> rfl
  · rw [dite_false_of hi, dite_false_of hi]

public theorem evalArgArray_eq (vs : Array ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) :
    evalArgArray vs a = specEvalArg vs.toList.reverse a := by
  cases a with
  | var i => exact lookupVArray_eq_lookupV vs t i
  | imm _ => rfl

public theorem evalArgsArray_eq (vs : Array ((t : Ty) × Val t)) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    evalArgsArray vs args = specEvalArgs vs.toList.reverse args
  | [], () => rfl
  | _ :: _, (a, as) => by
    dsimp only [evalArgsArray, specEvalArgs]
    rw [evalArgArray_eq vs a, evalArgsArray_eq vs as]

public theorem evalOpArray_eq (vs : Array ((t : Ty) × Val t)) {rs : List Ty} (op : Op K rs) :
    evalOpArray vs op = specEvalOp vs.toList.reverse op := by
  unfold evalOpArray specEvalOp
  rw [evalArgsArray_eq]

public theorem pushTupArray_toList_reverse {α : Type} {f : α → Type} :
    {as : List α} → (xs : Tup f as) → (arr : Array ((a : α) × f a)) →
    (pushTupArray xs arr).toList.reverse = pushTup xs arr.toList.reverse
  | [], (), _ => rfl
  | a :: _, (x, xs), arr => by
    change (pushTupArray xs (arr.push ⟨a, x⟩)).toList.reverse =
      pushTup xs (⟨a, x⟩ :: arr.toList.reverse)
    rw [pushTupArray_toList_reverse xs (arr.push ⟨a, x⟩), Array.toList_push,
      List.reverse_append, List.reverse_singleton, List.singleton_append]

public theorem pushTBlocksArray_toList_reverse {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (arr : Array ((_ts : List Ty) × TFlat rs)) →
    (pushTBlocksArray bodies arr).toList.reverse = specPushTBlocks bodies arr.toList.reverse
  | [], .nil, _ => rfl
  | _ :: _, .cons (ts := ts) b bs, arr => by
    change (pushTBlocksArray bs (arr.push ⟨ts, b⟩)).toList.reverse =
      specPushTBlocks bs (⟨ts, b⟩ :: arr.toList.reverse)
    rw [pushTBlocksArray_toList_reverse bs (arr.push ⟨ts, b⟩), Array.toList_push,
      List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- Inductive simulation between `List (GroupFrame rs)` and `List (FastGroupFrame rs)` relative
to stack `vs`. -/
public inductive FramesSim {rs : List Ty} :
    Array ((t : Ty) × Val t) → List (GroupFrame rs) → List (FastGroupFrame rs) → Prop
  | nil (vs : Array ((t : Ty) × Val t)) : FramesSim vs [] []
  | cons (vs : Array ((t : Ty) × Val t)) (f_l : GroupFrame rs) (rest_l : List (GroupFrame rs))
      (f_f : FastGroupFrame rs) (rest_f : List (FastGroupFrame rs)) :
      f_f.entries.toList.reverse = f_l.entries →
      f_f.savedDepth ≤ vs.size →
      vs.toList.take f_f.savedDepth = f_l.vs.reverse →
      FramesSim (vs.shrink f_f.savedDepth) rest_l rest_f →
      FramesSim vs (f_l :: rest_l) (f_f :: rest_f)

private theorem array_shrink_push {α : Type} (xs : Array α) (x : α) (d : Nat) (hd : d ≤ xs.size) :
    (xs.push x).shrink d = xs.shrink d := by
  rw [← Array.toList_inj, Array.toList_shrink, Array.toList_shrink, Array.toList_push,
    List.take_append_of_le_length (by rw [Array.length_toList]; exact hd)]

private theorem array_shrink_idem {α : Type} (xs : Array α) (d : Nat) :
    (xs.shrink d).shrink d = xs.shrink d := by
  rw [← Array.toList_inj, Array.toList_shrink, Array.toList_shrink, List.take_take, Nat.min_self]

private theorem framesSim_push {rs : List Ty} {vs : Array ((t : Ty) × Val t)}
    {ls_l : List (GroupFrame rs)} {ls_f : List (FastGroupFrame rs)} (x : (t : Ty) × Val t)
    (h : FramesSim vs ls_l ls_f) : FramesSim (vs.push x) ls_l ls_f := by
  cases h with
  | nil _ => exact .nil _
  | cons _ f_l rest_l f_f rest_f hent hdep htake hrest =>
    refine .cons _ f_l rest_l f_f rest_f hent (by simp; omega) ?_ ?_
    · rw [Array.toList_push,
        List.take_append_of_le_length (by rw [Array.length_toList]; exact hdep)]
      exact htake
    · rw [array_shrink_push vs x f_f.savedDepth hdep]
      exact hrest

private theorem framesSim_pushTup {rs : List Ty} :
    {as : List Ty} → (xs : Tup Val as) → {vs : Array ((t : Ty) × Val t)} →
    {ls_l : List (GroupFrame rs)} → {ls_f : List (FastGroupFrame rs)} →
    FramesSim vs ls_l ls_f → FramesSim (pushTupArray xs vs) ls_l ls_f
  | [], (), _, _, _, h => h
  | _ :: _, (x, xs), _, _, _, h =>
    framesSim_pushTup xs (framesSim_push ⟨_, x⟩ h)

private theorem framesSim_lookup {rs : List Ty} {vs : Array ((t : Ty) × Val t)}
    {ls_l : List (GroupFrame rs)} {ls_f : List (FastGroupFrame rs)}
    (hsim : FramesSim vs ls_l ls_f) (j : Nat) :
    match specLookupLabel ls_l j, lookupLabelFast ls_f j with
    | none, none => True
    | some ⟨ts_l, b_l, vs_tgt_l, ls_tgt_l⟩, some ⟨ts_f, b_f, d_f, ls_tgt_f⟩ =>
      ts_l = ts_f ∧
      b_l = b_f ∧
      d_f ≤ vs.size ∧
      (vs.shrink d_f).toList.reverse = vs_tgt_l ∧
      FramesSim (vs.shrink d_f) ls_tgt_l ls_tgt_f
    | _, _ => False := by
  induction hsim generalizing j with
  | nil _ =>
    trivial
  | cons vs f_l rest_l f_f rest_f hent hdep htake hrest ih =>
    have hlen : f_l.entries.length = f_f.entries.size := by
      rw [← hent, List.length_reverse, Array.length_toList]
    dsimp only [specLookupLabel, lookupLabelFast]
    by_cases hj : j < f_f.entries.size
    · have hjl : j < f_l.entries.length := by omega
      rw [ite_true_of hjl, dite_true_of hj, ← hent, listGet?_reverse, dite_true_of hj]
      dsimp only
      refine ⟨rfl, rfl, hdep, ?_, ?_⟩
      · rw [Array.toList_shrink, htake, List.reverse_reverse]
      · refine .cons _ f_l rest_l f_f rest_f hent ?_ ?_ ?_
        · rw [Array.size_shrink]; exact Nat.le_min.mpr ⟨Nat.le_refl _, hdep⟩
        · rw [Array.toList_shrink, List.take_take, Nat.min_self]; exact htake
        · rwa [array_shrink_idem]
    · have hjl : ¬ j < f_l.entries.length := by omega
      rw [ite_false_of hjl, dite_false_of hj, ← hlen]
      have hsub := ih (j - f_l.entries.length)
      cases h1 : specLookupLabel rest_l (j - f_l.entries.length) with
      | none =>
        cases h2 : lookupLabelFast rest_f (j - f_l.entries.length) with
        | none => trivial
        | some _ => rw [h1, h2] at hsub; exact hsub
      | some e1 =>
        cases h2 : lookupLabelFast rest_f (j - f_l.entries.length) with
        | none => rw [h1, h2] at hsub; exact hsub
        | some e2 =>
          rw [h1, h2] at hsub
          rcases e1 with ⟨ts_l, b_l, vs_tgt_l, ls_tgt_l⟩
          rcases e2 with ⟨ts_f, b_f, d_f, ls_tgt_f⟩
          rcases hsub with ⟨rfl, rfl, hd', hv', hs'⟩
          have hd_le_vs : d_f ≤ vs.size := by
            have hsz := Array.size_shrink (xs := vs) (i := f_f.savedDepth)
            omega
          have hshr : (vs.shrink f_f.savedDepth).shrink d_f = vs.shrink d_f := by
            rw [← Array.toList_inj, Array.toList_shrink, Array.toList_shrink, Array.toList_shrink,
              List.take_take, Nat.min_eq_left (by
                have hsz := Array.size_shrink (xs := vs) (i := f_f.savedDepth); omega)]
          refine ⟨rfl, rfl, hd_le_vs, ?_, ?_⟩
          · rwa [hshr] at hv'
          · rwa [hshr] at hs'

/-- Exact lockstep simulation: `interpFlatCore` on `ArenaMem` + `Array` stack agrees with
`specInterpFlat` on `Kraken.Mem 64` + `List` stack. -/
public theorem interpFlatCore_eq_specInterpFlat (fm : FlatModule)
    (lookup : Sym → (as bs : List Ty) → Option (TFlat bs))
    (hlook : ∀ f as bs, lookup f as bs = lookupFnLinear fm f as bs)
    (shrinkFn : Array ((t : Ty) × Val t) → Nat → Array ((t : Ty) × Val t))
    (hshrink : ∀ xs n, shrinkFn xs n = xs.shrink n)
    (base : ArenaMem) :
    ∀ (fuel : Nat) {rs : List Ty}
      (ls_l : List (GroupFrame rs)) (ls_f : List (FastGroupFrame rs))
      (vs_a : Array ((t : Ty) × Val t)) (tf : TFlat rs) (arena : ArenaMem) (m : Mem 64),
      MemInv base arena m →
      FramesSim vs_a ls_l ls_f →
      (interpFlatCore lookup shrinkFn fuel ls_f vs_a tf arena).Refines base
        (specInterpFlat fm fuel ls_l vs_a.toList.reverse tf m)
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | fuel + 1, rs, ls_l, ls_f, vs_a, tf, arena, m, hmem, hsim => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalOpArray_eq]
      cases specEvalOp vs_a.toList.reverse op with
      | none => trivial
      | some r =>
        dsimp only
        rw [← pushTupArray_toList_reverse r vs_a]
        exact interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base fuel ls_l ls_f
          (pushTupArray r vs_a) k arena m hmem (framesSim_pushTup r hsim)
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => trivial
    | load t a k =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalArgArray_eq]
      cases specEvalArg vs_a.toList.reverse a with
      | none => trivial
      | some a_val =>
        dsimp only
        rw [arenaLoad_eq hmem.1 t a_val]
        cases loadVal m t a_val with
        | none => trivial
        | some v =>
          dsimp only
          have hrev : (vs_a.push ⟨t, v⟩).toList.reverse = ⟨t, v⟩ :: vs_a.toList.reverse := by
            rw [Array.toList_push, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
          rw [← hrev]
          exact interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base fuel
            ls_l ls_f (vs_a.push ⟨t, v⟩) k arena m hmem (framesSim_push ⟨t, v⟩ hsim)
    | @store t v a k =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalArgArray_eq, evalArgArray_eq]
      cases specEvalArg vs_a.toList.reverse v with
      | none => trivial
      | some v_val =>
        cases specEvalArg vs_a.toList.reverse a with
        | none => trivial
        | some a_val =>
          dsimp only
          have hst := arenaStore_eq hmem.1 t a_val v_val
          cases hfast : arena.storeMem t a_val v_val with
          | none =>
            have hnotok : ¬ storeOk m t a_val := by
              rw [← hst.1, hfast]; simp
            cases hli : m.loadInt a_val t.bytes with
            | none => trivial
            | some i => exact absurd ⟨i, hli⟩ hnotok
          | some arena' =>
            have hok : storeOk m t a_val := hst.1.mp (by rw [hfast]; rfl)
            obtain ⟨i, hli⟩ := hok
            rw [hli]
            obtain ⟨href', hsb'⟩ := hst.2 arena' hfast
            have hmem' : MemInv base arena' (storeMem m t a_val v_val) :=
              ⟨href', ArenaSameBases.trans hmem.2 hsb'⟩
            exact interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base fuel
              ls_l ls_f vs_a k arena' (storeMem m t a_val v_val) hmem' hsim
    | call f bs args k =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalArgsArray_eq, hlook]
      cases specEvalArgs vs_a.toList.reverse args with
      | none => trivial
      | some vargs =>
        cases lookupFnLinear fm f _ bs with
        | none => trivial
        | some calleeTf =>
          dsimp only
          have hinit_rev : (pushTupArray vargs #[]).toList.reverse = pushTup vargs [] := by
            rw [pushTupArray_toList_reverse]; rfl
          have hcallee := interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base
            fuel [] [] (pushTupArray vargs #[]) calleeTf arena m hmem (.nil _)
          rw [hinit_rev] at hcallee
          cases h1 : interpFlatCore lookup shrinkFn fuel [] (pushTupArray vargs #[])
              calleeTf arena with
          | outOfFuel =>
            cases h2 : specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m <;>
              rw [h1, h2] at hcallee <;>
              (dsimp only at *; first | exact hcallee | exact False.elim hcallee)
          | ub =>
            cases h2 : specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m <;>
              rw [h1, h2] at hcallee <;>
              (dsimp only at *; first | exact hcallee | exact False.elim hcallee)
          | exit sym eargs arena' =>
            cases h2 : specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m <;>
              rw [h1, h2] at hcallee <;>
              (dsimp only at *; first | exact hcallee | exact False.elim hcallee)
          | ok res' arena' =>
            cases h2 : specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m with
            | outOfFuel => rw [h1, h2] at hcallee; exact False.elim hcallee
            | ub => rw [h1, h2] at hcallee; exact False.elim hcallee
            | exit _ _ _ => rw [h1, h2] at hcallee; exact False.elim hcallee
            | ok rets m' =>
              rw [h1, h2] at hcallee
              rcases hcallee with ⟨rfl, hmem'⟩
              dsimp only
              rw [← pushTupArray_toList_reverse res' vs_a]
              exact interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base fuel
                ls_l ls_f (pushTupArray res' vs_a) k arena' m' hmem' (framesSim_pushTup res' hsim)
    | callTable tbl bs idx args k =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalArgArray_eq, evalArgsArray_eq]
      cases specEvalArg vs_a.toList.reverse idx with
      | none => trivial
      | some vidx =>
        cases specEvalArgs vs_a.toList.reverse args with
        | none => trivial
        | some vargs =>
          dsimp only
          cases tbl.targets[vidx.toNat]? with
          | none => trivial
          | some f =>
            dsimp only
            rw [hlook]
            cases lookupFnLinear fm f _ bs with
            | none => trivial
            | some calleeTf =>
              dsimp only
              have hinit_rev : (pushTupArray vargs #[]).toList.reverse = pushTup vargs [] := by
                rw [pushTupArray_toList_reverse]; rfl
              have hcallee := interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base
                fuel [] [] (pushTupArray vargs #[]) calleeTf arena m hmem (.nil _)
              rw [hinit_rev] at hcallee
              cases h1 : interpFlatCore lookup shrinkFn fuel [] (pushTupArray vargs #[])
                  calleeTf arena with
              | outOfFuel =>
                cases h2 : specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m <;>
                  rw [h1, h2] at hcallee <;>
                  (dsimp only at *; first | exact hcallee | exact False.elim hcallee)
              | ub =>
                cases h2 : specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m <;>
                  rw [h1, h2] at hcallee <;>
                  (dsimp only at *; first | exact hcallee | exact False.elim hcallee)
              | exit sym eargs arena' =>
                cases h2 : specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m <;>
                  rw [h1, h2] at hcallee <;>
                  (dsimp only at *; first | exact hcallee | exact False.elim hcallee)
              | ok res' arena' =>
                cases h2 : specInterpFlat fm fuel [] (pushTup vargs []) calleeTf m with
                | outOfFuel => rw [h1, h2] at hcallee; exact False.elim hcallee
                | ub => rw [h1, h2] at hcallee; exact False.elim hcallee
                | exit _ _ _ => rw [h1, h2] at hcallee; exact False.elim hcallee
                | ok rets m' =>
                  rw [h1, h2] at hcallee
                  rcases hcallee with ⟨rfl, hmem'⟩
                  dsimp only
                  rw [← pushTupArray_toList_reverse res' vs_a]
                  exact interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base fuel
                    ls_l ls_f (pushTupArray res' vs_a) k arena' m' hmem'
                    (framesSim_pushTup res' hsim)
    | stackalloc _ _ _ _ _ => trivial
    | jnz c t e =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalArgArray_eq]
      cases specEvalArg vs_a.toList.reverse c with
      | none => trivial
      | some b =>
        cases b <;> dsimp only <;>
          exact interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base fuel
            ls_l ls_f vs_a _ arena m hmem hsim
    | jump j args =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalArgsArray_eq]
      cases specEvalArgs vs_a.toList.reverse args with
      | none => trivial
      | some vargs =>
        have hlup := framesSim_lookup hsim j
        cases h1 : specLookupLabel ls_l j with
        | none =>
          cases h2 : lookupLabelFast ls_f j with
          | none => trivial
          | some _ => rw [h1, h2] at hlup; exact False.elim hlup
        | some e1 =>
          cases h2 : lookupLabelFast ls_f j with
          | none => rw [h1, h2] at hlup; exact False.elim hlup
          | some e2 =>
            rw [h1, h2] at hlup
            rcases e1 with ⟨ts_l, b_l, vs_tgt_l, ls_tgt_l⟩
            rcases e2 with ⟨ts_f, b_f, d_f, ls_tgt_f⟩
            rcases hlup with ⟨rfl, rfl, hd_le, hv_eq, hsim_tgt⟩
            dsimp only
            cases listTyDecEq ts_l _ with
            | isFalse _ => trivial
            | isTrue hts =>
              dsimp only
              have hrev' :
                  (pushTupArray (hts ▸ vargs) (shrinkFn vs_a d_f)).toList.reverse =
                    pushTup (hts ▸ vargs) vs_tgt_l := by
                rw [hshrink, pushTupArray_toList_reverse, hv_eq]
              rw [← hrev']
              exact interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base fuel
                ls_tgt_l ls_tgt_f (pushTupArray (hts ▸ vargs) (shrinkFn vs_a d_f)) b_l arena m
                hmem (framesSim_pushTup (hts ▸ vargs) (by rw [hshrink]; exact hsim_tgt))
    | ret vs' =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalArgsArray_eq]
      cases specEvalArgs vs_a.toList.reverse vs' with
      | none => trivial
      | some rets => exact ⟨rfl, hmem⟩
    | exit f args =>
      dsimp only [interpFlatCore, specInterpFlat]
      rw [evalArgsArray_eq]
      cases specEvalArgs vs_a.toList.reverse args with
      | none => trivial
      | some eargs => exact ⟨rfl, rfl, rfl, hmem⟩
    | hlt => trivial
    | group bodies k =>
      dsimp only [interpFlatCore, specInterpFlat]
      have hsim' : FramesSim vs_a (specGroupFrame bodies vs_a.toList.reverse :: ls_l)
          (⟨pushTBlocksArray bodies #[], vs_a.size⟩ :: ls_f) := by
        refine .cons vs_a _ ls_l _ ls_f ?_ (Nat.le_refl _) ?_ ?_
        · dsimp only [specGroupFrame]
          rw [pushTBlocksArray_toList_reverse]; rfl
        · dsimp only [specGroupFrame]
          rw [← Array.length_toList, List.take_length, List.reverse_reverse]
        · have hshr : vs_a.shrink vs_a.size = vs_a := by
            rw [← Array.toList_inj, Array.toList_shrink, ← Array.length_toList, List.take_length]
          rwa [hshr]
      exact interpFlatCore_eq_specInterpFlat fm lookup hlook shrinkFn hshrink base fuel
        (specGroupFrame bodies vs_a.toList.reverse :: ls_l)
        (⟨pushTBlocksArray bodies #[], vs_a.size⟩ :: ls_f) vs_a k arena m hmem hsim'

public theorem evalNativeArgsArena_eq (arena : ArenaMem) (numInputs : Nat)
    (hnum : numInputs ≤ arena.regions.size) :
    ∀ (args : List NativeArg),
      evalNativeArgsArena arena numInputs args =
        nativeArgs (arena.inBufs numInputs) (arena.scrBufs numInputs) args
  | [] => rfl
  | a :: rest => by
    dsimp only [evalNativeArgsArena, nativeArgs]
    rw [arenaEvalNativeArg_eq arena numInputs hnum a,
      evalNativeArgsArena_eq arena numInputs hnum rest]

end LeanQbe.T.Native
