/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Emit

/-!
# Verified Direct QBE IR → RB64 Module Compiler (`LeanQbe.T.FastInterp.RB64.Compile`)

Single-pass pure compiler from `LeanQbe.T.Module` (`TFlat`) directly to `RB64.Prog` with zero
label back-patching:
* `size` / `sizeBlocks` compute exact emitted RB64 instruction counts independent of PCs.
* `reqSlotsTFlat` / `reqSlotsTBlocks` / `fnReqSlots` compute a pure `Nat` upper bound on
  all slots before any `UInt16.ofNat` call (`fnReqSlots fn < 65536`).
* `compileModule` and certified `Task.spawn`-parallel `compileModulePar` validate `M`, emit all
  functions, and assemble `RB64.Prog` with `code.size < 2^32` and `fns.size < 2^32` guards.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.QbeToRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64

mutual
/-- Exact emitted RB64 instruction count for `TFlat rs` under `dctx` (independent of PCs). -/
def size (dctx : DepthCtx) {rs : List Ty} : TFlat rs → Nat
  | .let_ (ts := ts) op k => sizeOp op + size (dctx.pushDepth ts.length) k
  | .load t a k => sizeLoad t a + size (dctx.pushDepth 1) k
  | .store v a k => sizeStore v a + size dctx k
  | .call _ (as := as) bs _ k _ => as.length + 1 + size (dctx.pushDepth bs.length) k
  | .callTable _ (as := as) bs idx _ k =>
    as.length + argImmCost idx + 1 + size (dctx.pushDepth bs.length) k
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ => 1
  | .jnz (.imm true) t _ => size dctx t
  | .jnz (.imm false) _ e => size dctx e
  | .jnz (.var _) t e => 1 + size dctx e + size dctx t
  | .jump j args =>
    match listNatGet? dctx.lbls j with
    | none => 1
    | some savedDepth => sizeJumpMoves dctx.depth savedDepth args
  | .ret vs => sizeRet vs
  | .exit _ _ => 1
  | .hlt => 1
  | .group (sig := sig) bodies k =>
    let dctx' : DepthCtx :=
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls }
    size dctx' k + sizeBlocks dctx' bodies

/-- Exact emitted RB64 instruction count for `TBlocks rs sig`. -/
def sizeBlocks (dctx : DepthCtx) {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons (ts := ts) b bs => size (dctx.pushDepth ts.length) b + sizeBlocks dctx bs
end

mutual
/-- Pure `Nat` upper bound on all slots touched while compiling `TFlat rs`. -/
def reqSlotsTFlat (dctx : DepthCtx) {rs : List Ty} : TFlat rs → Nat
  | .let_ (ts := ts) op k =>
    max (opReqSlots dctx.depth op) (reqSlotsTFlat (dctx.pushDepth ts.length) k)
  | .load _ _ k =>
    max (dctx.depth + 1) (reqSlotsTFlat (dctx.pushDepth 1) k)
  | .store _ _ k =>
    max (dctx.depth + 2) (reqSlotsTFlat dctx k)
  | .call _ (as := as) bs _ k _ =>
    max (dctx.depth + max as.length bs.length) (reqSlotsTFlat (dctx.pushDepth bs.length) k)
  | .callTable _ (as := as) bs idx _ k =>
    max (dctx.depth + max (as.length + argImmCost idx) bs.length)
      (reqSlotsTFlat (dctx.pushDepth bs.length) k)
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ => dctx.depth
  | .jnz (.imm true) t _ => reqSlotsTFlat dctx t
  | .jnz (.imm false) _ e => reqSlotsTFlat dctx e
  | .jnz (.var _) t e => max dctx.depth (max (reqSlotsTFlat dctx e) (reqSlotsTFlat dctx t))
  | .jump j (ts := ts) _ =>
    match listNatGet? dctx.lbls j with
    | none => dctx.depth
    | some savedDepth => max dctx.depth (savedDepth + ts.length) + ts.length
  | .ret _ => dctx.depth + rs.length
  | .exit _ _ => dctx.depth
  | .hlt => dctx.depth
  | .group (sig := sig) bodies k =>
    let dctx' : DepthCtx :=
      { depth := dctx.depth, lbls := pushGroupDepths dctx.depth sig dctx.lbls }
    max (reqSlotsTFlat dctx' k) (reqSlotsTBlocks dctx' bodies)

/-- Pure `Nat` upper bound on slots touched by `TBlocks rs sig`. -/
def reqSlotsTBlocks (dctx : DepthCtx) {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => dctx.depth
  | _, .cons (ts := ts) b bs =>
    max (reqSlotsTFlat (dctx.pushDepth ts.length) b) (reqSlotsTBlocks dctx bs)
end

/-- Pure `Nat` slot requirement for `fn`, checked `< 65536` before any `UInt16.ofNat` call. -/
def fnReqSlots (fn : TFlatFn) : Nat :=
  max fn.as.length (max fn.rs.length (reqSlotsTFlat { depth := fn.as.length, lbls := [] } fn.body))

/-- Collect label PCs for a `group` block list starting at `pc`. -/
def collectGroupLbls {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → List LblInfo → List LblInfo
  | _, .nil, _, acc => acc
  | _, .cons (ts := ts) b bs, pc, acc =>
    let sz := size (dctx'.pushDepth ts.length) b
    let info : LblInfo := ⟨pc, savedDepth, ts.length⟩
    collectGroupLbls dctx' savedDepth bs (pc + sz) (info :: acc)

mutual
/-- Emit RB64 bytecode for `TFlat rs` starting at PC `base`. -/
def emit (base : Nat) (ctx : Ctx) {rs : List Ty} : TFlat rs → List RB64.Instr
  | .let_ (ts := ts) op k =>
    let codeOp := emitOp ctx.depth op
    codeOp ++ emit (base + codeOp.length) (ctx.pushDepth ts.length) k
  | .load t a k =>
    let codeLd := emitLoad ctx.depth t a
    codeLd ++ emit (base + codeLd.length) (ctx.pushDepth 1) k
  | .store v a k =>
    let codeSt := emitStore ctx.depth v a
    codeSt ++ emit (base + codeSt.length) ctx k
  | .call f (as := as) bs args k _ =>
    let pre := emitArgsTo ctx.depth ctx.depth args
    let callIns : RB64.Instr := match lookupFnIdx ctx.fnTable f as bs with
      | some idx => .bcall (UInt32.ofNat idx) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
      | none => .trap
    pre ++ [callIns] ++ emit (base + pre.length + 1) (ctx.pushDepth bs.length) k
  | .callTable tbl (as := as) bs idx args k =>
    let preArgs := emitArgsTo ctx.depth ctx.depth args
    let (preIdx, idxSlot, _) := materializeArg ctx.depth (ctx.depth + as.length) idx
    let callIns : RB64.Instr := match lookupCallTableIdx ctx.ctTable tbl as bs with
      | some tblIdx =>
        .bcallt (UInt32.ofNat tblIdx) idxSlot
          (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
          (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
      | none => .trap
    preArgs ++ preIdx ++ [callIns] ++
      emit (base + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) k
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ => [.trap]
  | .jnz (.imm true) t _ => emit base ctx t
  | .jnz (.imm false) _ e => emit base ctx e
  | .jnz (.var i) t e =>
    let szE := size ctx.toDepth e
    let brIns := RB64.Instr.bnez (slotOf ctx.depth i) (UInt32.ofNat (base + 1 + szE))
    [brIns] ++ emit (base + 1) ctx e ++ emit (base + 1 + szE) ctx t
  | .jump j args =>
    match listLblGet? ctx.lbls j with
    | none => [.trap]
    | some info => emitJumpMoves ctx.depth info.savedDepth info.pc args
  | .ret vs => emitRet ctx.depth vs
  | .exit _ _ => [.trap]
  | .hlt => [.trap]
  | .group (sig := sig) bodies k =>
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let kSize := size dctx' k
    let lbls' := collectGroupLbls dctx' ctx.depth bodies (base + kSize) ctx.lbls
    let ctx' := { ctx with lbls := lbls' }
    emit base ctx' k ++ emitBlocks (base + kSize) ctx' bodies

/-- Emit RB64 bytecode for `TBlocks rs sig` starting at PC `base`. -/
def emitBlocks (base : Nat) (ctx : Ctx) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List RB64.Instr
  | _, .nil => []
  | _, .cons (ts := ts) b bs =>
    let bodyCtx := ctx.pushDepth ts.length
    let codeB := emit base bodyCtx b
    codeB ++ emitBlocks (base + codeB.length) ctx bs
end

/-- Emit RB64 bytecode and `RB64.FnInfo` for one `TFlatFn` at PC offset `entry`.
Checks `fnReqSlots fn < 65536` prior to any `UInt16.ofNat` conversion. -/
def compileTFlatStep (fnTable : List FnEntry) (entry : Nat) (fn : TFlatFn)
    (ctTable : List CallTableKey := []) :
    Except CompileError (Array RB64.Instr × RB64.FnInfo × String) :=
  let numSlots := fnReqSlots fn
  if !(numSlots < 65536) then
    .error (.slotOverflow fn.name)
  else
    let ctx : Ctx := { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable }
    let fnCode := emit entry ctx fn.body
    if !(entry + fnCode.length < 2 ^ 32) then
      .error .codeOverflow
    else
      let info : RB64.FnInfo := {
        entry := UInt32.ofNat entry
        codeLen := UInt32.ofNat fnCode.length
        arity := UInt16.ofNat fn.as.length
        retCount := UInt16.ofNat fn.rs.length
        numSlots := UInt16.ofNat numSlots
      }
      .ok (fnCode.toArray, info, fn.name)

/-- Compile a list of validated `TFlatFn` definitions sequentially into `RB64.Prog`. -/
def compileTFlatFnsLoop (fnTable : List FnEntry) (ctTable : List CallTableKey := [])
    (callTables : Array (Array UInt32) := #[]) :
    List TFlatFn → Array RB64.Instr → Array RB64.FnInfo → Array String →
    Except CompileError RB64.Prog
  | [], codeAcc, infoAcc, nameAcc =>
    if !(codeAcc.size < 2 ^ 32 && infoAcc.size < 2 ^ 32 && callTables.size < 2 ^ 32) then
      .error .codeOverflow
    else
      .ok { code := codeAcc, fns := infoAcc, fnNames := nameAcc, callTables := callTables }
  | fn :: rest, codeAcc, infoAcc, nameAcc =>
    match compileTFlatStep fnTable codeAcc.size fn ctTable with
    | .error e => .error e
    | .ok (codeArr, info, nm) =>
      compileTFlatFnsLoop fnTable ctTable callTables rest
        (codeAcc ++ codeArr) (infoAcc.push info) (nameAcc.push nm)

/-- Compile pre-reified `TFlatFn` functions directly to `RB64.Prog` (`0` `reifyFunc` calls). -/
def compileFlat (externs : List Extern) (fns : List TFlatFn) : Except CompileError RB64.Prog :=
  if !externs.isEmpty then
    .error (.hasExterns (externs.map (·.name)))
  else if !checkTFlatNamesNodup externs fns then
    .error .duplicateFnNames
  else
    let sigs := fns.map tflatFnSig
    match checkTFlatFns sigs fns with
    | .error e => .error e
    | .ok () =>
      let fnTable := fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
      let ctKeys := collectFnsCallTables fns
      let callTables := resolveCallTables fnTable ctKeys
      compileTFlatFnsLoop fnTable ctKeys callTables fns #[] #[] #[]

/-- Compile a `LeanQbe.T.Module` directly to `RB64.Prog` (`1x reifyFunc` per function). -/
def compileModule (M : Module) : Except CompileError RB64.Prog :=
  if !M.externs.isEmpty then
    .error (.hasExterns (M.externs.map (·.name)))
  else if !M.checkNamesNodup then
    .error .duplicateFnNames
  else
    let sigs := M.fns.map Fn.sig
    match reifyCheckFns sigs M.fns with
    | .error e => .error e
    | .ok flatFns =>
      let fnTable := flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
      let ctKeys := collectFnsCallTables flatFns
      let callTables := resolveCallTables fnTable ctKeys
      compileTFlatFnsLoop fnTable ctKeys callTables flatFns #[] #[] #[]

/-! ## Certified Parallel Compilation (`compileModulePar`) -/

universe u v

/-- Input element for certified parallel list mapping. -/
structure ParItem {α : Type u} (xs : List α) where
  idx : Nat
  elem : α
  hMem : xs[idx]? = some elem

/-- Worker output element for certified parallel list mapping. -/
structure ParDone {α : Type u} {β : Type v} (xs : List α) (g : α → β) where
  idx : Nat
  out : β
  hOut : xs[idx]?.map g = some out

theorem drop_head_eq_getElem? {α : Type u} (xs : List α) (k : Nat) (y : α)
    (ys : List α) (h : xs.drop k = y :: ys) : xs[k]? = some y := by
  have h0 : (xs.drop k)[0]? = some y := by rw [h]; rfl
  simpa [List.getElem?_drop] using h0

theorem drop_tail_step {α : Type u} (xs : List α) (k : Nat) (y : α) (ys : List α)
    (h : xs.drop k = y :: ys) : xs.drop (k + 1) = ys := by
  have h1 : (xs.drop k).tail = ys := by rw [h]; rfl
  simpa [List.tail_drop] using h1

def groupStrided {α : Type u} (xs : List α) (kBucket : Nat) (hk : 0 < kBucket) :
    (k : Nat) → (ys : List α) → xs.drop k = ys →
    Array (Array (ParItem xs)) → Array (Array (ParItem xs))
  | _, [], _, buckets => buckets
  | k, y :: ys, hDrop, buckets =>
    let item : ParItem xs := ⟨k, y, drop_head_eq_getElem? xs k y ys hDrop⟩
    groupStrided xs kBucket hk (k + 1) ys (drop_tail_step xs k y ys hDrop)
      (buckets.modify (k % kBucket) (·.push item))

def rebuildParList {α : Type u} {β : Type v} (xs : List α) (g : α → β)
    (slots : Array (Option (ParDone xs g))) :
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
          rw [List.getElem?_eq_getElem hLt, Option.map_some] at hSome
          exact (Option.some.inj hSome).symm
        · rfl
      · rfl
    have hCons : outVal :: acc = (xs.drop i).map g := by
      rw [hOutVal, hAcc, ← List.map_cons, List.getElem_cons_drop hLt]
    rebuildParList xs g slots i (Nat.le_of_lt hLt) (outVal :: acc) hCons

/-- Certified M1-clean parallel list map returning `{ ys // ys = xs.map g }`. -/
def parMapListCert {α : Type u} {β : Type v} (workers threshold : Nat) (g : α → β)
    (xs : List α) : { ys : List β // ys = xs.map g } :=
  if workers ≤ 1 || xs.length < threshold then
    ⟨xs.map g, rfl⟩
  else
    let hk : 0 < max 1 workers := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 workers)
    let buckets :=
      groupStrided xs (max 1 workers) hk 0 xs rfl (Array.replicate (max 1 workers) #[])
    let tasks := buckets.map fun (b : Array (ParItem xs)) =>
      Task.spawn fun () =>
        b.map fun (item : ParItem xs) =>
          (⟨item.idx, g item.elem, by rw [item.hMem, Option.map_some]⟩ : ParDone xs g)
    let slots := Id.run do
      let mut out : Array (Option (ParDone xs g)) := Array.replicate xs.length none
      for t in tasks do
        for d in t.get do
          out := out.setIfInBounds d.idx (some d)
      return out
    rebuildParList xs g slots xs.length (Nat.le_refl _) [] (by simp)

/-- Reify, validate, and compute emitted RB64 code size for one function. -/
def checkAndSizeFn (sigs : List SigEntry) (fn : Fn) : Except CompileError (TFlatFn × Nat) :=
  match reifyCheckFnErr sigs fn with
  | .error e => .error e
  | .ok ff => .ok (ff, size { depth := ff.as.length, lbls := [] } ff.body)

/-- Prefix-sum validated function sizes into entry PCs. -/
def checkPass1Seq :
    List (Except CompileError (TFlatFn × Nat)) → Nat →
    Except CompileError (List TFlatFn × List (TFlatFn × Nat) × Nat)
  | [], cur => .ok ([], [], cur)
  | .error e :: _, _ => .error e
  | .ok (ff, sz) :: rest, cur =>
    match checkPass1Seq rest (cur + sz) with
    | .error e => .error e
    | .ok (ffs, ents, tot) => .ok (ff :: ffs, (ff, cur) :: ents, tot)

/-- Fold parallel pass-2 per-function results into `RB64.Prog`. -/
def foldPass2Seq (callTables : Array (Array UInt32) := #[]) :
    List (Except CompileError (Array RB64.Instr × RB64.FnInfo × String)) →
    Array RB64.Instr → Array RB64.FnInfo → Array String → Except CompileError RB64.Prog
  | [], codeAcc, infoAcc, nameAcc =>
    if !(codeAcc.size < 2 ^ 32 && infoAcc.size < 2 ^ 32 && callTables.size < 2 ^ 32) then
      .error .codeOverflow
    else
      .ok { code := codeAcc, fns := infoAcc, fnNames := nameAcc, callTables := callTables }
  | .error e :: _, _, _, _ => .error e
  | .ok (codeArr, info, nm) :: rest, codeAcc, infoAcc, nameAcc =>
    foldPass2Seq callTables rest (codeAcc ++ codeArr) (infoAcc.push info) (nameAcc.push nm)

/-- Parallel two-pass QBE → RB64 compiler matching `compileModule M` (`<= std3` provable). -/
def compileModulePar (M : Module) (workers : Nat := 24) (threshold : Nat := 16) :
    Except CompileError RB64.Prog :=
  if !M.externs.isEmpty then
    .error (.hasExterns (M.externs.map (·.name)))
  else if !M.checkNamesNodup then
    .error .duplicateFnNames
  else if workers ≤ 1 || M.fns.length < threshold then
    compileModule M
  else
    let sigs := M.fns.map Fn.sig
    let pass1 := parMapListCert workers threshold (checkAndSizeFn sigs) M.fns
    match checkPass1Seq pass1.1 0 with
    | .error e => .error e
    | .ok (flatFns, fnEntries, totCode) =>
      let fnTable := flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
      let ctKeys := collectFnsCallTables flatFns
      let callTables := resolveCallTables fnTable ctKeys
      let pass2 := parMapListCert workers threshold
        (fun (p : TFlatFn × Nat) => compileTFlatStep fnTable p.2 p.1 ctKeys) fnEntries
      foldPass2Seq callTables pass2.1 (Array.mkEmpty totCode)
        (Array.mkEmpty M.fns.length) (Array.mkEmpty M.fns.length)

end LeanQbe.T.FastInterp.QbeToRB64
