/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck

/-!
# Untrusted IR-Level Relocation Hint & Pointer-Table Inference (`RelocInfer`)

Pure, computable, **untrusted** inference helpers over `TFlat` / `Fn` / `Module`:
- `inferBlockHints`: bounded forward fixpoint over `TFlat` computing `BlockHints`
  (`Trie (List RKind)`) for loop / join block parameters. The resulting hints are untrusted
  witnesses passed to the verified single-pass checker `Fn.relocCheck` (`RelocCheck.lean`), which
  guarantees soundness.
- `inferHdrPtrSlots`: untrusted IR scan discovering 8-byte header offsets whose loaded values flow
  into memory addresses (for constructing candidate `StructDesc` pointer-cell tables).

This module is **never** imported by `RelocLockstep.lean` or trusted by any soundness theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-! ## 1. Widening Join on `RKind` for Fast Fixpoint Convergence -/

/-- Widening join of two `RKind`s for untrusted block-parameter hint inference.
Guarantees rapid convergence on loops while preserving `PtrBnd.bnd` slack bounds when possible. -/
def widenJoinRKind (a b : RKind) : RKind :=
  match a.join b with
  | some k =>
      match a, b, k with
      | .ptr r (.bnd lo₁ sl₁), .ptr _ (.bnd lo₂ sl₂), .ptr _ (.bnd lo' sl') =>
          if sl' > sl₁ && sl₁ > 0 then
            .ptr r (if sl₂ ≤ relocSlack then .bnd (min lo₁ lo₂) relocSlack else .unbnd)
          else .ptr r (.bnd lo' sl')
      | .hdr r _ _ _, .hdr _ _ _ _, .hdr _ lo' hi' st' =>
          if lo' == hi' then .hdr r lo' hi' st' else .ptr r (.bnd 0 relocSlack)
      | .scal (.range lo₁ hi₁ _), .scal (.range _ _ _), .scal (.range lo' hi' _) =>
          if (hi' > hi₁ && hi₁ > lo₁) || (lo' < lo₁ && hi₁ > lo₁) then .scal .any
          else k
      | _, _, k => k
  | none =>
      match ptrRegion? a, ptrRegion? b with
      | some r₁, some r₂ => if r₁ == r₂ then .ptr r₁ .unbnd else .scal .any
      | _, _ => .scal .any

/-- Merge a list of observed jump-argument kinds into an existing optional kind list. -/
def mergeArgKinds (prev : Option (List RKind)) (obs : List RKind) : List RKind :=
  match prev with
  | none => obs
  | some cur =>
      if cur.length == obs.length then
        (cur.zip obs).map fun (a, b) => widenJoinRKind a b
      else obs

/-! ## 2. Forward Fixpoint Pass for `BlockHints` -/

def evalArgKinds (nv : Nat) (env : Trie VarInfo) :
    {ts : List Ty} → Tup (Arg K) ts → List RKind
  | [], () => []
  | t :: _, (a, as) =>
      let k := match argInfo nv env t a with
        | some vi => vi.kind
        | none => .scal .any
      k :: evalArgKinds nv env as

def pushInferLabels (cur : BlockHints) :
    List (List Ty) → Nat → List (Nat × List Ty) → List (Nat × List Ty)
  | [], _, acc => acc
  | ts :: rest, hid, acc => pushInferLabels cur rest (hid + 1) ((hid, ts) :: acc)

def lookupInferLabel : List (List (Nat × List Ty)) → Nat → Option (Nat × List Ty)
  | [], _ => none
  | frame :: rest, j =>
      if j < frame.length then listGet? frame j
      else lookupInferLabel rest (j - frame.length)

mutual
/-- Single forward inference pass collecting jump-argument kinds into `acc`, using the exact same
sequential `hid` numbering as `relocCheckFlatAux`. Unreached blocks (`reach = false`) still
advance `hid` faithfully without polluting `acc` with default `.scal .any` edges. -/
def inferFlatPass (cfg : RelocCfg) (sigs : SigLookup) (cur : BlockHints) {rs : List Ty}
    (ls : List (List (Nat × List Ty))) (nv : Nat) (env : Trie VarInfo)
    (reach : Bool) (hid : Nat) (acc : BlockHints) : TFlat rs → Nat × BlockHints
  | .let_ (ts := ts) op k =>
      let vis := match checkOp cfg nv env op with
        | some vis => if vis.length == ts.length then vis else ts.map fun _ => .ofKind (.scal .any)
        | none => ts.map fun _ => .ofKind (.scal .any)
      inferFlatPass cfg sigs cur ls (nv + ts.length) (insertVarInfos env nv vis) reach hid acc k
  | .load t a k =>
      let (resK, env') := match argInfo nv env i64 a with
        | some ai =>
            match checkLoadAddr cfg t ai.kind with
            | some (rk, refK?) => (rk, applyAddrRef env (argLevel? nv a) refK?)
            | none => (.scal (loadScalInfo t), env)
        | none => (.scal (loadScalInfo t), env)
      inferFlatPass cfg sigs cur ls (nv + 1) (env'.insert nv (.ofKind resK)) reach hid acc k
  | .roAddr _ k =>
      inferFlatPass cfg sigs cur ls (nv + 1)
        (env.insert nv (.ofKind (.scal .any))) reach hid acc k
  | .fnAddr _ k =>
      inferFlatPass cfg sigs cur ls (nv + 1)
        (env.insert nv (.ofKind (.scal .any))) reach hid acc k
  | .store (t := t) v a k =>
      let env' := match argInfo nv env t v, argInfo nv env i64 a with
        | some vi, some ai =>
            match checkStoreAddr cfg t vi.kind ai.kind with
            | some refK? => applyAddrRef env (argLevel? nv a) refK?
            | none => env
        | _, _ => env
      inferFlatPass cfg sigs cur ls nv env' reach hid acc k
  | .call f bs _ k _ =>
      let rk := match sigs f with
        | some sig =>
            if sig.retKinds.length == bs.length then sig.retKinds
            else bs.map fun _ => .scal .any
        | none => bs.map fun _ => .scal .any
      inferFlatPass cfg sigs cur ls (nv + bs.length) (insertRKinds env nv rk) reach hid acc k
  | .callTable tbl bs _ _ k =>
      let rk := match inferCallTableRetKinds sigs bs tbl.targets with
        | some ks => ks
        | none => bs.map fun _ => .scal .any
      inferFlatPass cfg sigs cur ls (nv + bs.length) (insertRKinds env nv rk) reach hid acc k
  | .callInd fn bs _ k =>
      let rk := match argInfo nv env i64 fn with
        | some ⟨.codePtr _ _ _ retKs, _, _, _⟩ =>
            if retKs.length == bs.length then retKs else bs.map fun _ => .scal .any
        | _ => bs.map fun _ => .scal .any
      inferFlatPass cfg sigs cur ls (nv + bs.length) (insertRKinds env nv rk) reach hid acc k
  | .stackalloc _ _ _ _ _ => (hid, acc)
  | .jnz c t e =>
      match argInfo nv env .bool c with
      | some ci =>
          let envT := applyBranchRefs env ci.trueRefs
          let envF := applyBranchRefs env ci.falseRefs
          match ci.knownBool with
          | some true => inferFlatPass cfg sigs cur ls nv envT reach hid acc t
          | some false => inferFlatPass cfg sigs cur ls nv envF reach hid acc e
          | none =>
              let (hid1, acc1) := inferFlatPass cfg sigs cur ls nv envT reach hid acc t
              inferFlatPass cfg sigs cur ls nv envF reach hid1 acc1 e
      | none =>
          let (hid1, acc1) := inferFlatPass cfg sigs cur ls nv env reach hid acc t
          inferFlatPass cfg sigs cur ls nv env reach hid1 acc1 e
  | .jump j args =>
      let acc' :=
        if !reach then acc
        else match lookupInferLabel ls j with
          | some (tgtHid, _) =>
              let obs := evalArgKinds nv env args
              acc.insert tgtHid (mergeArgKinds (acc.find? tgtHid) obs)
          | none => acc
      (hid, acc')
  | .ret _ | .exit _ _ | .hlt => (hid, acc)
  | .group (sig := sig) bodies k =>
      let frame := pushInferLabels cur sig hid []
      let ls' := frame :: ls
      let hid₁ := hid + sig.length
      let (hid₂, acc₁) := inferBlocksPass cfg sigs cur ls' nv env reach hid hid₁ acc bodies
      inferFlatPass cfg sigs cur ls' nv env reach hid₂ acc₁ k

def inferBlocksPass (cfg : RelocCfg) (sigs : SigLookup) (cur : BlockHints) {rs : List Ty}
    (ls : List (List (Nat × List Ty))) (nv : Nat) (env : Trie VarInfo) (reach : Bool)
    (hintId curHid : Nat) (acc : BlockHints) : {sig : List (List Ty)} → TBlocks rs sig →
    Nat × BlockHints
  | [], .nil => (curHid, acc)
  | ts :: _, .cons b bs =>
      let (bReach, ks) := match cur.find? hintId with
        | some ks =>
            if ks.length == ts.length then (reach, ks) else (false, ts.map fun _ => .scal .any)
        | none => (false, ts.map fun _ => .scal .any)
      let (nextHid, acc1) := inferFlatPass cfg sigs cur ls (nv + ts.length)
        (insertRKinds env nv ks) bReach curHid acc b
      inferBlocksPass cfg sigs cur ls nv env reach (hintId + 1) nextHid acc1 bs
end

def inferHintsLoop (cfg : RelocCfg) (sigs : SigLookup) {as rs : List Ty}
    (sig : RelocSig) (tf : TFlat rs) : Nat → BlockHints → BlockHints
  | 0, cur => cur
  | fuel + 1, cur =>
      let (_, next) := inferFlatPass cfg sigs cur [] as.length
        (insertRKinds .empty 0 sig.argKinds) true 0 cur tf
      inferHintsLoop cfg sigs (as := as) sig tf fuel next

/-- Untrusted forward fixpoint inferring `BlockHints` for a `TFlat` term. -/
def inferBlockHints (cfg : RelocCfg) (sigs : SigLookup) {as rs : List Ty}
    (sig : RelocSig) (tf : TFlat rs) (rounds : Nat := 6) : BlockHints :=
  inferHintsLoop cfg sigs (as := as) sig tf rounds .empty

/-- Untrusted `BlockHints` inference for a `Func`. -/
def Func.inferBlockHints (cfg : RelocCfg) (sigs : SigLookup) {as rs : List Ty}
    (sig : RelocSig) (f : Func as rs) (rounds : Nat := 6) : BlockHints :=
  LeanQbe.T.inferBlockHints cfg sigs (as := as) sig (reifyFunc f) rounds

/-- Untrusted `BlockHints` inference for a top-level `Fn`. -/
def Fn.inferBlockHints (cfg : RelocCfg) (sigs : SigLookup) (sig : RelocSig)
    (fn : Fn) (rounds : Nat := 6) : BlockHints :=
  fn.body.inferBlockHints cfg sigs sig rounds

/-- Convenience untrusted check: infer `BlockHints` and pass them to the verified `Fn.relocCheck`.
Note: for kernel `t_kernel_rfl` proofs, prefer pre-materialized concrete `BlockHints` tables so
only the single-pass verified checker runs in the kernel. -/
def Fn.relocCheckWithInfer (cfg : RelocCfg) (sigs : SigLookup) (sig : RelocSig)
    (fn : Fn) (rounds : Nat := 6) : Bool :=
  fn.relocCheck cfg sigs (fn.inferBlockHints cfg sigs sig rounds) sig

/-- Infer a per-function `BlockHints` map for every function in `M` listed in `tbl`. -/
def Module.inferHintsMap (cfg : RelocCfg) (tbl : SigTable) (M : Module)
    (rounds : Nat := 6) : List (Sym × BlockHints) :=
  M.fns.filterMap fun fn =>
    (tbl.lookup fn.name).map fun sig =>
      (fn.name, fn.inferBlockHints cfg tbl.lookup sig rounds)

def lookupHintsList (hs : List (Sym × BlockHints)) (f : Sym) : BlockHints :=
  match hs with
  | [] => .empty
  | (nm, h) :: rest => if nm == f then h else lookupHintsList rest f

/-! ## 3. Untrusted Header Pointer-Slot Discovery (`inferHdrPtrSlots`) -/

/-- Simple untrusted provenance tag for discovering 8-byte pointer cells in a header struct. -/
inductive SlotTag where
  | none
  | hdrOff (off : Nat)
  | fromSlot (q : Nat)
  deriving BEq, DecidableEq

def argSlotTag (nv : Nat) (tags : Trie SlotTag) {t : Ty} : Arg K t → SlotTag
  | .var i =>
      if (i : Nat) < nv then
        match tags.find? (nv - 1 - i) with
        | some st => st
        | none => .none
      else .none
  | .imm _ => .none

def insertSlotNones (tags : Trie SlotTag) (nv : Nat) : Nat → Trie SlotTag
  | 0 => tags
  | k + 1 => insertSlotNones (tags.insert nv .none) (nv + 1) k

def addSlotIfNew (q : Nat) (acc : List Nat) : List Nat :=
  if acc.contains q then acc else q :: acc

def scanOpCodeSlotTag (nv : Nat) (tags : Trie SlotTag) :
    {sig rs : List Ty} → OpCode sig rs → Tup (Arg K) sig → Trie SlotTag
  | _, _, .copy _, (a, ()) | _, _, .declassify _, (a, ()) =>
      tags.insert nv (argSlotTag nv tags a)
  | _, _, .add (.bits 64), (a, b, ()) =>
      let t := match argSlotTag nv tags a, b with
        | .hdrOff off, .imm c => .hdrOff (off + c.toNat)
        | .fromSlot q, _ => .fromSlot q
        | _, _ =>
            match a, argSlotTag nv tags b with
            | .imm c, .hdrOff off => .hdrOff (off + c.toNat)
            | _, .fromSlot q => .fromSlot q
            | _, _ => .none
      tags.insert nv t
  | _, _, .sub (.bits 64), (a, b, ()) =>
      let t := match argSlotTag nv tags a, b with
        | .hdrOff off, .imm c => if c.toNat ≤ off then .hdrOff (off - c.toNat) else .none
        | .fromSlot q, _ => .fromSlot q
        | _, _ => .none
      tags.insert nv t
  | _, rs, _, _ => insertSlotNones tags nv rs.length

def scanOpSlotTag (nv : Nat) (tags : Trie SlotTag) {rs : List Ty} (op : Op K rs) : Trie SlotTag :=
  scanOpCodeSlotTag nv tags op.code op.args

mutual
def scanPtrSlotsFlat (hdrSize : Nat) {rs : List Ty}
    (nv : Nat) (tags : Trie SlotTag) (acc : List Nat) : TFlat rs → List Nat
  | .let_ (ts := ts) op k =>
      scanPtrSlotsFlat hdrSize (nv + ts.length) (scanOpSlotTag nv tags op) acc k
  | .roAddr _ k | .fnAddr _ k =>
      scanPtrSlotsFlat hdrSize (nv + 1) (tags.insert nv .none) acc k
  | .load t a k =>
      let atag := argSlotTag nv tags a
      let (resTag, acc') := match atag with
        | .hdrOff off =>
            if t == i64 && off % 8 == 0 && off + 8 ≤ hdrSize then (.fromSlot (off / 8), acc)
            else (.none, acc)
        | .fromSlot q => (.none, addSlotIfNew q acc)
        | .none => (.none, acc)
      scanPtrSlotsFlat hdrSize (nv + 1) (tags.insert nv resTag) acc' k
  | .store _ a k =>
      let acc' := match argSlotTag nv tags a with
        | .fromSlot q => addSlotIfNew q acc
        | _ => acc
      scanPtrSlotsFlat hdrSize nv tags acc' k
  | .call _ bs _ k _ =>
      scanPtrSlotsFlat hdrSize (nv + bs.length) (insertSlotNones tags nv bs.length) acc k
  | .callTable _ bs _ _ k | .callInd _ bs _ k =>
      scanPtrSlotsFlat hdrSize (nv + bs.length) (insertSlotNones tags nv bs.length) acc k
  | .stackalloc _ _ ts body k =>
      let acc1 := scanPtrSlotsFlat hdrSize (nv + 1) (tags.insert nv .none) acc body
      scanPtrSlotsFlat hdrSize (nv + ts.length) (insertSlotNones tags nv ts.length) acc1 k
  | .jnz _ t e =>
      let acc1 := scanPtrSlotsFlat hdrSize nv tags acc t
      scanPtrSlotsFlat hdrSize nv tags acc1 e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => acc
  | .group bodies k =>
      let acc1 := scanPtrSlotsBlocks hdrSize nv tags acc bodies
      scanPtrSlotsFlat hdrSize nv tags acc1 k

def scanPtrSlotsBlocks (hdrSize : Nat) {rs : List Ty}
    (nv : Nat) (tags : Trie SlotTag) (acc : List Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → List Nat
  | [], .nil => acc
  | ts :: _, .cons b bs =>
      let acc1 := scanPtrSlotsFlat hdrSize (nv + ts.length)
        (insertSlotNones tags nv ts.length) acc b
      scanPtrSlotsBlocks hdrSize nv tags acc1 bs
end

/-- Untrusted IR scan discovering 8-byte word indices `q` of a header argument (at parameter
`hdrParamIdx`, default `0`, base offset `hdrBaseOff`, default `0`) whose loaded `i64` values are
used as memory load/store addresses inside `fn`. -/
def Fn.inferHdrPtrSlots (fn : Fn) (hdrSize : Nat)
    (hdrParamIdx : Nat := 0) (hdrBaseOff : Nat := 0) : List Nat :=
  let initTags := (insertSlotNones .empty 0 fn.as.length).insert hdrParamIdx (.hdrOff hdrBaseOff)
  scanPtrSlotsFlat hdrSize fn.as.length initTags [] (reifyFunc fn.body)

end

end LeanQbe.T
