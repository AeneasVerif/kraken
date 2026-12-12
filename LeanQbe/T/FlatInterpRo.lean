/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatInterp
public import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Unified SLRO + Open-World Indirect-Call + StackAlloc Interpreter (`FlatInterpRo`)

Leaf module (keeping `FlatInterp.lean < 2,500` LOC) providing the unified fuel-indexed interpreter
`interpCoreRo` supporting simultaneously:
* `.roAddr sym k` via `ro.addr sym`,
* `.fnAddr sym k` via `cm.addrOfSym sym` (matching `ro.codeAddr`),
* `.load` over `roLoadMem ro.mem m` (`ro.mem.union m`) and `.store` strictly on mutable `m`,
* `.stackalloc` via `nextGuestSp` checking disjointness against BOTH `m` AND `ro.mem` (`P1-12`!),
* `.callInd fn args k` dispatching either to an internal module function via `cm.symOfAddr pc` +
  `lookupFn M f as bs` or to an external/JIT host callback via `cm.nativeAt pc : OpenNativeFn`.

All soundness theorems (`interpCoreRo_sound`, `interpFuncRoFull_sound`,
`interpModuleRoFull_sound`) prove `wpRoInd` implies `InterpOk` using strictly `<= std3` axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace LeanQbe.T

open Std Std.ExtHashMap

/-! ## 1. Open-World Native Callback & Harvard Code Map -/

/-- Signature-indexed external/JIT native callback callable through `.callInd`. -/
public abbrev OpenNativeFn : Type :=
  (as bs : List Ty) → Tup Val as → Mem 64 → Option (InterpResult bs)

/-- Runtime Harvard code map for `interpCoreRo`, linking symbol names ↔ 64-bit code addresses
and optional open-world native/JIT callbacks. -/
public structure RoCodeMap where
  addrOfSym : Sym → Option (BitVec 64)
  symOfAddr : BitVec 64 → Option Sym
  nativeAt : BitVec 64 → Option OpenNativeFn := fun _ => none

/-- Empty code map with no mapped code symbols or native callbacks. -/
@[expose] public def RoCodeMap.empty : RoCodeMap where
  addrOfSym _ := none
  symOfAddr _ := none
  nativeAt _ := none

/-- Build a canonical 8-byte-aligned high-bit-sentinel code map for all functions in `M`
(`0x8000_0000_0000_0000 ||| (idx <<< 3)`), matching `FastInterp`/`RB64` code handles. -/
@[expose] public def RoCodeMap.ofModule (M : Module)
    (nativeAt : BitVec 64 → Option OpenNativeFn := fun _ => none) : RoCodeMap :=
  let tag : UInt64 := 0x8000000000000000
  let entries : List (Sym × BitVec 64) :=
    (M.fns.zipIdx).map fun (fn, idx) =>
      (fn.name, (tag ||| (UInt64.ofNat idx <<< 3)).toBitVec)
  { addrOfSym := fun s => (entries.find? (·.1 == s)).map Prod.snd
    symOfAddr := fun p => (entries.find? (·.2 == p)).map Prod.fst
    nativeAt }

/-! ## 2. Unified `interpCoreRo` Execution Engine -/

/-- Unified core fuel-indexed interpreter supporting `.roAddr`, `.fnAddr`, `.load`/`roLoadMem`,
`.store` (rejecting writes to `.rodata`), `.stackalloc` with `P1-12` `ro.mem` disjointness,
`.call`, `.callTable`, and open-world `.callInd`. -/
@[expose] public def interpCoreRo (M : Module) (ro : RoState) (cm : RoCodeMap) (sp : Nat)
    (fuel : Nat) (doneSig? : Option (List Ty)) {rs : List Ty}
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : CoreResult rs :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match evalOp vs op with
      | some r => interpCoreRo M ro cm sp fuel doneSig? ls (pushTup r vs) k m
      | none => .ub
    | .roAddr sym k =>
      match ro.addr sym with
      | some p => interpCoreRo M ro cm sp fuel doneSig? ls (⟨i64, p⟩ :: vs) k m
      | none => .ub
    | .fnAddr sym k =>
      match cm.addrOfSym sym with
      | some p => interpCoreRo M ro cm sp fuel doneSig? ls (⟨i64, p⟩ :: vs) k m
      | none => .ub
    | .load t a k =>
      match evalArg vs a with
      | some a_val =>
        match loadVal (roLoadMem ro.mem m) t a_val with
        | some v => interpCoreRo M ro cm sp fuel doneSig? ls (⟨t, v⟩ :: vs) k m
        | none => .ub
      | none => .ub
    | .store (t := t) v a k =>
      match evalArg vs v, evalArg vs a with
      | some v_val, some a_val =>
        match m.loadInt a_val t.bytes with
        | some _ => interpCoreRo M ro cm sp fuel doneSig? ls vs k (storeMem m t a_val v_val)
        | none => .ub
      | _, _ => .ub
    | .call f (as := as) bs args k _ =>
      match evalArgs vs args with
      | some vargs =>
        match lookupFn M f as bs with
        | some calleeBody =>
          let calleeTf := reifyFunc calleeBody
          match interpCoreRo M ro cm sp fuel none [] (pushTup vargs []) calleeTf m with
          | .ok rets m' => interpCoreRo M ro cm sp fuel doneSig? ls (pushTup rets vs) k m'
          | .done _ _ _ => .ub
          | .outOfFuel => .outOfFuel
          | .ub => .ub
          | .exit sym eargs m' => .exit sym eargs m'
        | none => .ub
      | none => .ub
    | .callTable tbl (as := as) bs idx args k =>
      match evalArg vs idx, evalArgs vs args with
      | some vidx, some vargs =>
        match tbl.targets[vidx.toNat]? with
        | some f =>
          match lookupFn M f as bs with
          | some calleeBody =>
            let calleeTf := reifyFunc calleeBody
            match interpCoreRo M ro cm sp fuel none [] (pushTup vargs []) calleeTf m with
            | .ok rets m' => interpCoreRo M ro cm sp fuel doneSig? ls (pushTup rets vs) k m'
            | .done _ _ _ => .ub
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m' => .exit sym eargs m'
          | none => .ub
        | none => .ub
      | _, _ => .ub
    | .callInd fn (as := as) bs args k =>
      match evalArg vs fn, evalArgs vs args with
      | some pc, some vargs =>
        match cm.symOfAddr pc with
        | some f =>
          match lookupFn M f as bs with
          | some calleeBody =>
            let calleeTf := reifyFunc calleeBody
            match interpCoreRo M ro cm sp fuel none [] (pushTup vargs []) calleeTf m with
            | .ok rets m' => interpCoreRo M ro cm sp fuel doneSig? ls (pushTup rets vs) k m'
            | .done _ _ _ => .ub
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m' => .exit sym eargs m'
          | none => .ub
        | none =>
          match cm.nativeAt pc with
          | some extFn =>
            match extFn as bs vargs m with
            | some (.ok rets m') => interpCoreRo M ro cm sp fuel doneSig? ls (pushTup rets vs) k m'
            | some .outOfFuel => .outOfFuel
            | some .ub => .ub
            | some (.exit sym eargs m') => .exit sym eargs m'
            | none => .ub
          | none => .ub
      | _, _ => .ub
    | .stackalloc size align ts body k =>
      if checkStackAllocOk size align then
        match nextGuestSp sp size with
        | some (sp', p) =>
          if memRangeFree m p size && memRangeFree ro.mem p size then
            let m_all := m.union ((List.replicate size (0 : UInt8)).At p)
            match interpCoreRo M ro cm sp' fuel (some ts) [] (⟨i64, p⟩ :: vs) body m_all with
            | .done ts' vargs m_out =>
              match listTyDecEq ts' ts with
              | isTrue hts =>
                let vargs' : Tup Val ts := hts ▸ vargs
                interpCoreRo M ro cm sp fuel doneSig? ls (pushTup vargs' vs) k
                  (freeMemRange m_out p size)
              | isFalse _ => .ub
            | .ok rets m_out => .ok rets (freeMemRange m_out p size)
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m_out => .exit sym eargs (freeMemRange m_out p size)
          else .outOfFuel
        | none => .outOfFuel
      else .ub
    | .jnz c t e =>
      match evalArg vs c with
      | some true => interpCoreRo M ro cm sp fuel doneSig? ls vs t m
      | some false => interpCoreRo M ro cm sp fuel doneSig? ls vs e m
      | none => .ub
    | .jump (ts := ts) j args =>
      match evalArgs vs args with
      | some vargs =>
        match lookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            let vargs' : Tup Val ts' := hts ▸ vargs
            interpCoreRo M ro cm sp fuel doneSig? ls_tgt (pushTup vargs' vs_tgt) b m
          | isFalse _ => .ub
        | none =>
          match doneSig? with
          | some ts_done =>
            if j == frameEntriesCount ls then
              match listTyDecEq ts_done ts with
              | isTrue hts => .done ts_done (hts ▸ vargs) m
              | isFalse _ => .ub
            else .ub
          | none => .ub
      | none => .ub
    | .ret vs' =>
      match evalArgs vs vs' with
      | some rets => .ok rets m
      | none => .ub
    | .exit f args =>
      match evalArgs vs args with
      | some eargs => .exit f eargs m
      | none => .ub
    | .hlt => .ub
    | .group bodies k =>
      let frame := GroupFrame.ofTBlocks bodies vs
      interpCoreRo M ro cm sp fuel doneSig? (frame :: ls) vs k m

/-- Top-level `TFlat` execution under unified SLRO + code map + guest stack. -/
@[expose] public def interpFlatRoFull (M : Module) (ro : RoState) (cm : RoCodeMap)
    (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) (sp : Nat := defaultGuestSp) : InterpResult rs :=
  (interpCoreRo M ro cm sp fuel none ls vs tf m).toInterpResult

/-- Top-level `Func` execution under unified SLRO + code map + guest stack. -/
@[expose] public def interpFuncRoFull (M : Module) (ro : RoState) (cm : RoCodeMap)
    (fuel : Nat) {as rs : List Ty} (f : Func as rs) (args : Tup Val as) (m : Mem 64)
    (sp : Nat := defaultGuestSp) : InterpResult rs :=
  interpFlatRoFull M ro cm fuel [] (pushTup args []) (reifyFunc f) m sp

/-- Top-level module execution from `entry` under unified SLRO + code map + guest stack. -/
@[expose] public def interpModuleRoFull (M : Module) (ro : RoState) (cm : RoCodeMap)
    (fuel : Nat) (entry : Sym) (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (sp : Nat := defaultGuestSp) : InterpResult rs :=
  match lookupFn M entry as rs with
  | some f => interpFuncRoFull M ro cm fuel f args m sp
  | none => .ub

/-- Pack `M.rodata` with resolved `.fnPtr`/`.roPtr` relocations under `RoCodeMap.ofModule M`
and execute `entry`. -/
@[expose] public def interpModuleRoFullAuto (M : Module) (fuel : Nat) (entry : Sym)
    (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (base : BitVec 64 := 0x1000#64) (sp : Nat := defaultGuestSp)
    (nativeAt : BitVec 64 → Option OpenNativeFn := fun _ => none) : InterpResult rs :=
  let cm := RoCodeMap.ofModule M nativeAt
  match packRodataAt base cm.addrOfSym M.rodata with
  | .ok ro => interpModuleRoFull M ro cm fuel entry as rs args m sp
  | .error _ => .ub

/-! ## 3. Soundness Proofs (`wpRoInd` → `CoreOk` / `InterpOk`) -/

/-- Direct-call soundness predicate for `Γ` under `(M, ro, Ψ)`. -/
@[expose] public def ModuleEnvSoundRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (M : Module) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (P : Post bs) (E : XPost),
    Γ f as bs xs m P E →
    ∃ (fnBody : Func as bs),
      lookupFn M f as bs = some fnBody ∧
      wpRoInd ro Γ Ψ P E (denote Val Cont (reifyFunc fnBody) (pushTup xs []) []) m

/-- Harvard code-map soundness predicate connecting `(ro, cm)` to `Ψ` across internal module
functions and open-world native callbacks. -/
public structure CodeMapSound (M : Module) (ro : RoState) (cm : RoCodeMap)
    (Γ : Env) (Ψ : CodeSpecEnv) : Prop where
  addrAgree : ∀ sym p, ro.codeAddr sym = some p → cm.addrOfSym sym = some p
  callSound :
    ∀ (pc : BitVec 64) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (P : Post bs) (E : XPost),
      Ψ pc as bs xs m P E →
      (∃ f fnBody, cm.symOfAddr pc = some f ∧ lookupFn M f as bs = some fnBody ∧
        wpRoInd ro Γ Ψ P E (denote Val Cont (reifyFunc fnBody) (pushTup xs []) []) m) ∨
      (cm.symOfAddr pc = none ∧ ∃ extFn res, cm.nativeAt pc = some extFn ∧
        extFn as bs xs m = some res ∧ InterpOk P E res)

private def doneSigOfRo : Option ((ts : List Ty) × Cont ts) → Option (List Ty)
  | none => none
  | some ⟨ts, _⟩ => some ts

private def doneBaseOfRo : Option ((ts : List Ty) × Cont ts) → List ((ts : List Ty) × Cont ts)
  | none => []
  | some p => [p]

private def mkJsRoAt (M : Module) (ro : RoState) (cm : RoCodeMap) (sp : Nat) (fuel : Nat)
    {rs : List Ty} (Q : Post rs) (X : XPost) (doneOpt : Option ((ts : List Ty) × Cont ts))
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) : Tup Cont sig :=
  match sig, bodies with
  | [], .nil => ()
  | _ :: _, .cons b bs =>
      (fun xs m' => ∀ f ≤ fuel,
        CoreOk Q X doneOpt
          (interpCoreRo M ro cm sp f (doneSigOfRo doneOpt) frame_ls (pushTup xs vs) b m'),
       mkJsRoAt M ro cm sp fuel Q X doneOpt bs frame_ls vs)

private inductive FrameEntriesRelRoAt (M : Module) (ro : RoState) (cm : RoCodeMap) (sp : Nat)
    (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    (doneOpt : Option ((ts : List Ty) × Cont ts))
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((ts : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f ≤ fuel, ∀ xs m', J xs m' →
        CoreOk Q X doneOpt
          (interpCoreRo M ro cm sp f (doneSigOfRo doneOpt) ls_tgt (pushTup xs vs_saved) b m')) →
      FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved entries seg →
      FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved
        (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem frameEntriesRelRoAt_mono {M : Module} {ro : RoState} {cm : RoCodeMap}
    {sp fuel fuel' : Nat} (hle : fuel ≤ fuel') {rs : List Ty} {Q : Post rs} {X : XPost}
    {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRelRoAt M ro cm sp fuel' Q X doneOpt ls_tgt vs_saved entries seg) :
    FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

private theorem frameEntriesRelRoAt_append {M : Module} {ro : RoState} {cm : RoCodeMap}
    {sp fuel : Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
    {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved e1 s1)
    (h2 : FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved e2 s2) :
    FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem frameEntriesRelRoAt_ofTBlocks (M : Module) (ro : RoState) (cm : RoCodeMap)
    (sp fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    (doneOpt : Option ((ts : List Ty) × Cont ts))
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt frame_ls vs
      (pushTBlocks bodies []) (pushTup (mkJsRoAt M ro cm sp fuel Q X doneOpt bodies frame_ls vs) [])
  | [], .nil => .nil
  | ts :: _, .cons b bs => by
    change FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt frame_ls vs
      (pushTBlocks bs [⟨ts, b⟩])
      (pushTup (mkJsRoAt M ro cm sp fuel Q X doneOpt bs frame_ls vs) [⟨ts, _⟩])
    rw [pushTBlocks_append bs [⟨ts, b⟩],
      pushTup_append (mkJsRoAt M ro cm sp fuel Q X doneOpt bs frame_ls vs) [⟨ts, _⟩]]
    exact frameEntriesRelRoAt_append
      (frameEntriesRelRoAt_ofTBlocks M ro cm sp fuel Q X doneOpt frame_ls vs bs)
      (.cons b _ (fun f hf xs m' hj => hj f hf) .nil)

private theorem frameEntriesRelRoAt_length {M : Module} {ro : RoState} {cm : RoCodeMap}
    {sp fuel : Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
    {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem frameEntriesRelRoAt_listGet? {M : Module} {ro : RoState} {cm : RoCodeMap}
    {sp fuel : Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
    {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
          ∃ h : ts = ts', ∀ f ≤ fuel, ∀ xs m', (h ▸ J) xs m' →
            CoreOk Q X doneOpt
              (interpCoreRo M ro cm sp f (doneSigOfRo doneOpt) ls_tgt (pushTup xs vs_saved) b m')
      | none, none => True
      | _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons b J hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact frameEntriesRelRoAt_listGet? hrest idx

private inductive FramesRelRoAt (M : Module) (ro : RoState) (cm : RoCodeMap) (sp : Nat)
    (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    (doneOpt : Option ((ts : List Ty) × Cont ts)) :
    List (GroupFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FramesRelRoAt M ro cm sp fuel Q X doneOpt [] (doneBaseOfRo doneOpt)
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg : List ((ts : List Ty) × Cont ts)) (ls_d' : List ((ts : List Ty) × Cont ts)) :
      FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt (frame :: rest) frame.vs frame.entries seg →
      FramesRelRoAt M ro cm sp fuel Q X doneOpt rest ls_d' →
      FramesRelRoAt M ro cm sp fuel Q X doneOpt (frame :: rest) (seg ++ ls_d')

private theorem framesRelRoAt_mono {M : Module} {ro : RoState} {cm : RoCodeMap}
    {sp fuel fuel' : Nat} (hle : fuel ≤ fuel') {rs : List Ty} {Q : Post rs} {X : XPost}
    {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : FramesRelRoAt M ro cm sp fuel' Q X doneOpt ls_i ls_d) :
    FramesRelRoAt M ro cm sp fuel Q X doneOpt ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hEntries _ ih =>
    exact .cons frame rest seg ls_d' (frameEntriesRelRoAt_mono hle hEntries) ih

private theorem framesRelRoAt_lookup {M : Module} {ro : RoState} {cm : RoCodeMap}
    {sp fuel : Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
    {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : FramesRelRoAt M ro cm sp fuel Q X doneOpt ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
    lookupL ls_d ts j = some j' →
    (∃ b vs_tgt ls_tgt,
      lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
      (∀ f ≤ fuel, ∀ xs m', j' xs m' →
        CoreOk Q X doneOpt
          (interpCoreRo M ro cm sp f (doneSigOfRo doneOpt) ls_tgt (pushTup xs vs_tgt) b m'))) ∨
    (∃ d : Cont ts, doneOpt = some ⟨ts, d⟩ ∧ lookupLabel ls_i j = none ∧
      j = frameEntriesCount ls_i ∧ ∀ xs m', j' xs m' → d xs m') := by
  induction hrel with
  | nil =>
    intro ts j j' hj
    cases doneOpt with
    | none => dsimp only [doneBaseOfRo, lookupL, listGet?] at hj; contradiction
    | some p =>
      rcases p with ⟨ts_d, d⟩
      cases j with
      | zero =>
        dsimp only [doneBaseOfRo, lookupL, listGet?, castListTy] at hj
        revert hj
        cases h_dec : listTyDecEq ts_d ts with
        | isFalse _ => intro hj; contradiction
        | isTrue heq =>
          subst heq; intro hj; cases hj
          exact Or.inr ⟨d, rfl, rfl, rfl, fun _ _ h => h⟩
      | succ _ => dsimp only [doneBaseOfRo, lookupL, listGet?] at hj; contradiction
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j j' hj
    have hlen : frame.entries.length = seg.length := frameEntriesRelRoAt_length hEntries
    dsimp only [lookupLabel, frameEntriesCount]
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte]
      have hj_lt_seg : j < seg.length := hlen ▸ hj_lt
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j hj_lt_seg] at hj
      have hget := frameEntriesRelRoAt_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; contradiction
        | some _ => rw [hg1, hg2] at hget; contradiction
      | some entry =>
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hget; contradiction
        | some entry' =>
          rcases entry with ⟨ts_e, b⟩; rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2] at hget; rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj; dsimp only [lookupL, castListTy] at hj; revert hj
          cases h_dec : listTyDecEq ts_e ts with
          | isTrue heq =>
            intro hj; cases hj; cases heq
            exact Or.inl ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
          | isFalse _ => intro hj; contradiction
    · simp only [hj_lt, ↓reduceIte]
      have hle_seg : seg.length ≤ j := by rw [← hlen]; exact Nat.le_of_not_lt hj_lt
      dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j hle_seg] at hj
      rw [hlen]
      rcases ih ts (j - seg.length) j' hj with hL | hR
      · exact Or.inl hL
      · rcases hR with ⟨d, hd, hnone, hcnt, hjd⟩
        exact Or.inr ⟨d, hd, hnone, by omega, hjd⟩

private theorem closedRoInd_of_mkJsRoAt (M : Module) (ro : RoState) (cm : RoCodeMap)
    (sp fuel : Nat) {rs : List Ty} (Γ : Env) (Ψ : CodeSpecEnv)
    (Q : Post rs) (X : XPost) (doneOpt : Option ((ts : List Ty) × Cont ts))
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (ls_d' : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (hIH : ∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (m' : Mem 64),
      wpRoInd ro Γ Ψ Q X (denote Val Cont b (pushTup xs vs) ls_d') m' →
      ∀ f ≤ fuel,
        CoreOk Q X doneOpt
          (interpCoreRo M ro cm sp f (doneSigOfRo doneOpt) frame_ls (pushTup xs vs) b m')) →
    ClosedRoInd ro Γ Ψ Q X
      (denoteB Val Cont bodies vs ls_d')
      (mkJsRoAt M ro cm sp fuel Q X doneOpt bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hIH => by
    dsimp only [denoteB, ClosedRoInd, mkJsRoAt]
    exact ⟨fun xs m' hwp f hf => hIH b xs m' hwp f hf,
      closedRoInd_of_mkJsRoAt M ro cm sp fuel Γ Ψ Q X doneOpt frame_ls vs ls_d' bs hIH⟩

private theorem memRangeFree_iff_ro (m : Mem 64) (p : BitVec 64) :
    ∀ n : Nat, memRangeFree m p n = true ↔ ∀ i < n, p + BitVec.ofNat 64 i ∉ m
  | 0 => by simp [memRangeFree]
  | n + 1 => by
    have hnot (k : BitVec 64) : (!m.contains k) = true ↔ k ∉ m := by
      rw [Std.ExtHashMap.mem_iff_contains]
      cases m.contains k <;> decide
    simp only [memRangeFree, Bool.and_eq_true, hnot, memRangeFree_iff_ro m p n]
    constructor
    · rintro ⟨hn, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hn
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private theorem sep_of_memRangeFree_ro {m : Mem 64} {p : BitVec 64} {size : Nat}
    (hfree : memRangeFree m p size = true) :
    (Std.ExtHashMap.sep (Eq m) (bytes p (List.replicate size (0 : UInt8))))
      (m.union ((List.replicate size (0 : UInt8)).At p)) := by
  have hnot := (memRangeFree_iff_ro m p size).mp hfree
  refine sep_iff.mpr ⟨m, (List.replicate size (0 : UInt8)).At p, rfl, ?_, rfl, rfl⟩
  apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, mem_At_iff,
    List.length_replicate] at ha
  obtain ⟨hm, i, hi, rfl⟩ := ha
  exact hnot i hi hm

private theorem inter_empty_of_memRangeFree_ro {roMem : Mem 64} {p : BitVec 64} {size : Nat}
    (hfree : memRangeFree roMem p size = true) :
    ((List.replicate size (0 : UInt8)).At p).inter roMem = ∅ := by
  have hnot := (memRangeFree_iff_ro roMem p size).mp hfree
  apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, mem_At_iff,
    List.length_replicate] at ha
  obtain ⟨⟨i, hi, rfl⟩, hro⟩ := ha
  exact hnot i hi hro

private theorem getElem?_freeMemRange_ro (m : Mem 64) (p a : BitVec 64) :
    ∀ n : Nat,
      (freeMemRange m p n)[a]? =
        if ∃ i < n, a = p + BitVec.ofNat 64 i then none else m[a]?
  | 0 => by simp [freeMemRange]
  | n + 1 => by
    dsimp only [freeMemRange]
    rw [Std.ExtHashMap.getElem?_erase]
    by_cases heq : a = p + BitVec.ofNat 64 n
    · subst heq
      have hpr : ∃ i < n + 1, p + BitVec.ofNat 64 n = p + BitVec.ofNat 64 i :=
        ⟨n, Nat.lt_succ_self n, rfl⟩
      simp only [beq_self_eq_true, ↓reduceIte, hpr]
    · have hne : (p + BitVec.ofNat 64 n == a) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm heq)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, getElem?_freeMemRange_ro m p a n]
      have hiff : (∃ i < n + 1, a = p + BitVec.ofNat 64 i) ↔
          (∃ i < n, a = p + BitVec.ofNat 64 i) := by
        constructor
        · rintro ⟨i, hi, hia⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact ⟨i, h, hia⟩
          · exact absurd hia heq
        · rintro ⟨i, hi, hia⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hia⟩
      simp only [hiff]

private theorem freeMemRange_of_sep_region_ro {P : Mem 64 → Prop} {p : BitVec 64}
    {size : Nat} {m_out : Mem 64}
    (h : (Std.ExtHashMap.sep P (region p size)) m_out) :
    P (freeMemRange m_out p size) := by
  obtain ⟨m₁, f, hu, hi, hp, bs, hlen, rfl⟩ := sep_iff.mp h
  suffices h_eq : freeMemRange m_out p size = m₁ by rwa [h_eq]
  apply Std.ExtHashMap.ext_getElem?
  intro a
  rw [getElem?_freeMemRange_ro]
  have hdom : (∃ i < size, a = p + BitVec.ofNat 64 i) ↔ a ∈ bs.At p := by
    rw [mem_At_iff, hlen]
  by_cases ha : a ∈ bs.At p
  · simp only [hdom.mpr ha, ↓reduceIte]
    have hd := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hi a
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hd
    exact (Std.ExtHashMap.getElem?_eq_none (fun hm => hd ⟨hm, ha⟩)).symm
  · have hna : ¬ ∃ i < size, a = p + BitVec.ofNat 64 i := fun h' => ha (hdom.mp h')
    simp only [hna, ↓reduceIte, ← hu, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union_of_not_mem_right ha]

private theorem nextGuestSp_aligned_ro {sp size align sp' : Nat} {p : BitVec 64}
    (hsp : nextGuestSp sp size = some (sp', p)) (hok : StackAllocOk size align) :
    aligned p align := by
  dsimp only [nextGuestSp] at hsp
  split at hsp
  · rename_i hle
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
    cases hsp
    have hlt : ((sp - size) / 16) * 16 < 2 ^ 64 := by omega
    dsimp only [aligned]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hok.2.1 (Nat.dvd_mul_left 16 _))
  · cases hsp

private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h

/-- Core soundness theorem for `interpCoreRo`: `wpRoInd` implies `CoreOk` across `.roAddr`,
`.fnAddr`, `.load`/`roLoadMem`, `.store`, `.call`, `.callTable`, open-world `.callInd`, and
`.stackalloc` (discharging `P1-12` `(bs.At p).inter ro.mem = ∅` from `memRangeFree ro.mem`). -/
private theorem interpCoreRo_sound_aux (M : Module) (ro : RoState) (cm : RoCodeMap)
    (Γ : Env) (Ψ : CodeSpecEnv)
    (hEnv : ModuleEnvSoundRoInd ro Γ Ψ M) (hCm : CodeMapSound M ro cm Γ Ψ) :
    (fuel : Nat) → ∀ (sp : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
      (doneOpt : Option ((ts : List Ty) × Cont ts))
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      FramesRelRoAt M ro cm sp fuel Q X doneOpt ls_i ls_d →
      wpRoInd ro Γ Ψ Q X (denote Val Cont tf vs ls_d) m →
      CoreOk Q X doneOpt (interpCoreRo M ro cm sp fuel (doneSigOfRo doneOpt) ls_i vs tf m) := by
  intro fuel_init
  induction fuel_init using nat_strong_ind with
  | h fuel_cur ih =>
    intro sp rs Q X doneOpt ls_i ls_d vs tf m hrel hwp
    cases fuel_cur with
    | zero => dsimp only [interpCoreRo, CoreOk]
    | succ fuel =>
      have hle_fuel : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hrel_fuel := framesRelRoAt_mono hle_fuel hrel
      have hlt_fuel : fuel < fuel + 1 := Nat.lt_succ_self fuel
      cases tf with
      | let_ op k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs op.args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wpRoInd] at hwp
          have heval_args : evalArgs vs op.args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨res, heval_op, hwp_k⟩
          have heval : evalOp vs op = some res := by
            dsimp only [evalOp]; rw [heval_args]; exact heval_op
          dsimp only [interpCoreRo]; rw [heval]; dsimp only
          exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup res vs) k m hrel_fuel hwp_k
      | roAddr sym k =>
        dsimp only [denote, wpRoInd] at hwp
        rcases hwp with ⟨p, hp, hwp_k⟩
        dsimp only [interpCoreRo]; rw [hp]; dsimp only
        exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (⟨i64, p⟩ :: vs) k m hrel_fuel hwp_k
      | fnAddr sym k =>
        dsimp only [denote, wpRoInd] at hwp
        rcases hwp with ⟨p, hp, hwp_k⟩
        have hcm := hCm.addrAgree sym p hp
        dsimp only [interpCoreRo]; rw [hcm]; dsimp only
        exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (⟨i64, p⟩ :: vs) k m hrel_fuel hwp_k
      | load t a k =>
        dsimp only [denote] at hwp
        cases ha : denoteArg vs a with
        | none => rw [ha] at hwp; exact False.elim hwp
        | some da =>
          rw [ha] at hwp; dsimp only [wpRoInd] at hwp
          rcases hwp with ⟨v, hload, hwp_k⟩
          have heval_a : evalArg vs a = some da.val := evalArg_of_denoteArg ha
          dsimp only [interpCoreRo]; rw [heval_a]; dsimp only; rw [hload]; dsimp only
          exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (⟨t, v⟩ :: vs) k m hrel_fuel hwp_k
      | store v a k =>
        dsimp only [denote] at hwp
        cases hv : denoteArg vs v with
        | none => rw [hv] at hwp; exact False.elim hwp
        | some dv =>
          cases ha : denoteArg vs a with
          | none => rw [hv, ha] at hwp; exact False.elim hwp
          | some da =>
            rw [hv, ha] at hwp; dsimp only [wpRoInd] at hwp
            rcases hwp with ⟨⟨i, hload_int⟩, hwp_k⟩
            have heval_v : evalArg vs v = some dv.val := evalArg_of_denoteArg hv
            have heval_a : evalArg vs a = some da.val := evalArg_of_denoteArg ha
            dsimp only [interpCoreRo]; rw [heval_v, heval_a]; dsimp only; rw [hload_int]; dsimp only
            exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d vs k
              (storeMem m _ da.val dv.val) hrel_fuel hwp_k
      | call f bs args k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wpRoInd] at hwp
          rcases hwp with ⟨P, E, hΓ, hP, hE⟩
          have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeBody, hlook, hwp_callee⟩
          have hcall_sound :=
            ih fuel hlt_fuel sp P E none [] [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m .nil hwp_callee
          dsimp only [doneSigOfRo] at hcall_sound
          dsimp only [interpCoreRo]; rw [heval_args, hlook]; dsimp only
          cases hres : interpCoreRo M ro cm sp fuel none [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m with
          | ok rets m' =>
            rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound
            exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup rets vs) k m' hrel_fuel
              (hP rets m' hcall_sound)
          | done _ _ _ => rw [hres] at hcall_sound; exact False.elim hcall_sound
          | outOfFuel => dsimp only [CoreOk]
          | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
          | exit sym eargs m' =>
            rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound ⊢
            exact hE sym _ eargs m' hcall_sound
      | callTable tbl bs idx args k =>
        dsimp only [denote] at hwp
        cases hidx : denoteArg vs idx with
        | none => rw [hidx] at hwp; exact False.elim hwp
        | some didx =>
          cases hargs : denoteArgs vs args with
          | none => rw [hidx, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hidx, hargs] at hwp; dsimp only [wpRoInd] at hwp
            rcases hwp with ⟨f, hf, P, E, hΓ, hP, hE⟩
            have heval_idx : evalArg vs idx = some didx.val := evalArg_of_denoteArg hidx
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeBody, hlook, hwp_callee⟩
            have hcall_sound :=
              ih fuel hlt_fuel sp P E none [] [] (pushTup (vals dargs) [])
                (reifyFunc calleeBody) m .nil hwp_callee
            dsimp only [doneSigOfRo] at hcall_sound
            dsimp only [interpCoreRo]; rw [heval_idx, heval_args]; dsimp only
            rw [hf]; dsimp only; rw [hlook]; dsimp only
            cases hres : interpCoreRo M ro cm sp fuel none [] (pushTup (vals dargs) [])
                (reifyFunc calleeBody) m with
            | ok rets m' =>
              rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound
              exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup rets vs) k m' hrel_fuel
                (hP rets m' hcall_sound)
            | done _ _ _ => rw [hres] at hcall_sound; exact False.elim hcall_sound
            | outOfFuel => dsimp only [CoreOk]
            | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
            | exit sym eargs m' =>
              rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound ⊢
              exact hE sym _ eargs m' hcall_sound
      | callInd fn bs args k =>
        dsimp only [denote] at hwp
        cases hfn : denoteArg vs fn with
        | none => rw [hfn] at hwp; exact False.elim hwp
        | some dfn =>
          cases hargs : denoteArgs vs args with
          | none => rw [hfn, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hfn, hargs] at hwp; dsimp only [wpRoInd] at hwp
            rcases hwp with ⟨P, E, hΨ, hP, hE⟩
            have heval_fn : evalArg vs fn = some dfn.val := evalArg_of_denoteArg hfn
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            dsimp only [interpCoreRo]; rw [heval_fn, heval_args]; dsimp only
            rcases hCm.callSound dfn.val _ bs (vals dargs) m P E hΨ with
              ⟨f, calleeBody, hsym, hlook, hwp_callee⟩ | ⟨hnone, extFn, res, hnat, hext, hok⟩
            · rw [hsym]; dsimp only; rw [hlook]; dsimp only
              have hcall_sound :=
                ih fuel hlt_fuel sp P E none [] [] (pushTup (vals dargs) [])
                  (reifyFunc calleeBody) m .nil hwp_callee
              dsimp only [doneSigOfRo] at hcall_sound
              cases hres : interpCoreRo M ro cm sp fuel none [] (pushTup (vals dargs) [])
                  (reifyFunc calleeBody) m with
              | ok rets m' =>
                rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound
                exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup rets vs) k m' hrel_fuel
                  (hP rets m' hcall_sound)
              | done _ _ _ => rw [hres] at hcall_sound; exact False.elim hcall_sound
              | outOfFuel => dsimp only [CoreOk]
              | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
              | exit sym eargs m' =>
                rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound ⊢
                exact hE sym _ eargs m' hcall_sound
            · rw [hnone]; dsimp only; rw [hnat]; dsimp only; rw [hext]
              cases res with
              | ok rets m' =>
                dsimp only [InterpOk] at hok
                exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup rets vs) k m' hrel_fuel
                  (hP rets m' hok)
              | outOfFuel => dsimp only [CoreOk]
              | ub => exact False.elim hok
              | exit sym eargs m' =>
                dsimp only [InterpOk] at hok; dsimp only [CoreOk]
                exact hE sym _ eargs m' hok
      | stackalloc size align ts body k =>
        dsimp only [denote, wpRoInd] at hwp
        rcases hwp with ⟨hok, hbody_all⟩
        have hchk : checkStackAllocOk size align = true := checkStackAllocOk_iff.mpr hok
        dsimp only [interpCoreRo]; rw [hchk]; simp only [↓reduceIte]
        cases hsp : nextGuestSp sp size with
        | none => dsimp only [CoreOk]
        | some spPair =>
          rcases spPair with ⟨sp', p⟩
          dsimp only
          cases hfree : memRangeFree m p size with
          | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, CoreOk]
          | true =>
            cases hfreeRo : memRangeFree ro.mem p size with
            | false => simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, CoreOk]
            | true =>
              simp only [Bool.and_self, ↓reduceIte]
              have hal : aligned p align := nextGuestSp_aligned_ro hsp hok
              have hlen : (List.replicate size (0 : UInt8)).length = size :=
                List.length_replicate
              have hdisjRo : ((List.replicate size (0 : UInt8)).At p).inter ro.mem = ∅ :=
                inter_empty_of_memRangeFree_ro hfreeRo
              have hsep : (Std.ExtHashMap.sep (Eq m)
                  (bytes p (List.replicate size (0 : UInt8))))
                  (m.union ((List.replicate size (0 : UInt8)).At p)) :=
                sep_of_memRangeFree_ro hfree
              let doneC : Cont ts := fun res m_out =>
                ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
                  wpRoInd ro Γ Ψ Q X (denote Val Cont k (pushTup res vs) ls_d) m'
              have hwp_body := hbody_all p (List.replicate size (0 : UInt8))
                hal hlen hdisjRo _ hsep doneC (fun _ _ hx => hx)
              have hbody_sound :=
                ih fuel hlt_fuel sp'
                  (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
                  (fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
                  (some ⟨ts, doneC⟩) [] [⟨ts, doneC⟩] (⟨i64, p⟩ :: vs) body
                  (m.union ((List.replicate size (0 : UInt8)).At p)) .nil hwp_body
              dsimp only [doneSigOfRo] at hbody_sound
              cases hres : interpCoreRo M ro cm sp' fuel (some ts) [] (⟨i64, p⟩ :: vs) body
                  (m.union ((List.replicate size (0 : UInt8)).At p)) with
              | done ts' vargs m_out =>
                rw [hres] at hbody_sound
                dsimp only [CoreOk] at hbody_sound
                rcases hbody_sound with ⟨hts, m', hm', hwp_k⟩
                subst hts
                dsimp only
                cases hdec : listTyDecEq ts' ts' with
                | isFalse hne => exact absurd rfl hne
                | isTrue heq =>
                  dsimp only
                  have hm_eq : freeMemRange m_out p size = m' :=
                    (freeMemRange_of_sep_region_ro hm').symm
                  rw [hm_eq]
                  exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup vargs vs) k m'
                    hrel_fuel hwp_k
              | ok rets m_out =>
                rw [hres] at hbody_sound; dsimp only [CoreOk] at hbody_sound ⊢
                rcases hbody_sound with ⟨m', hm', hq⟩
                have hm_eq : freeMemRange m_out p size = m' :=
                  (freeMemRange_of_sep_region_ro hm').symm
                rwa [hm_eq]
              | outOfFuel => dsimp only [CoreOk]
              | ub => rw [hres] at hbody_sound; exact False.elim hbody_sound
              | exit sym eargs m_out =>
                rw [hres] at hbody_sound; dsimp only [CoreOk] at hbody_sound ⊢
                exact freeMemRange_of_sep_region_ro hbody_sound
      | jnz c t e =>
        dsimp only [denote] at hwp
        cases hc : denoteArg vs c with
        | none => rw [hc] at hwp; exact False.elim hwp
        | some dc =>
          rw [hc] at hwp; dsimp only [wpRoInd] at hwp
          have heval_c : evalArg vs c = some dc.val := evalArg_of_denoteArg hc
          dsimp only [interpCoreRo]; rw [heval_c]
          cases hval : dc.val with
          | true => exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d vs t m hrel_fuel (hwp.1 hval)
          | false => exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d vs e m hrel_fuel (hwp.2 hval)
      | jump j args =>
        dsimp only [denote] at hwp
        cases hj : lookupL ls_d _ j with
        | none => rw [hj] at hwp; exact False.elim hwp
        | some j' =>
          cases hargs : denoteArgs vs args with
          | none => rw [hj, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hj, hargs] at hwp; dsimp only [wpRoInd] at hwp
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            dsimp only [interpCoreRo]; rw [heval_args]; dsimp only
            rcases framesRelRoAt_lookup hrel _ j j' hj with
              ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩ | ⟨d, hdone, hnone, hcnt, hjd⟩
            · rw [hlook]; dsimp only
              cases hdec : listTyDecEq _ _ with
              | isTrue heq => cases heq; dsimp only; exact hcont fuel hle_fuel (vals dargs) m hwp
              | isFalse hne => exact absurd rfl hne
            · rw [hnone]; dsimp only
              rw [hdone]; dsimp only [doneSigOfRo]
              simp only [hcnt, beq_self_eq_true, ↓reduceIte]
              cases hdec : listTyDecEq _ _ with
              | isTrue heq =>
                cases heq; dsimp only [CoreOk]
                exact ⟨rfl, hjd (vals dargs) m hwp⟩
              | isFalse hne => exact absurd rfl hne
      | ret vs' =>
        dsimp only [denote] at hwp
        cases hvs' : denoteArgs vs vs' with
        | none => rw [hvs'] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hvs'] at hwp; dsimp only [wpRoInd] at hwp
          dsimp only [interpCoreRo]; rw [evalArgs_of_denoteArgs hvs']; exact hwp
      | exit f args =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wpRoInd] at hwp
          dsimp only [interpCoreRo]; rw [evalArgs_of_denoteArgs hargs]; exact hwp
      | hlt => exact False.elim hwp
      | group bodies k =>
        dsimp only [denote, wpRoInd] at hwp
        let frame := GroupFrame.ofTBlocks bodies vs
        let Js := mkJsRoAt M ro cm sp fuel Q X doneOpt bodies (frame :: ls_i) vs
        have hrel_frame : FrameEntriesRelRoAt M ro cm sp fuel Q X doneOpt (frame :: ls_i) vs
            (pushTBlocks bodies []) (pushTup Js []) :=
          frameEntriesRelRoAt_ofTBlocks M ro cm sp fuel Q X doneOpt (frame :: ls_i) vs bodies
        have hrel' : FramesRelRoAt M ro cm sp fuel Q X doneOpt (frame :: ls_i)
            (pushTup Js ls_d) := by
          rw [pushTup_append Js ls_d]
          exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel_fuel
        have hclosed : ClosedRoInd ro Γ Ψ Q X
            (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js := by
          apply closedRoInd_of_mkJsRoAt M ro cm sp fuel Γ Ψ Q X doneOpt (frame :: ls_i) vs
            (pushTup Js ls_d) bodies
          intro ts b' xs' m' hwp_b f hf
          have hrel_f := framesRelRoAt_mono hf hrel'
          have hlt_f : f < fuel + 1 := Nat.lt_succ_of_le (Nat.le_trans hf (Nat.le_refl fuel))
          exact ih f hlt_f sp Q X doneOpt (frame :: ls_i) (pushTup Js ls_d)
            (pushTup xs' vs) b' m' hrel_f hwp_b
        dsimp only [interpCoreRo]
        exact ih fuel hlt_fuel sp Q X doneOpt (frame :: ls_i) (pushTup Js ls_d) vs k m
          hrel' (hwp Js hclosed)

private theorem interpOk_toInterpResult {rs : List Ty} {Q : Post rs} {X : XPost}
    {r : CoreResult rs} (h : CoreOk Q X none r) : InterpOk Q X r.toInterpResult := by
  cases r with
  | ok res m' => exact h
  | done _ _ _ => exact False.elim h
  | outOfFuel => trivial
  | ub => exact False.elim h
  | exit f args m' => exact h

/-- Top-level soundness for `interpFuncRoFull`: `Func.wpRoInd` implies `InterpOk`. -/
public theorem interpFuncRoFull_sound (M : Module) (ro : RoState) (cm : RoCodeMap)
    (Γ : Env) (Ψ : CodeSpecEnv)
    (hEnv : ModuleEnvSoundRoInd ro Γ Ψ M) (hCm : CodeMapSound M ro cm Γ Ψ)
    {as rs : List Ty} (f : Func as rs) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hf : f.Wf)
    (hwp : Func.wpRoInd ro Γ Ψ f args m Q X) (fuel : Nat) (sp : Nat := defaultGuestSp) :
    InterpOk Q X (interpFuncRoFull M ro cm fuel f args m sp) := by
  have hrenorm := (Func.renorm_wpRoInd_iff hf args m Q X).mpr hwp
  dsimp only [Func.wpRoInd, Func.renorm, denoteFunc] at hrenorm
  exact interpOk_toInterpResult
    (interpCoreRo_sound_aux M ro cm Γ Ψ hEnv hCm fuel sp Q X none [] []
      (pushTup args []) (reifyFunc f) m .nil hrenorm)

/-- Top-level soundness for `interpModuleRoFull`: `Func.wpRoInd` implies `InterpOk`. -/
public theorem interpModuleRoFull_sound (M : Module) (ro : RoState) (cm : RoCodeMap)
    (Γ : Env) (Ψ : CodeSpecEnv)
    (hEnv : ModuleEnvSoundRoInd ro Γ Ψ M) (hCm : CodeMapSound M ro cm Γ Ψ)
    (entry : Sym) (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (fnBody : Func as rs)
    (hlook : lookupFn M entry as rs = some fnBody)
    (hWf : fnBody.Wf) (hwp : Func.wpRoInd ro Γ Ψ fnBody args m Q X)
    (fuel : Nat) (sp : Nat := defaultGuestSp) :
    InterpOk Q X (interpModuleRoFull M ro cm fuel entry as rs args m sp) := by
  dsimp only [interpModuleRoFull]
  rw [hlook]
  exact interpFuncRoFull_sound M ro cm Γ Ψ hEnv hCm fnBody args m Q X hWf hwp fuel sp

end LeanQbe.T
