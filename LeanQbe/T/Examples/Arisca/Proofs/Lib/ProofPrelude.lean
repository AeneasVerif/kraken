/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import Lean.Elab.Command
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# ARiSCA FrameCalc V2 Proof Prelude (`Arisca.Proofs.Lib.ProofPrelude`)

Single import for ARiSCA WP proof modules providing:
1. Re-export of `FrameCalc`, `Std.C0`, `C0Stepper`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp}`,
   `FcFields`, `WnfTactics` (`wnf_omega`), `C0Grind` (`c0_grind`, `c0_bv_bit_grind`), and
   `Arisca.Proofs.Lib.{Ctx, Sem, Arith}`.
2. Opaque `c0_record_bytes!` (`Spec.ArCtx`) ↔ `ArCtxState` commuting setter & round-trip bridges
   (`toArCtx_set_*`, `toArCtxState_set_*`, `[scoped grind]`) — never unfolding `ArCtx.At`.
3. Automatic `[scoped framecalc]` unpack/repack rules for `arCtxMem`, `arrayPad`, `aigArraysMem`,
   `netTablesMem`, `gateScratchMem`, `rsMem`, `tMem`, `qMem`, and `rMem`, plus targeted
   embedded-array focus bridges (`arCtxMem_eq_tables`, `arCtxMem_eq_gate`) for symbolic indexing.

Recommended file header for ARiSCA proof modules:
```lean
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true
```
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec

/-! ## 1. `ArCtxLengthsOk` & `toArCtx` / `toArCtxState` `[scoped grind]` Pack -/

attribute [scoped grind =] toArCtxState_toArCtx toArCtx_toArCtxState

public theorem sep_has_pure_l {P : Prop} {A B : Mem 64 → Prop}
    (hf : ∀ m', A m' → P) : ∀ m, (A ⋆ B) m → P :=
  fun _ hm => let ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; hf m1 h1

public theorem sep_has_pure_r {P : Prop} {A B : Mem 64 → Prop}
    (hf : ∀ m', B m' → P) : ∀ m, (A ⋆ B) m → P :=
  fun _ hm => let ⟨_, m2, _, _, _, h2⟩ := sep_iff.mp hm; hf m2 h2

public theorem arCtxMem_has_lengths (cx : BitVec 64) (s : ArCtxState) :
    ∀ m, arCtxMem cx s m → ArCtxLengthsOk s :=
  fun _ hm => hm.1

public meta section

open Lean Elab Meta Tactic

private partial def extractArCtxLengthsFn? (pred : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let p := pred.consumeMData
  if p.isAppOfArity ``arCtxMem 2 then
    let cx := p.getArg! 0
    let s := p.getArg! 1
    let prop := Lean.mkApp (Lean.mkConst ``ArCtxLengthsOk) s
    let fn := Lean.mkApp2 (Lean.mkConst ``arCtxMem_has_lengths) cx s
    return some (prop, fn)
  if p.isAppOf ``Std.ExtHashMap.sep && p.getAppNumArgs ≥ 2 then
    let n := p.getAppNumArgs
    let a := p.getArg! (n - 2)
    let b := p.getArg! (n - 1)
    if let some (prop, fnA) ← extractArCtxLengthsFn? a then
      let fn ← Lean.Meta.mkAppOptM ``sep_has_pure_l #[some prop, some a, some b, some fnA]
      return some (prop, fn)
    if let some (prop, fnB) ← extractArCtxLengthsFn? b then
      let fn ← Lean.Meta.mkAppOptM ``sep_has_pure_r #[some prop, some a, some b, some fnB]
      return some (prop, fn)
  return none

syntax (name := tacArCtxLengths) "ar_ctx_lengths" : tactic

@[tactic tacArCtxLengths]
def evalArCtxLengths : Tactic := fun _ =>
  Lean.Elab.Tactic.withMainContext do
    let mut g ← Lean.Elab.Tactic.getMainGoal
    let mut idx : Nat := 0
    for d in (← Lean.getLCtx) do
      if d.isImplementationDetail then continue
      let ty := (← Lean.instantiateMVars d.type).consumeMData
      if ty.isApp then
        if let some (prop, fn) ← extractArCtxLengthsFn? ty.appFn! then
          let mArg := ty.appArg!
          try
            let pf := Lean.mkApp2 fn mArg d.toExpr
            if ← Lean.Meta.isDefEq (← Lean.Meta.inferType pf) prop then
              let nm := Lean.Name.mkSimple s!"_ar_hl_{idx}"
              idx := idx + 1
              let g1 ← g.assert nm prop pf
              let (_, g2) ← g1.intro1P
              g := g2
          catch _ => pure ()
    Lean.Elab.Tactic.setGoals [g]
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      first
      | assumption
      | exact arCtxLengthsOk_toArCtxState _
      | (simp only [arCtxLengthsOk_iff, zeroArCtxState,
           List.length_set, List.length_replicate] at *
         repeat constructor <;> first | assumption | omega | decide)))

private def isHeavyForOmega (ty : Lean.Expr) : Bool :=
  let t := ty.consumeMData
  (t.isForall && t.bindingBody!.hasLooseBVars) ||
  Option.isSome (t.find? fun e =>
    match e with
    | .const nm _ =>
      nm == ``Mem || nm == ``arCtxMem || nm == ``ArCtxState ||
      nm == ``ArCtxLengthsOk || nm == ``array || nm == ``array64 ||
      nm == ``SigOk || nm == ``LeanQbe.T.wp || nm == ``LeanQbe.T.Func.wp ||
      nm.getString! == "MasksOk" || nm.getString! == "MergeProdInv" ||
      nm.getString! == "strictIncBelow"
    | _ => false)

scoped elab "fast_omega" : tactic => withMainContext do
  let mut g1 ← getMainGoal
  let ty ← instantiateMVars (← g1.getType)
  let lctx ← getLCtx
  for d in lctx.decls.toList.reverse do
    if let some d := d then
      if !d.isImplementationDetail then
        if (d.isLet && !ty.containsFVar d.fvarId) ||
            ((← isProp d.type) && isHeavyForOmega d.type) then
          if let some g2 ← observing? (g1.clear d.fvarId) then
            g1 := g2
  Lean.Elab.Tactic.replaceMainGoal [g1]
  evalTactic (← `(tactic| omega))

scoped elab "fast_ptr_omega" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let mut g1 := g
  for d in (← getLCtx) do
    if !d.isImplementationDetail && !ty.containsFVar d.fvarId then
      if let some g2 ← observing? (g1.clear d.fvarId) then
        g1 := g2
  Lean.Elab.Tactic.replaceMainGoal [g1]
  evalTactic (← `(tactic| ((try dsimp only); try omega)))

scoped elab "subst_set_eqs" : tactic => do
  let mut progress := true
  while progress do
    progress := ← (← getMainGoal).withContext do
      for d in (← getLCtx) do
        if !d.isImplementationDetail then
          if let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? then
            if lhs.isFVar && rhs.isAppOf ``List.set then
              if let some g' ← observing? (Lean.Meta.subst (← getMainGoal) d.fvarId) then
                replaceMainGoal [g']
                return true
      return false

end

scoped macro "c0_omega" : tactic =>
  `(tactic| c0_grind [FC.C0Stepper.normIdx_toNat_OfNat])

public theorem ar_wp_jnz_true {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t f) m :=
  ⟨fun _ => ht, fun hf => (by cases hc.symm.trans hf)⟩

public theorem ar_wp_jnz_false {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = false) (hf : wp Γ Q X f m) :
    wp Γ Q X (.jnz c t f) m :=
  ⟨fun ht => (by cases hc.symm.trans ht), fun _ => hf⟩

public theorem ar_wp_jnz_bool {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {t f : Expr Val Cont rs} {m : Mem 64} (ok : Bool)
    (hF : ok = false → wp Γ Q X f m) (hT : ok = true → wp Γ Q X t m) :
    wp Γ Q X (.jnz (Arg.var ok) t f) m := by
  cases ok
  · exact ar_wp_jnz_false rfl (hF rfl)
  · exact ar_wp_jnz_true rfl (hT rfl)

public theorem ar_wp_ult_branch {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a b : Arg Val i32} {va vb : BitVec 32} {t f : Expr Val Cont rs} {m : Mem 64}
    (ha : a.val = va) (hb : b.val = vb)
    (ht : va.toNat < vb.toNat → wp Γ Q X t m)
    (hf : ¬ va.toNat < vb.toNat → wp Γ Q X f m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.1) t f) m := by
  apply FC.Head.head_wp_cmp_bits ha hb
  by_cases h : va.toNat < vb.toNat
  · exact ar_wp_jnz_true (by
      dsimp only [Arg.val]; rw [evalBits_ult_eq_decide]; exact decide_eq_true h) (ht h)
  · exact ar_wp_jnz_false (by
      dsimp only [Arg.val]; rw [evalBits_ult_eq_decide]; exact decide_eq_false h) (hf h)

@[scoped grind →] public theorem arCtxLengthsOk_of_mem {cx : BitVec 64} {s : ArCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arCtxMem cx s ⋆ R) m) : ArCtxLengthsOk s :=
  arCtxMem_lengths hm

@[scoped grind →] public theorem arCtxLengthsOk_of_mem_single {cx : BitVec 64} {s : ArCtxState}
    {m : Mem 64} (hm : arCtxMem cx s m) : ArCtxLengthsOk s :=
  hm.1

@[scoped grind →] public theorem arCtxLengthsOk_g_lmask {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.g_lmask.length = 6 := h.g_lmask
@[scoped grind →] public theorem arCtxLengthsOk_g_tin {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.g_tin.length = 3 := h.g_tin
@[scoped grind →] public theorem arCtxLengthsOk_g_tto {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.g_tto.length = 2 := h.g_tto
@[scoped grind →] public theorem arCtxLengthsOk_tm {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.tm.length = 2 := h.tm
@[scoped grind →] public theorem arCtxLengthsOk_ts {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.ts.length = 2 := h.ts
@[scoped grind →] public theorem arCtxLengthsOk_tl {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.tl.length = 2 := h.tl
@[scoped grind →] public theorem arCtxLengthsOk_th {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.th.length = 2 := h.th
@[scoped grind →] public theorem arCtxLengthsOk_pool {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.pool.length = 2 := h.pool
@[scoped grind →] public theorem arCtxLengthsOk_g_outs {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.g_outs.length = 2 := h.g_outs
@[scoped grind →] public theorem arCtxLengthsOk_g_innet {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.g_innet.length = 3 := h.g_innet
@[scoped grind →] public theorem arCtxLengthsOk_g_inneg {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.g_inneg.length = 3 := h.g_inneg
@[scoped grind →] public theorem arCtxLengthsOk_g_lnode {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.g_lnode.length = 6 := h.g_lnode
@[scoped grind →] public theorem arCtxLengthsOk_g_vs {s : ArCtxState} (h : ArCtxLengthsOk s) :
    s.g_vs.length = 4 := h.g_vs

/-! ## 2. Opaque `ArCtx.set_*` ↔ `ArCtxState` Commuting Bridges (All 91 Fields) -/

local elab "emit_arctx_setter_bridges!" : command => do
  let u64Scalars := #[
    "w", "wlen", "top", "mlo", "mhi", "aig", "aig_pad", "olit", "art", "nw", "pos",
    "bind", "in_net", "out_ref", "rule_off", "rule_n", "partner", "flipped",
    "stk_n", "stk_p", "memo_n", "memo_v", "dense", "gsy", "gcl", "gch",
    "rs_m", "rs_l", "rs_h", "rs_pool", "rs_ptop", "rs_pcap",
    "ptop", "pcap", "qm", "qs", "ql", "qh",
    "ix", "ix2", "bx", "vq_off", "vq", "vq_skip",
    "rm", "rm2", "rl", "rh", "rl2", "rh2", "rpool", "rpcap",
    "cur_rm", "cur_rl", "cur_rh", "cur_rp"
  ]
  let u32Scalars := #[
    "n_out", "M", "I", "A", "O", "spec", "n_in", "n_nets", "n_gates", "n_cones", "n_main",
    "rs_n", "rs_cap", "tc", "tn", "tcap", "pc", "qn", "qcap", "rcap", "cur_nr", "pad_end"
  ]
  let arrFields : Array (String × Nat × Nat) := #[
    ("g_lmask", 64, 6), ("g_tin", 64, 3), ("g_tto", 64, 2),
    ("tm", 64, 2), ("ts", 64, 2), ("tl", 64, 2), ("th", 64, 2), ("pool", 64, 2),
    ("g_outs", 32, 2), ("g_innet", 32, 3), ("g_inneg", 32, 3), ("g_lnode", 32, 6), ("g_vs", 32, 4)
  ]
  let mut cmds : Array String := #[]
  for (fs, w) in #[(u64Scalars, 64), (u32Scalars, 32)] do
    for f in fs do
      cmds := cmds.push <|
        s!"@[simp, scoped grind =] public theorem toArCtx_set_{f} " ++
        s!"(s : ArCtxState) (v : BitVec {w}) : " ++
        s!"s.toArCtx.set_{f} v = (\{ s with {f} := v }).toArCtx := rfl"
      cmds := cmds.push <|
        s!"@[simp, scoped grind =] public theorem toArCtxState_set_{f} " ++
        s!"(r : ArCtx) (v : BitVec {w}) : " ++
        s!"toArCtxState (r.set_{f} v) = \{ toArCtxState r with {f} := v } := rfl"
  for (f, w, n) in arrFields do
    cmds := cmds.push <|
      s!"@[simp, scoped grind =] public theorem toArCtxState_set_{f} (r : ArCtx) " ++
      s!"(a : FC.C0Arr (BitVec {w}) {n}) : " ++
      s!"toArCtxState (r.set_{f} a) = \{ toArCtxState r with {f} := a.toList } := rfl"
    cmds := cmds.push <|
      s!"@[simp, scoped grind =] public theorem toArCtx_set_{f}_elem (s : ArCtxState) " ++
      s!"(i : Nat) (v : BitVec {w}) (h : s.{f}.length = {n}) : " ++
      s!"s.toArCtx.set_{f} ((mkC0Arr {n} 0#{w} s.{f}).set i v) = " ++
      s!"(\{ s with {f} := s.{f}.set i v }).toArCtx := by " ++
      s!"dsimp only [ArCtxState.toArCtx, ArCtx.set_{f}]; rw [← mkC0Arr_set {n} 0#{w} s.{f} i v h]"
  for cmd in cmds do
    match Lean.Parser.runParserCategory (← Lean.getEnv) `command cmd "<arctx_bridges>" with
    | .ok stx => Lean.Elab.Command.elabCommand stx
    | .error err => throwError "emit_arctx_setter_bridges!: {err}\n{cmd}"

emit_arctx_setter_bridges!

/-! ## 3. Automatic `FrameCalc` Rules for `arCtxMem` & Composite Slabs -/

@[scoped framecalc ←]
public theorem fc_arCtxMem_bwd (cx : BitVec 64) (s : ArCtxState)
    (hl : ArCtxLengthsOk s := by ar_ctx_lengths) (m : Mem 64)
    (hm : bytes cx s.toArCtx.toBytes m) :
    arCtxMem cx s m :=
  arCtxMem_of_bytes_rule cx s hl m hm

@[scoped framecalc ←]
public theorem fc_arCtxMem_bwd_toState (cx : BitVec 64) (r : ArCtx)
    (m : Mem 64) (hm : bytes cx r.toBytes m) :
    arCtxMem cx (toArCtxState r) m := by
  rw [arCtxMem_eq_bytes (arCtxLengthsOk_toArCtxState r), toArCtx_toArCtxState]
  exact hm

@[scoped framecalc →]
public theorem fc_arCtxMem_fwd (cx : BitVec 64) (s : ArCtxState)
    (m : Mem 64) (hm : arCtxMem cx s m) :
    ∃ (_ : True), ArCtxLengthsOk s ∧ bytes cx s.toArCtx.toBytes m :=
  ⟨trivial, arCtxMem_to_bytes_rule cx s m hm⟩

@[scoped framecalc →]
public theorem fc_arCtxMem_to_region (cx : BitVec 64) (s : ArCtxState)
    (m : Mem 64) (hm : arCtxMem cx s m) : region cx 776 m :=
  arCtxMem_to_region hm

@[scoped framecalc]
public theorem fc_arrayPad (ty : Ty) (ptr : BitVec 64) (xs : List (Val ty)) :
    arrayPad ty ptr xs =
      (array (t := ty) ptr xs ⋆
       region (ptr + BitVec.ofNat 64 (ty.bytes * xs.length))
         (align8 (ty.bytes * xs.length) - ty.bytes * xs.length)) := rfl
fc_unfold aigArraysMem
fc_unfold netTablesMem
fc_unfold gateScratchMem
fc_unfold rsMem
fc_unfold tMem
fc_unfold qMem
fc_unfold rMem

/-! ## 4. Targeted Embedded-Array Focus Bridges (for Symbolic Indexing) -/

/-- The `5` embedded ping-pong pointer arrays of `ArCtx` (`tm`, `ts`, `tl`, `th`, `pool`). -/
@[expose] public def arCtxTablesMem (cx : BitVec 64) (s : ArCtxState) : Mem 64 → Prop :=
  array64 (cx + 344#64) s.tm ⋆ array64 (cx + 360#64) s.ts ⋆
  array64 (cx + 376#64) s.tl ⋆ array64 (cx + 392#64) s.th ⋆
  array64 (cx + 408#64) s.pool

/-- Complement of `arCtxTablesMem` + `u32Blk` inside `(arCtxTree cx s).eval`. -/
@[expose] public def arCtxNonTablesEval (cx : BitVec 64) (s : ArCtxState) : Mem 64 → Prop :=
  array64 cx s.blk0 ⋆ array64 (cx + 208#64) s.g_lmask ⋆
  array64 (cx + 256#64) s.g_tin ⋆ array64 (cx + 280#64) s.g_tto ⋆
  array64 (cx + 296#64) s.blk1 ⋆ array64 (cx + 424#64) s.blk2 ⋆
  array (t := i32) (cx + 700#64) s.g_outs ⋆ array (t := i32) (cx + 708#64) s.g_innet ⋆
  array (t := i32) (cx + 720#64) s.g_inneg ⋆ array (t := i32) (cx + 732#64) s.g_lnode ⋆
  array (t := i32) (cx + 756#64) s.g_vs ⋆ cell (t := i32) (cx + 772#64) s.pad_end

public theorem arCtxMem_iff_tables {cx : BitVec 64} {s : ArCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} :
    (arCtxMem cx s ⋆ R) m ↔
      ArCtxLengthsOk s ∧
        (array (t := i32) (cx + 616#64) s.u32Blk ⋆
         arCtxTablesMem cx s ⋆ arCtxNonTablesEval cx s ⋆ R) m := by
  unfold arCtxMem; rw [sep_pure_l]
  refine and_congr_right fun _ => ?_
  dsimp only [arCtxTree, SepTree.eval, arCtxTablesMem, arCtxNonTablesEval]
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

/-- The `8` embedded gate-validation arrays of `ArCtx` (`g_lmask`, `g_tin`, `g_tto`, `g_outs`,
`g_innet`, `g_inneg`, `g_lnode`, `g_vs`). -/
@[expose] public def arCtxGateMem (cx : BitVec 64) (s : ArCtxState) : Mem 64 → Prop :=
  array64 (cx + 208#64) s.g_lmask ⋆ array64 (cx + 256#64) s.g_tin ⋆
  array64 (cx + 280#64) s.g_tto ⋆ array (t := i32) (cx + 700#64) s.g_outs ⋆
  array (t := i32) (cx + 708#64) s.g_innet ⋆ array (t := i32) (cx + 720#64) s.g_inneg ⋆
  array (t := i32) (cx + 732#64) s.g_lnode ⋆ array (t := i32) (cx + 756#64) s.g_vs

/-- Complement of `blk0`, `u32Blk`, and `arCtxGateMem` inside `(arCtxTree cx s).eval`
(invariant under all `g_*` array updates!). -/
@[expose] public def arCtxNonGateEval (cx : BitVec 64) (s : ArCtxState) : Mem 64 → Prop :=
  array64 (cx + 296#64) s.blk1 ⋆ array64 (cx + 344#64) s.tm ⋆
  array64 (cx + 360#64) s.ts ⋆ array64 (cx + 376#64) s.tl ⋆
  array64 (cx + 392#64) s.th ⋆ array64 (cx + 408#64) s.pool ⋆
  array64 (cx + 424#64) s.blk2 ⋆ cell (t := i32) (cx + 772#64) s.pad_end

public theorem arCtxMem_iff_gate {cx : BitVec 64} {s : ArCtxState} {R : Mem 64 → Prop}
    {m : Mem 64} :
    (arCtxMem cx s ⋆ R) m ↔
      ArCtxLengthsOk s ∧
        (array64 cx s.blk0 ⋆ array (t := i32) (cx + 616#64) s.u32Blk ⋆
         arCtxGateMem cx s ⋆ arCtxNonGateEval cx s ⋆ R) m := by
  unfold arCtxMem; rw [sep_pure_l]
  refine and_congr_right fun _ => ?_
  dsimp only [arCtxTree, SepTree.eval, arCtxGateMem, arCtxNonGateEval]
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

end LeanQbe.T.Examples.Arisca.Proofs.Lib
