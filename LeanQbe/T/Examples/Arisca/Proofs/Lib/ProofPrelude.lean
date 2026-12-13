/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.HeadCore
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import Lean.Elab.Command
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ARiSCA Lightweight Proof Prelude (`Arisca.Proofs.Lib.ProofPrelude`)

Lightweight spec, `ArCtx` record-bytes bridge, `[scoped framecalc]` rule, and shared lemma prelude
for ARiSCA WP proof modules, keeping its public import closure restricted to
`Arisca.Proofs.Lib.{Ctx, Sem, Arith}` (free of `FrameCalc`, `C0Stepper`, `FrameCalcExt.*`, and
`C0Grind`). Heavy tactic imports and `c0_omega` live in
`LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude`.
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

private partial def extractArCtxLengthsProofs (e pf : Lean.Expr) :
    Lean.MetaM (Array Lean.Expr) := do
  let ty := (← Lean.instantiateMVars e).consumeMData
  if ty.isAppOfArity ``ArCtxLengthsOk 1 then
    return #[pf]
  if ty.isAppOfArity ``And 2 then
    let p1 := ty.getArg! 0
    let p2 := ty.getArg! 1
    let a ← extractArCtxLengthsProofs p1 (Lean.mkApp3 (Lean.mkConst ``And.left) p1 p2 pf)
    let b ← extractArCtxLengthsProofs p2 (Lean.mkApp3 (Lean.mkConst ``And.right) p1 p2 pf)
    return a ++ b
  if ty.isApp then
    if let some (prop, fn) ← extractArCtxLengthsFn? ty.appFn! then
      let mArg := ty.appArg!
      try
        let pf0 := Lean.mkApp2 fn mArg pf
        if ← Lean.Meta.isDefEq (← Lean.Meta.inferType pf0) prop then
          return #[pf0]
      catch _ => pure ()
  return #[]

@[tactic tacArCtxLengths]
def evalArCtxLengths : Tactic := fun _ =>
  Lean.Elab.Tactic.withMainContext do
    let mut g ← Lean.Elab.Tactic.getMainGoal
    let mut idx : Nat := 0
    let mut pfs : Array Lean.Expr := #[]
    for d in (← Lean.getLCtx) do
      if d.isImplementationDetail then continue
      pfs := pfs ++ (← extractArCtxLengthsProofs d.type d.toExpr)
    for pf in pfs do
      try
        let ty ← Lean.Meta.inferType pf
        let (_, g1) ← (← g.assert (Lean.Name.mkSimple s!"_ar_hl_ok_{idx}") ty pf).intro1P
        g := g1
        idx := idx + 1
        for k in [:13] do
          let fk := Lean.Expr.proj ``ArCtxLengthsOk k pf
          let tk ← Lean.Meta.inferType fk
          let (_, g2) ← (← g.assert (Lean.Name.mkSimple s!"_ar_hl_{idx}_{k}") tk fk).intro1P
          g := g2
      catch _ => pure ()
    Lean.Elab.Tactic.setGoals [g]
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      first
      | assumption
      | exact arCtxLengthsOk_toArCtxState _
      | (constructor <;>
          ((try simp +zetaDelta only [zeroArCtxState, List.length_set, List.length_replicate]);
           try (first | assumption | omega | decide)))))

end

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
  exact ⟨fun hm => (by fperm hm), fun hm => (by fperm hm)⟩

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
  exact ⟨fun hm => (by fperm hm), fun hm => (by fperm hm)⟩

public theorem arCtxMem_iff_gate_upd {cx : BitVec 64} (s : ArCtxState) {s' : ArCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : ArCtxLengthsOk s')
    (hm : (array64 cx s.blk0 ⋆ array (t := i32) (cx + 616#64) s.u32Blk ⋆
      arCtxGateMem cx s' ⋆ arCtxNonGateEval cx s ⋆ R) m)
    (hblk0 : s'.blk0 = s.blk0 := by rfl)
    (hu32 : s'.u32Blk = s.u32Blk := by rfl)
    (hnon : arCtxNonGateEval cx s' = arCtxNonGateEval cx s := by rfl) :
    (arCtxMem cx s' ⋆ R) m := by
  rw [← hblk0, ← hu32, ← hnon] at hm
  exact arCtxMem_iff_gate.mpr ⟨hl, hm⟩

/-! ## 5. Shared `BitVec`, `List`, `ArCtx`, & `wp` Helpers -/

public theorem bv64_pad8_toNat (p : BitVec 64) :
    (((8 : BitVec 64) - (p &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat =
      (8 - p.toNat % 8) % 8 := by
  have h1 : (p &&& (7 : BitVec 64)).toNat = p.toNat % 8 := by
    rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod p.toNat 3
  have hsub : ((8 : BitVec 64) - (p &&& (7 : BitVec 64))).toNat = 8 - p.toNat % 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show ((8 : BitVec 64)).toNat = 8 from rfl]; omega)),
      show ((8 : BitVec 64)).toNat = 8 from rfl, h1]
  rw [BitVec.toNat_and, show ((7 : BitVec 64)).toNat = 7 from rfl, hsub]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - p.toNat % 8) 3

public theorem bv64_pad8_bv (workPtr : BitVec 64) :
    (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64))) =
      BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8) := by
  have hlt : (8 - workPtr.toNat % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [bv64_pad8_toNat, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega)).symm

public theorem bv64_sub_max_fit {p cap : BitVec 64} {len : Nat} (hlen : cap.toNat = len)
    (h : ¬ ((18446744073709551615 : BitVec 64) - p).toNat < cap.toNat) :
    p.toNat + len < 2 ^ 64 := by
  wnf_omega

public theorem bv64_avail_sub_eq {workLen : BitVec 64} {padNat : Nat}
    (_hpad : padNat < 8) (hlen : padNat + 776 ≤ workLen.toNat) :
    workLen - BitVec.ofNat 64 padNat = BitVec.ofNat 64 (workLen.toNat - padNat) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

public theorem pad_ge_of_not_lt_mod {workPtr workLen : BitVec 64}
    (h : ¬ workLen.toNat <
      ((((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&& (7 : BitVec 64))).toNat +
        BitVec.toNat (776 : BitVec 64)) % 2 ^ 64) :
    (8 - workPtr.toNat % 8) % 8 + 776 ≤ workLen.toNat := by
  have hpad := bv64_pad8_toNat workPtr
  have hlt : (8 - workPtr.toNat % 8) % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [hpad, show BitVec.toNat (776 : BitVec 64) = 776 from rfl, Nat.mod_eq_of_lt (by omega)] at h
  omega

public theorem getD_set2_0 {l : List (BitVec 64)} {a b : BitVec 64} (h : l.length = 2) :
    ((l.set 0 a).set 1 b).getD 0 0#64 = a := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at h; rfl

public theorem getD_set2_1 {l : List (BitVec 64)} {a b : BitVec 64} (h : l.length = 2) :
    ((l.set 0 a).set 1 b).getD 1 0#64 = b := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at h; rfl

public theorem bv32_rem_step_lt {rem : Nat} {tot j : BitVec 32}
    (hrem : rem = tot.toNat - j.toNat) (hj : j.toNat < tot.toNat)
    (hjp1 : (j + 1).toNat = j.toNat + 1) :
    tot.toNat - (j + 1).toNat < rem := by omega

public theorem bv32_add1_lt_toNat {a b : BitVec 32} (h : a.toNat < b.toNat) :
    (a + 1#32).toNat = a.toNat + 1 := by
  wnf_omega

public theorem align8_add_of_mod8 {a b : Nat} (h : a % 8 = 0) :
    align8 (a + b) = a + align8 b := by
  unfold align8; omega

public theorem bytes_to_arCtxMem_of_eq {cx : BitVec 64} {r : ArCtx} {s : ArCtxState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes cx r.toBytes ⋆ R) m) (hr : r = s.toArCtx) (hl : ArCtxLengthsOk s) :
    (arCtxMem cx s ⋆ R) m := by
  rw [hr] at hm
  sep_frame hm using [arCtxMem_of_bytes_rule cx s hl]

public theorem arCtx_pool_slice (r : ArCtx) (i : Nat) (hi : i < 2) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * i + 408) r.toBytes))) =
      r.pool.get i := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ArCtx.slice_pool_0]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · rw [ArCtx.slice_pool_1]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

private theorem bytesOf_i8_replicate_zero :
    ∀ n, bytesOf (t := i8) (List.replicate n (0#8 : Val i8)) = List.replicate n (0 : UInt8)
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, bytesOf, List.flatMap_cons]
    exact congrArg ((0 : UInt8) :: ·) (bytesOf_i8_replicate_zero n)

private theorem rep_u8_add (a b : Nat) :
    List.replicate a (0 : UInt8) ++ List.replicate b (0 : UInt8) = List.replicate (a + b) 0 := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem c0Arr64_zero_toBytes :
    ∀ n, FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64)
      (mkC0Arr n 0#64 (List.replicate n (0#64 : BitVec 64))) = List.replicate (8 * n) (0 : UInt8)
  | 0 => rfl
  | n + 1 => by
    unfold FC.c0ArrToBytes
    rw [mkC0Arr_toList (n + 1) 0#64 _ List.length_replicate]
    simp only [List.replicate_succ, List.flatMap_cons]
    have h0 : FC.c0ScalarToBytes 8 64 0#64 = List.replicate 8 (0 : UInt8) := rfl
    have ih := c0Arr64_zero_toBytes n
    unfold FC.c0ArrToBytes at ih
    rw [mkC0Arr_toList n 0#64 _ List.length_replicate] at ih
    rw [h0, ih, rep_u8_add]; congr 1; omega

private theorem c0Arr32_zero_toBytes :
    ∀ n, FC.c0ArrToBytes (FC.c0ScalarToBytes 4 32)
      (mkC0Arr n 0#32 (List.replicate n (0#32 : BitVec 32))) = List.replicate (4 * n) (0 : UInt8)
  | 0 => rfl
  | n + 1 => by
    unfold FC.c0ArrToBytes
    rw [mkC0Arr_toList (n + 1) 0#32 _ List.length_replicate]
    simp only [List.replicate_succ, List.flatMap_cons]
    have h0 : FC.c0ScalarToBytes 4 32 0#32 = List.replicate 4 (0 : UInt8) := rfl
    have ih := c0Arr32_zero_toBytes n
    unfold FC.c0ArrToBytes at ih
    rw [mkC0Arr_toList n 0#32 _ List.length_replicate] at ih
    rw [h0, ih, rep_u8_add]; congr 1; omega

public theorem array_zero776_to_arCtxMem {cx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) cx (List.replicate 776 (0#8 : BitVec 8)) ⋆ R) m) :
    (arCtxMem cx zeroArCtxState ⋆ R) m := by
  have hconv : ∀ m0, array (t := i8) cx (List.replicate 776 (0#8 : BitVec 8)) m0 →
      arCtxMem cx zeroArCtxState m0 := fun m0 hm0 => by
    have hm_eq := array_eq_bytesOf (t := i8) cx (List.replicate 776 (0#8 : Val i8))
      (by rw [List.length_replicate]; decide) hm0
    have hbytes : bytesOf (t := i8) (List.replicate 776 (0#8 : Val i8)) =
        zeroArCtxState.toArCtx.toBytes := by
      rw [bytesOf_i8_replicate_zero]
      have h8 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := rfl
      have h4 : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) := rfl
      simp only [ArCtx.toBytes, ArCtxState.toArCtx, zeroArCtxState,
        h8, h4, c0Arr64_zero_toBytes, c0Arr32_zero_toBytes, rep_u8_add]
    rw [hbytes] at hm_eq
    exact arCtxMem_of_bytes_rule cx zeroArCtxState (by ar_ctx_lengths) m0 hm_eq.symm
  sep_frame hm using [hconv]

public theorem region776_to_array_u8 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 776 ⋆ R) m) :
    ∃ xs : List (BitVec 8), xs.length = 776 ∧ (array (t := i8) a xs ⋆ R) m := by
  have hm0 : (region (a + BitVec.ofNat 64 0) 776 ⋆ R) m := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hm
  obtain ⟨xs, hlen, hm1⟩ := region_pop_alloc_u8 776 (by decide) (by decide) hm0
  simp only [align8, Nat.zero_add, Nat.sub_self,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, region_zero, emp_sep, sep_emp] at hm1
  exact ⟨xs, hlen, hm1⟩

public theorem wp_replace_mem {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hP : P m) (hk : ∀ m1, P m1 → wp Γ Q X e m1) : wp Γ Q X e m :=
  hk m hP

public theorem wp_assert_mem {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hP : P m) (hk : P m → wp Γ Q X e m) : wp Γ Q X e m :=
  hk hP

public theorem wp_ugt64_ret {Γ : LeanQbe.T.Env} {Q : Post [i64]}
    {X : XPost} {a b : Arg Val i64} {va vb : BitVec 64} {f : Expr Val Cont [i64]} {m : Mem 64}
    (ha : a.val = va) (hb : b.val = vb) (hFail : Q (0#64, ⟨⟩) m)
    (hf : ¬ vb.toNat < va.toNat → wp Γ Q X f m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.1) (.ret (Arg.imm 0, ())) f) m := by
  apply FC.Head.head_wp_cmp_bits ha hb
  by_cases h : vb.toNat < va.toNat
  · refine FC.Head.head_wp_jnz rfl (fun _ => FC.Head.head_wp_ret rfl hFail) (fun hfl => ?_)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at hfl
  · refine FC.Head.head_wp_jnz rfl (fun htr => ?_) (fun _ => hf h)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at htr

public theorem wp_ult64_ret {Γ : LeanQbe.T.Env} {Q : Post [i64]}
    {X : XPost} {a b : Arg Val i64} {va vb : BitVec 64} {f : Expr Val Cont [i64]} {m : Mem 64}
    (ha : a.val = va) (hb : b.val = vb) (hFail : Q (0#64, ⟨⟩) m)
    (hf : ¬ va.toNat < vb.toNat → wp Γ Q X f m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (Arg.var p.1) (.ret (Arg.imm 0, ())) f) m := by
  apply FC.Head.head_wp_cmp_bits ha hb
  by_cases h : va.toNat < vb.toNat
  · refine FC.Head.head_wp_jnz rfl (fun _ => FC.Head.head_wp_ret rfl hFail) (fun hfl => ?_)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at hfl
  · refine FC.Head.head_wp_jnz rfl (fun htr => ?_) (fun _ => hf h)
    exfalso; simp [Arg.val, CmpOp.evalBits, BitVec.ult, h] at htr

end LeanQbe.T.Examples.Arisca.Proofs.Lib
