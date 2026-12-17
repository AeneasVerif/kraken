/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Sat
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.AigRefLemmas
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public import LeanQbe.T.Examples.Dimacs.RoundTrip

/-!
# Pure Reference Soundness Theorems for `Bitblast.Ref.{BVProg,Tseitin}` (`Proofs.Lib.RefTheorems`)

Relocates the pure zero-axiom (`<= std3`, `0` sorry) soundness and round-trip theorems for
`Bitblast.Ref.BVProg` and `Bitblast.Ref.Tseitin` out of `Bitblast/Ref/` so those reference modules
satisfy `[P-Ref]` purity (`0` theorems/tactics). Keeps original namespaces
`LeanQbe.T.Examples.Bitblast.Ref.{BVProg,Tseitin}` so all theorem names remain unchanged.
-/

set_option autoImplicit false

/-! ## 1. `BVProg` Word-to-Byte Parser & UNSAT Reflection Bridges -/

namespace LeanQbe.T.Examples.Bitblast.Ref.BVProg

open Std.Tactic.BVDecide

private def AllU32 (ws : List Nat) : Prop :=
  ∀ w ∈ ws, w < u32Bound

private theorem allU32_of_isU32_and {w : Nat} {ws : List Nat}
    (hw : isU32 w = true) (hws : AllU32 ws) : AllU32 (w :: ws) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Nat.blt_eq.mp hw
  · exact hws x hx

private theorem parseVars_allU32 {n idx : Nat} {vars vars' : BinTree VarEntry}
    {ws rest : List Nat}
    (h : parseVars n idx vars ws = some (vars', rest))
    (hrest : AllU32 rest) : AllU32 ws := by
  induction n generalizing idx vars ws with
  | zero =>
    simp only [parseVars, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact hrest
  | succ n ih =>
    rcases ws with _ | ⟨bvIdx, _ | ⟨width, rest0⟩⟩
    · simp [parseVars] at h
    · simp [parseVars] at h
    · unfold parseVars at h; split at h
      · rename_i hok; simp only [Bool.and_eq_true] at hok
        exact allU32_of_isU32_and hok.1 (allU32_of_isU32_and hok.2 (ih h))
      · simp at h

private theorem parseCwords_allU32 {n idx : Nat} {cw cw' : BinTree Nat}
    {ws rest : List Nat}
    (h : parseCwords n idx cw ws = some (cw', rest))
    (hrest : AllU32 rest) : AllU32 ws := by
  induction n generalizing idx cw ws with
  | zero =>
    simp only [parseCwords, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact hrest
  | succ n ih =>
    rcases ws with _ | ⟨w, rest0⟩
    · simp [parseCwords] at h
    · unfold parseCwords at h; split at h
      · rename_i hok; exact allU32_of_isU32_and hok (ih h)
      · simp at h

private theorem parseNodes_allU32 {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {n idx : Nat} {nodes nodes' : BinTree ProgNode} {ws : List Nat}
    (h : parseNodes vars cwords n idx nodes ws = some (nodes', [])) : AllU32 ws := by
  induction n generalizing idx nodes ws with
  | zero =>
    simp only [parseNodes, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; intro x hx; cases hx
  | succ n ih =>
    rcases ws with _ | ⟨op, _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, rest0⟩⟩⟩⟩⟩
    · simp [parseNodes] at h
    · simp [parseNodes] at h
    · simp [parseNodes] at h
    · simp [parseNodes] at h
    · simp [parseNodes] at h
    · unfold parseNodes at h; split at h
      · rename_i hok; simp only [Bool.and_eq_true] at hok; split at h
        · exact allU32_of_isU32_and hok.1.1.1.1 (allU32_of_isU32_and hok.1.1.1.2
            (allU32_of_isU32_and hok.1.1.2 (allU32_of_isU32_and hok.1.2
              (allU32_of_isU32_and hok.2 (ih h)))))
        · simp at h
      · simp at h

private theorem parseWords_allU32 {ws : List Nat} {e : BVLogicalExpr}
    (h : parseWords ws = some e) : AllU32 ws := by
  rcases ws with _ | ⟨magic, _ | ⟨ver, _ | ⟨nVars, _ | ⟨nNodes, _ | ⟨nCwords,
      _ | ⟨root, _ | ⟨r0, _ | ⟨r1, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp [parseWords] at h; done) | skip
  rw [parseWords] at h; split at h
  · rename_i hhdr; simp only [Bool.and_eq_true] at hhdr
    rcases hvars : parseVars nVars 0 .empty rest with _ | ⟨vars, rest1⟩ <;>
      rw [hvars] at h <;> (try simp at h)
    rcases hcws : parseCwords nCwords 0 .empty rest1 with _ | ⟨cwords, rest2⟩ <;>
      rw [hcws] at h <;> (try simp at h)
    rcases hnds : parseNodes vars cwords nNodes 0 .empty rest2 with _ | ⟨nodes, rest3⟩ <;>
      rw [hnds] at h <;> (try simp at h)
    rcases rest3 with _ | ⟨_, _⟩ <;> (try simp at h)
    have hall0 := parseVars_allU32 hvars (parseCwords_allU32 hcws (parseNodes_allU32 hnds))
    exact allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.1.1
      (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.1.2
      (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.1.2
      (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.1.2
      (allU32_of_isU32_and hhdr.1.1.1.1.1.1.1.2
      (allU32_of_isU32_and hhdr.1.1.1.1.1.1.2
      (allU32_of_isU32_and hhdr.1.1.1.1.1.2
      (allU32_of_isU32_and hhdr.1.1.1.1.2 hall0)))))))
  · simp at h

private theorem u32OfBytesLE_word {w : Nat} (hw : w < u32Bound) :
    u32OfBytesLE (w % 256).toUInt8 ((w / 256) % 256).toUInt8
      ((w / 65536) % 256).toUInt8 ((w / 16777216) % 256).toUInt8 = w := by
  unfold u32OfBytesLE u32Bound at *
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256)]
  have hb0 : w % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : (w / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : (w / 65536) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : (w / 16777216) % 256 < 256 := Nat.mod_lt _ (by decide)
  omega

private theorem bytesToWordsLE_wordsToBytesLE {ws : List Nat} (h : AllU32 ws) :
    bytesToWordsLE (wordsToBytesLE ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : w < u32Bound := h w (by simp)
    have hws : AllU32 ws := fun x hx => h x (by simp [hx])
    simp only [wordsToBytesLE, bytesToWordsLE, ih hws, u32OfBytesLE_word hw]

/-- Zero-axiom bridge: word-level `parseWords` refines byte-level `parse (wordsToBytesLE ws)`. -/
public theorem parse_wordsToBytesLE {ws : List Nat} {e : BVLogicalExpr}
    (h : parseWords ws = some e) :
    parse (wordsToBytesLE ws) = some e := by
  unfold parse
  rw [bytesToWordsLE_wordsToBytesLE (parseWords_allU32 h)]
  exact h

/-- Alias matching `bv_decide_v1_next_steps_plan.md` §2.1. -/
public theorem parse_of_words {ws : List Nat} {e : BVLogicalExpr}
    (h : parseWords ws = some e) :
    parse (wordsToBytesLE ws) = some e :=
  parse_wordsToBytesLE h

/-- Top-level zero-axiom reflection theorem closing `e.Unsat` from `bv_solve_bytes` (`<= std3`). -/
public theorem unsat_of_bv_solve_words (ws : List Nat) (e : BVLogicalExpr)
    (hsolve : ∃ e', parse (wordsToBytesLE ws) = some e' ∧ e'.Unsat)
    (hparse : parseWords ws = some e) :
    e.Unsat := by
  obtain ⟨e', hp', hu⟩ := hsolve
  rw [parse_wordsToBytesLE hparse] at hp'
  cases hp'
  exact hu

end LeanQbe.T.Examples.Bitblast.Ref.BVProg

/-! ## 2. `Tseitin` Per-Clause Soundness & DIMACS Round-Trip Bridges -/

namespace LeanQbe.T.Examples.Bitblast.Ref.Tseitin

open Std.Internal.Sat
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref

private theorem litToDimacs_eval (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    (nodeEvalAssign g ρ (litToDimacs l).1 == (litToDimacs l).2) = g.evalLit ρ l := by
  simp only [nodeEvalAssign, litToDimacs, Nat.add_sub_cancel, Aig.evalLit]
  have hne : ((l &&& 1) != 0) = !((l &&& 1) == 0) := by rfl
  rw [hne]
  cases g.evalNode ρ (l >>> 1).toNat <;> cases ((l &&& 1) == 0) <;> rfl

private theorem litToDimacs_neg_eval (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    (nodeEvalAssign g ρ (litToDimacs l).1 == !(litToDimacs l).2) = !(g.evalLit ρ l) := by
  rw [← litToDimacs_eval g ρ l]
  cases nodeEvalAssign g ρ (litToDimacs l).1 <;> cases (litToDimacs l).2 <;> decide

private theorem clause_sat_of_mem_eval {α : Type} {a : α → Bool} {ls : List (Literal α)}
    (h : ls.any (fun p => a p.1 == p.2) = true) :
    CNF.Clause.Sat a (CNF.Clause.ofLiterals ls) := by
  obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp h
  have hmem : p ∈ CNF.Clause.ofLiterals ls :=
    CNF.Clause.mem_literals_iff.mp (by rw [CNF.Clause.literals_ofLiterals]; exact hp)
  exact CNF.Clause.sat_of_mem_of_eq hmem (beq_iff_eq.mp heq)

public theorem andClauses_sat {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {i : Nat}
    (hi : i < g.nodes.size) :
    ∀ cl ∈ andClauses (g.A + 1 + i) g.nodes[i].1 g.nodes[i].2,
      CNF.Clause.Sat (nodeEvalAssign g ρ) cl := by
  intro cl hcl
  have ho : nodeEvalAssign g ρ (g.A + 1 + i + 1) =
      (g.evalLit ρ g.nodes[i].1 && g.evalLit ρ g.nodes[i].2) := by
    simp only [nodeEvalAssign, Nat.add_sub_cancel]; exact Aig.evalNode_gate hwf ρ hi
  have hl := litToDimacs_eval g ρ g.nodes[i].1
  have hr := litToDimacs_eval g ρ g.nodes[i].2
  have hln := litToDimacs_neg_eval g ρ g.nodes[i].1
  have hrn := litToDimacs_neg_eval g ρ g.nodes[i].2
  unfold andClauses at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl <;> refine clause_sat_of_mem_eval ?_ <;>
    simp only [List.any_cons, List.any_nil, Bool.or_false, ho, hl, hr, hln, hrn] <;>
    cases g.evalLit ρ g.nodes[i].1 <;> cases g.evalLit ρ g.nodes[i].2 <;> decide

public theorem iteClauses_sat (g : Aig) (ρ : Nat → Bool) (outNode : Nat) (cond ifT ifF : UInt32)
    (hdef : g.evalNode ρ outNode =
      bif g.evalLit ρ cond then g.evalLit ρ ifT else g.evalLit ρ ifF) :
    ∀ cl ∈ iteClauses outNode cond ifT ifF,
      CNF.Clause.Sat (nodeEvalAssign g ρ) cl := by
  intro cl hcl
  have ho : nodeEvalAssign g ρ (outNode + 1) =
      (bif g.evalLit ρ cond then g.evalLit ρ ifT else g.evalLit ρ ifF) := by
    simp only [nodeEvalAssign, Nat.add_sub_cancel]; exact hdef
  have hc := litToDimacs_eval g ρ cond; have hcn := litToDimacs_neg_eval g ρ cond
  have ht := litToDimacs_eval g ρ ifT; have htn := litToDimacs_neg_eval g ρ ifT
  have hf := litToDimacs_eval g ρ ifF; have hfn := litToDimacs_neg_eval g ρ ifF
  unfold iteClauses at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl <;> refine clause_sat_of_mem_eval ?_ <;>
    simp only [List.any_cons, List.any_nil, Bool.or_false, ho, hc, hcn, ht, htn, hf, hfn] <;>
    cases g.evalLit ρ cond <;> cases g.evalLit ρ ifT <;> cases g.evalLit ρ ifF <;> decide

private theorem foldl_cnf_sat {α : Type} {a : α → Bool} {cls : List (CNF.Clause α)} {init : CNF α}
    (hinit : CNF.Sat a init) (hcls : ∀ cl ∈ cls, CNF.Clause.Sat a cl) :
    CNF.Sat a (cls.foldl CNF.add init) := by
  induction cls generalizing init with
  | nil => exact hinit
  | cons cl cls ih =>
    simp only [List.foldl_cons]
    exact ih (CNF.sat_add.mpr ⟨hcls cl (by simp), hinit⟩)
      (fun c hc => hcls c (by simp [hc]))

/-- General per-clause Tseitin soundness: if `nodeEvalAssign g ρ` satisfies every clause in
`clauses`, then unsatisfiability of `clauses + [root]` implies `g.evalLit ρ root = false`. -/
public theorem tseitin_sound_of_clauses (g : Aig) (clauses : List (CNF.Clause Nat)) (root : UInt32)
    (hdef : ∀ ρ, ∀ cl ∈ clauses, CNF.Clause.Sat (nodeEvalAssign g ρ) cl)
    (hunsat : ((clauses.foldl CNF.add CNF.empty).add
      (CNF.Clause.ofLiterals [litToDimacs root])).Unsat) :
    ∀ ρ, g.evalLit ρ root = false := by
  intro ρ
  cases hroot : g.evalLit ρ root
  · rfl
  · exfalso
    have hunit :
        CNF.Clause.Sat (nodeEvalAssign g ρ) (CNF.Clause.ofLiterals [litToDimacs root]) :=
      clause_sat_of_mem_eval (by simp [litToDimacs_eval, hroot])
    have hsat : CNF.Sat (nodeEvalAssign g ρ)
        ((clauses.foldl CNF.add CNF.empty).add (CNF.Clause.ofLiterals [litToDimacs root])) :=
      CNF.sat_add.mpr ⟨hunit, foldl_cnf_sat CNF.sat_empty (hdef ρ)⟩
    exact (CNF.unsat_iff_not_sat.mp hunsat (nodeEvalAssign g ρ)) hsat

private theorem u32_xor1_shr1_toNat (l : UInt32) : ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat := by
  have h : (l.toBitVec ^^^ 1#32) >>> (1 : BitVec 32) = l.toBitVec >>> (1 : BitVec 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  exact congrArg BitVec.toNat h

private theorem u32_and_and1_ne_zero {a b : UInt32} (h : ((a &&& b &&& 1) != 0) = true) :
    ((a &&& 1) != 0) = true ∧ ((b &&& 1) != 0) = true := by
  have hne : a &&& b &&& 1 ≠ 0 := bne_iff_ne.mp h
  have h0 : (a.toBitVec &&& b.toBitVec &&& 1#32).getLsbD 0 = true := by
    cases hlsb : (a.toBitVec &&& b.toBitVec &&& 1#32).getLsbD 0
    · exfalso; apply hne
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
      rcases i with _ | k
      · simpa using hlsb
      · simp [BitVec.getLsbD_and]
    · rfl
  simp only [BitVec.getLsbD_and, show (1#32 : BitVec 32).getLsbD 0 = true from rfl,
    Bool.and_true, Bool.and_eq_true] at h0
  constructor <;> apply bne_iff_ne.mpr <;> intro hz
  · have hbz := congrArg (fun x : UInt32 => x.toBitVec.getLsbD 0) hz
    change (a.toBitVec &&& 1#32).getLsbD 0 = false at hbz
    rw [BitVec.getLsbD_and, show (1#32 : BitVec 32).getLsbD 0 = true from rfl, Bool.and_true,
      h0.1] at hbz
    cases hbz
  · have hbz := congrArg (fun x : UInt32 => x.toBitVec.getLsbD 0) hz
    change (b.toBitVec &&& 1#32).getLsbD 0 = false at hbz
    rw [BitVec.getLsbD_and, show (1#32 : BitVec 32).getLsbD 0 = true from rfl, Bool.and_true,
      h0.2] at hbz
    cases hbz

/-- Detected ITE operands refer strictly to earlier AIG nodes (`< g.A + 1 + i`). -/
public theorem detectIte_bounds {g : Aig} (hwf : g.Wf) {i : Nat} {hi : i < g.nodes.size}
    {c t f : UInt32} (hd : detectIte g i hi = some (c, t, f)) :
    (c >>> 1).toNat < g.A + 1 + i ∧
    (t >>> 1).toNat < g.A + 1 + i ∧
    (f >>> 1).toNat < g.A + 1 + i := by
  have hgi := hwf i hi
  unfold detectIte at hd; dsimp only at hd
  split at hd <;> try cases hd
  split at hd <;> try cases hd
  next hl =>
    split at hd <;> try cases hd
    next hr =>
      have hli := hwf _ hl.2; have hri := hwf _ hr.2
      have hln : g.A + 1 + ((g.nodes[i].1 >>> 1).toNat - (g.A + 1)) =
          (g.nodes[i].1 >>> 1).toNat := by omega
      have hrn : g.A + 1 + ((g.nodes[i].2 >>> 1).toNat - (g.A + 1)) =
          (g.nodes[i].2 >>> 1).toNat := by omega
      rw [hln] at hli; rw [hrn] at hri
      repeat (split at hd <;> first | (cases hd; simp only [u32_xor1_shr1_toNat]; omega) | skip)
      cases hd

/-- Semantic equivalence of `detectIte`: whenever `detectIte g i hi = some (c, t, f)`, node
`g.A + 1 + i` evaluates identically to `bif evalLit c then evalLit t else evalLit f`. -/
public theorem detectIte_evalNode {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {i : Nat}
    {hi : i < g.nodes.size} {c t f : UInt32} (hd : detectIte g i hi = some (c, t, f)) :
    g.evalNode ρ (g.A + 1 + i) =
      bif g.evalLit ρ c then g.evalLit ρ t else g.evalLit ρ f := by
  have hgate := Aig.evalNode_gate hwf ρ hi
  unfold detectIte at hd; dsimp only at hd
  split at hd
  · next hneg =>
    have ⟨hln_neg, hrn_neg⟩ := u32_and_and1_ne_zero hneg
    split at hd
    · next hl =>
      split at hd
      · next hr =>
        have hln_eq : (g.nodes[i].1 >>> 1).toNat =
            g.A + 1 + ((g.nodes[i].1 >>> 1).toNat - (g.A + 1)) := by omega
        have hrn_eq : (g.nodes[i].2 >>> 1).toNat =
            g.A + 1 + ((g.nodes[i].2 >>> 1).toNat - (g.A + 1)) := by omega
        have hev_l : g.evalLit ρ g.nodes[i].1 =
            !(g.evalLit ρ g.nodes[(g.nodes[i].1 >>> 1).toNat - (g.A + 1)].1 &&
              g.evalLit ρ g.nodes[(g.nodes[i].1 >>> 1).toNat - (g.A + 1)].2) := by
          have hg1 := Aig.evalNode_gate hwf ρ hl.2; rw [← hln_eq] at hg1
          show (g.evalNode ρ (g.nodes[i].1 >>> 1).toNat ^^ ((g.nodes[i].1 &&& 1) != 0)) = _
          rw [hln_neg, hg1]; simp
        have hev_r : g.evalLit ρ g.nodes[i].2 =
            !(g.evalLit ρ g.nodes[(g.nodes[i].2 >>> 1).toNat - (g.A + 1)].1 &&
              g.evalLit ρ g.nodes[(g.nodes[i].2 >>> 1).toNat - (g.A + 1)].2) := by
          have hg2 := Aig.evalNode_gate hwf ρ hr.2; rw [← hrn_eq] at hg2
          show (g.evalNode ρ (g.nodes[i].2 >>> 1).toNat ^^ ((g.nodes[i].2 &&& 1) != 0)) = _
          rw [hrn_neg, hg2]; simp
        rw [hgate, hev_l, hev_r]
        generalize hl0 : g.nodes[(g.nodes[i].1 >>> 1).toNat - (g.A + 1)].1 = l0 at hd ⊢
        generalize hl1 : g.nodes[(g.nodes[i].1 >>> 1).toNat - (g.A + 1)].2 = l1 at hd ⊢
        generalize hr0 : g.nodes[(g.nodes[i].2 >>> 1).toNat - (g.A + 1)].1 = r0 at hd ⊢
        generalize hr1 : g.nodes[(g.nodes[i].2 >>> 1).toNat - (g.A + 1)].2 = r1 at hd ⊢
        split at hd
        · next h1 =>
          cases hd; have heq := beq_iff_eq.mp h1; subst heq
          simp only [Aig.evalLit_xor_one]
          cases g.evalLit ρ r0 <;> cases g.evalLit ρ l1 <;> cases g.evalLit ρ r1 <;> decide
        · split at hd
          · next h2 =>
            cases hd; have heq := beq_iff_eq.mp h2; subst heq
            simp only [Aig.evalLit_xor_one]
            cases g.evalLit ρ r1 <;> cases g.evalLit ρ l1 <;> cases g.evalLit ρ r0 <;> decide
          · split at hd
            · next h3 =>
              cases hd; have heq := beq_iff_eq.mp h3; subst heq
              simp only [Aig.evalLit_xor_one]
              cases g.evalLit ρ r0 <;> cases g.evalLit ρ l0 <;> cases g.evalLit ρ r1 <;> decide
            · split at hd
              · next h4 =>
                cases hd; have heq := beq_iff_eq.mp h4; subst heq
                simp only [Aig.evalLit_xor_one]
                cases g.evalLit ρ r1 <;> cases g.evalLit ρ l0 <;> cases g.evalLit ρ r0 <;> decide
              · cases hd
      · cases hd
    · cases hd
  · cases hd

public theorem gateClauses_sat {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {i : Nat}
    (hi : i < g.nodes.size) :
    ∀ cl ∈ gateClauses g i hi, CNF.Clause.Sat (nodeEvalAssign g ρ) cl := by
  intro cl hcl
  unfold gateClauses at hcl
  cases hd : detectIte g i hi with
  | none => rw [hd] at hcl; exact andClauses_sat hwf ρ hi cl hcl
  | some ctf =>
    rcases ctf with ⟨c, t, f⟩; rw [hd] at hcl
    exact iteClauses_sat g ρ (g.A + 1 + i) c t f (detectIte_evalNode hwf ρ hd) cl hcl

/-- Main Tseitin soundness theorem:
`(tseitin g marks root).Unsat → ∀ ρ, g.evalLit ρ root = false`. -/
public theorem tseitin_sound (g : Aig) (hwf : g.Wf) (marks : Array Bool) (root : UInt32)
    (hunsat : (tseitin g marks root).Unsat) :
    ∀ ρ, g.evalLit ρ root = false := by
  unfold tseitin at hunsat
  by_cases h0 : root == 0
  · have hr : root = 0 := beq_iff_eq.mp h0
    subst hr; intro ρ; exact Aig.evalLit_zero g ρ
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hunsat
    refine tseitin_sound_of_clauses g (tseitinClauses g marks) root (fun ρ cl hcl => ?_) hunsat
    unfold tseitinClauses at hcl; rw [List.mem_flatMap] at hcl
    rcases hcl with ⟨i, hi_mem, hcl_i⟩
    rw [List.mem_range] at hi_mem; simp only [hi_mem, ↓reduceDIte] at hcl_i
    split at hcl_i
    · exact gateClauses_sat hwf ρ hi_mem cl hcl_i
    · cases hcl_i

private theorem foldl_cnf_clauses_toList (cls : List (CNF.Clause Nat)) (init : CNF Nat) :
    (cls.foldl CNF.add init).clauses.toList = init.clauses.toList ++ cls := by
  induction cls generalizing init with
  | nil => simp
  | cons cl cls ih => simp [CNF.add, ih]

private theorem litToDimacs_bounds {l : UInt32} {N : Nat} (hl : (l >>> 1).toNat < N) :
    1 ≤ (litToDimacs l).1 ∧ (litToDimacs l).1 ≤ N := by
  simp only [litToDimacs]; omega

private theorem tseitinClauses_length_le (g : Aig) (marks : Array Bool) :
    (tseitinClauses g marks).length ≤ 4 * g.nodes.size := by
  unfold tseitinClauses
  have hsub : ∀ i ∈ List.range g.nodes.size,
      (if h : i < g.nodes.size then
        if marks.getD (g.A + 1 + i) false then gateClauses g i h else []
      else []).length ≤ 4 := by
    intro i hi; rw [List.mem_range] at hi; simp only [hi, ↓reduceDIte]; split
    · unfold gateClauses
      cases detectIte g i hi with
      | none => simp [andClauses]
      | some ctf => rcases ctf with ⟨c, t, f⟩; simp [iteClauses]
    · simp
  have hsum : ∀ (xs : List Nat) (f : Nat → List (CNF.Clause Nat)),
      (∀ x ∈ xs, (f x).length ≤ 4) → (xs.flatMap f).length ≤ 4 * xs.length := by
    intro xs f hf
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx := hf x (by simp)
      have hxs := ih (fun y hy => hf y (by simp [hy]))
      omega
  simpa [List.length_range] using hsum (List.range g.nodes.size) _ hsub

private theorem tseitinClauses_lit_bounds {g : Aig} (hwf : g.Wf) (marks : Array Bool) :
    ∀ cl ∈ tseitinClauses g marks, ∀ l ∈ cl.literals,
      1 ≤ l.1 ∧ l.1 ≤ g.A + 1 + g.nodes.size := by
  intro cl hcl l hl
  unfold tseitinClauses at hcl; rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨i, hi_mem, hcl_i⟩
  rw [List.mem_range] at hi_mem; simp only [hi_mem, ↓reduceDIte] at hcl_i
  split at hcl_i
  · unfold gateClauses at hcl_i
    cases hd : detectIte g i hi_mem with
    | none =>
      rw [hd] at hcl_i
      have h1 := (hwf i hi_mem).1; have h2 := (hwf i hi_mem).2
      have hl1 := litToDimacs_bounds (N := g.A + 1 + g.nodes.size)
        (by omega : (g.nodes[i].1 >>> 1).toNat < _)
      have hl2 := litToDimacs_bounds (N := g.A + 1 + g.nodes.size)
        (by omega : (g.nodes[i].2 >>> 1).toNat < _)
      unfold andClauses at hcl_i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_i
      rcases hcl_i with rfl | rfl | rfl <;> simp only [CNF.Clause.literals_ofLiterals] at hl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;> omega
    | some ctf =>
      rcases ctf with ⟨c, t, f⟩; rw [hd] at hcl_i
      have ⟨hc, ht, hf⟩ := detectIte_bounds hwf hd
      have hlc := litToDimacs_bounds (N := g.A + 1 + g.nodes.size) (by omega : (c >>> 1).toNat < _)
      have hlt := litToDimacs_bounds (N := g.A + 1 + g.nodes.size) (by omega : (t >>> 1).toNat < _)
      have hlf := litToDimacs_bounds (N := g.A + 1 + g.nodes.size) (by omega : (f >>> 1).toNat < _)
      unfold iteClauses at hcl_i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl_i
      rcases hcl_i with rfl | rfl | rfl | rfl <;>
        simp only [CNF.Clause.literals_ofLiterals] at hl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;> omega
  · cases hcl_i

/-- `ValidDimacsCnf` holds for `tseitin g marks root` whenever the AIG and root fit below
`dimacsBound` (`2^28`). -/
public theorem validDimacs_tseitin {g : Aig} (hwf : g.Wf) (marks : Array Bool) {root : UInt32}
    (hroot : (root >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hvar : g.A + 1 + g.nodes.size < dimacsBound)
    (hcls : 4 * g.nodes.size + 1 < dimacsBound) :
    ValidDimacsCnf (tseitin g marks root) := by
  unfold tseitin
  by_cases h0 : root == 0
  · simp only [h0, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · have hle : cnfMaxVar (CNF.empty.add CNF.Clause.empty) ≤ 0 := by
        change Dimacs.cnfMaxVar _ ≤ 0
        apply Dimacs.cnfMaxVar_le_of_all
        intro cl hcl l hl
        simp only [CNF.add, CNF.empty, Array.toList_push, List.nil_append,
          List.mem_singleton] at hcl
        subst hcl; simp at hl
      have : 0 < dimacsBound := by decide
      omega
    · simp [CNF.add, CNF.empty]; decide
    · intro cl hcl l hl
      simp only [CNF.add, CNF.empty, Array.toList_push, List.nil_append,
        List.mem_singleton] at hcl
      subst hcl; simp at hl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hlist : (((tseitinClauses g marks).foldl CNF.add CNF.empty).add
        (CNF.Clause.ofLiterals [litToDimacs root])).clauses.toList =
        tseitinClauses g marks ++ [CNF.Clause.ofLiterals [litToDimacs root]] := by
      simp [CNF.add, CNF.empty, foldl_cnf_clauses_toList]
    have hlit_all : ∀ cl ∈ (((tseitinClauses g marks).foldl CNF.add CNF.empty).add
        (CNF.Clause.ofLiterals [litToDimacs root])).clauses.toList,
        ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ g.A + 1 + g.nodes.size := by
      intro cl hcl l hl
      rw [hlist, List.mem_append] at hcl
      rcases hcl with hcl | hcl
      · exact tseitinClauses_lit_bounds hwf marks cl hcl l hl
      · rw [List.mem_singleton] at hcl; subst hcl
        simp only [CNF.Clause.literals_ofLiterals, List.mem_singleton] at hl; subst hl
        exact litToDimacs_bounds hroot
    refine ⟨?_, ?_, fun cl hcl l hl => (hlit_all cl hcl l hl).1⟩
    · have := Dimacs.cnfMaxVar_le_of_all (fun cl hcl l hl => (hlit_all cl hcl l hl).2)
      change Dimacs.cnfMaxVar _ < dimacsBound; omega
    · have hsz : (((tseitinClauses g marks).foldl CNF.add CNF.empty).add
          (CNF.Clause.ofLiterals [litToDimacs root])).clauses.size =
          (tseitinClauses g marks).length + 1 := by
        rw [← Array.length_toList, hlist, List.length_append, List.length_singleton]
      have hlen := tseitinClauses_length_le g marks; omega

/-- Exact DIMACS round-trip bridge into `LratBytes.parseDimacs_encodeDimacs`. -/
public theorem parseDimacs_encodeDimacs_tseitin {g : Aig} (hwf : g.Wf) (marks : Array Bool)
    {root : UInt32} (hroot : (root >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hvar : g.A + 1 + g.nodes.size < dimacsBound)
    (hcls : 4 * g.nodes.size + 1 < dimacsBound) :
    parseDimacs (encodeDimacs (tseitin g marks root)) = some (tseitin g marks root) :=
  Dimacs.parseDimacs_encodeDimacs (validDimacs_tseitin hwf marks hroot hvar hcls)

end LeanQbe.T.Examples.Bitblast.Ref.Tseitin
