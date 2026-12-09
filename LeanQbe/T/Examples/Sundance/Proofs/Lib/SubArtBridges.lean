/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_sub_art
public import LeanQbe.T.Examples.Sundance.Check.SubArt
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.SubBvpLratBridges
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecsValidate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.SubLink
public import LeanQbe.T.Examples.Bitblast.Proofs.Full
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import Init.Omega

/-!
# Pure Soundness Bridges & Helper Specs for `StepOp.subArt` (`SubArtBridges`)

Pure `<= std3` semantic bridge library (`0` sorry, `0` unsafe, `0` `bv_decide`/`native_decide`):
1. `mkArtAssign` (`Lean.RArray PackedBitVec`) mapping `BVP1` var slots via `vmap` to `PROB` values.
2. `BvpEvalBv` / `BvpEvalBool` / `BvpNodeMatches` / `ParsedBVP1` structural node extractors.
3. Exact BitVec equivalence lemmas covering ALL 47 `Cpc.Wire.Opcodes.NodeOp` BV operators
   (`0x0040..0x006E`), Core Bool/Eq/Distinct/ITE/Purify, `ArithBvConv` (`intToBv`, `ubvToInt`,
   `sbvToInt`, `bvSize`), and 4-way `ITE` definitional conjuncts (`bvsdiv`, `bvsrem`, `bvsmod`).
4. `subArt_stepConclSound`: establishes `BvArtBridge`, invokes `StepSound.subArt_sound`, and lifts
   via `stepConclSound_of_probDag` to `StepConclSound`.
5. `bbCoreModule_ok` (`<= std3`, zero re-proofs of the 63 `bbCoreFns`) + `XFree` FrameCalc helper
   `Spec` contracts for `Check/SubArt.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open Std.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubArt
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.LratBytes

@[expose] public section

/-! ## 1. `Lean.RArray` Assignment Construction (`mkArtAssign`) -/

/-- Build a `Lean.RArray` realizing `f` on `[lo, lo + n)`. -/
def mkRArrayAux {α : Type} (f : Nat → α) : Nat → Nat → Lean.RArray α
  | lo, 0     => .leaf (f lo)
  | lo, 1     => .leaf (f lo)
  | lo, n + 2 => .branch (lo + 1) (.leaf (f lo)) (mkRArrayAux f (lo + 1) (n + 1))

/-- Semantic value of a `PROB` node packed as a `BVExpr.PackedBitVec` (Bool as `BitVec 1`). -/
noncomputable def evalProbPacked (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (tid : Nat) : BVExpr.PackedBitVec :=
  match evalDagNode (probToDag prob) M ρ tid with
  | some ⟨.bv w, x⟩ => { w := w, bv := x }
  | some ⟨.bool, p⟩ => { w := 1, bv := BitVec.ofBool (@decide p (Classical.propDecidable p)) }
  | _               => { w := 1, bv := 0#1 }

/-- `BVExpr.Assignment` induced by `(prob, M, ρ)` through `vmapBytes` (`nVars × u32`). -/
noncomputable def mkArtAssign (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (vmapBytes : List UInt8) (nVars : Nat) : BVExpr.Assignment :=
  mkRArrayAux (fun v => evalProbPacked prob M ρ (rd32Bs vmapBytes (4 * v)).toNat) 0 nVars

/-! ## 2. `BVP1` Semantic Evaluation Predicates & `vmap`/`tmap` Invariants -/

/-- `BVP1` node `nid` parses as a `.bv w` expression evaluating to `v` under `assign`. -/
def BvpEvalBv (nodes : BinTree ProgNode) (assign : BVExpr.Assignment)
    (nid w : Nat) (v : BitVec w) : Prop :=
  ∃ e : BVExpr w, nodes.get? nid = some (.bv w e) ∧ e.eval assign = v

/-- `BVP1` node `nid` parses as a `.bool` expression evaluating to `true ↔ P` under `assign`. -/
def BvpEvalBool (nodes : BinTree ProgNode) (assign : BVExpr.Assignment)
    (nid : Nat) (P : Prop) : Prop :=
  ∃ e : BVLogicalExpr, nodes.get? nid = some (.bool e) ∧ (e.eval assign = true ↔ P)

/-- `vmapBytes` (`nVars × u32`) matches `BVP1`'s variable table 1-to-1 with `PROB` sorts. -/
def ArtVmapValid (prob : SundanceProb) (progBytes vmapBytes : List UInt8) (nVars : Nat) : Prop :=
  nVars = u32At progBytes 2 ∧
  4 * nVars ≤ vmapBytes.length ∧
  ∀ v < nVars,
    u32At progBytes (8 + 2 * v) = v ∧
    let vtid := (rd32Bs vmapBytes (4 * v)).toNat
    let vw := u32At progBytes (8 + 2 * v + 1)
    vtid < prob.nodes.size ∧
    ∃ vn : NodeRec, prob.nodes[vtid]? = some vn ∧
    ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
      ((vsr.kind = .bv ∧ vsr.a.toNat = vw) ∨ (vsr.kind = .bool ∧ vw = 1))

/-- Semantic agreement between `PROB` node `tid` and `BVP1` node `nid` under `assign`. -/
def BvpNodeMatches (prob : SundanceProb) (M : Model (probToSig prob)) (ρ : VarEnv M)
    (assign : BVExpr.Assignment) (nodes : BinTree ProgNode) (tid nid : Nat) : Prop :=
  ∃ n : NodeRec, prob.nodes[tid]? = some n ∧
  ∃ sr : SortRec, prob.sorts[n.sortId.toNat]? = some sr ∧
    ((sr.kind = .bv ∧ BvpEvalBv nodes assign nid sr.a.toNat
        (evalBvNode prob M ρ sr.a.toNat tid)) ∨
     (sr.kind = .bool ∧ BvpEvalBool nodes assign nid
        (evalBoolNode (probToDag prob) M ρ (UInt32.ofNat tid))))

/-- Prefix agreement invariant: every mapped `PROB` node `k < upto` matches `tmap[k]`. -/
def ArtTmapValid (prob : SundanceProb) (M : Model (probToSig prob)) (ρ : VarEnv M)
    (assign : BVExpr.Assignment) (nodes : BinTree ProgNode)
    (tmapBytes : List UInt8) (upto : Nat) : Prop :=
  upto ≤ prob.nodes.size ∧
  4 * upto ≤ tmapBytes.length ∧
  ∀ k < upto,
    let bn := rd32Bs tmapBytes (4 * k)
    bn ≠ 0xFFFFFFFF → BvpNodeMatches prob M ρ assign nodes k bn.toNat

/-- Integer evaluation of an `.int`-sorted `PROB` node (defaults to `0`). -/
noncomputable def evalIntNodeArt (prob : SundanceProb) (M : Model (probToSig prob))
    (ρ : VarEnv M) (tid : Nat) : Int :=
  match evalDagNode (probToDag prob) M ρ tid with
  | some ⟨.int, x⟩ => x
  | _              => 0

/-- Exact `BVP1` node byte offset (`32 + 8*nv + 4*nc + 20*nid`). -/
def bvpNodeByteOff (progBytes : List UInt8) (nid : Nat) : Nat :=
  4 * (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * nid)

/-- Extract the 5 `u32` words `(op, w, a, b, c)` of `BVP1` node `nid`. -/
def bvpNodeField (progBytes : List UInt8) (nid field : Nat) : Nat :=
  u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * nid + field)

end -- @[expose] public section

public section

/-! ## 3. `mkRArrayAux`, `u32At` ↔ `rd32Bs`, and `ParsedBVP1` Extractors -/

theorem mkRArrayAux_get {α : Type} (f : Nat → α) :
    ∀ (n lo i : Nat), i < n → (mkRArrayAux f lo n).get (lo + i) = f (lo + i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, lo, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | n + 2, lo, 0, _ => by
    simp only [mkRArrayAux, Lean.RArray.get, Nat.add_zero]
    have hble : Nat.ble (lo + 1) lo = false := by
      cases h : Nat.ble (lo + 1) lo
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    simp [hble]
  | n + 2, lo, i + 1, hi => by
    simp only [mkRArrayAux, Lean.RArray.get]
    have hble : Nat.ble (lo + 1) (lo + (i + 1)) = true := Nat.ble_eq.mpr (by omega)
    simp only [hble]
    have heq : lo + (i + 1) = (lo + 1) + i := by omega
    rw [heq]
    exact mkRArrayAux_get f (n + 1) (lo + 1) i (by omega)

theorem mkArtAssign_get {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {vmapBytes : List UInt8} {nVars v : Nat} (hv : v < nVars) :
    (mkArtAssign prob M ρ vmapBytes nVars).get v =
      evalProbPacked prob M ρ (rd32Bs vmapBytes (4 * v)).toNat := by
  unfold mkArtAssign
  have h := mkRArrayAux_get
    (fun k => evalProbPacked prob M ρ (rd32Bs vmapBytes (4 * k)).toNat) nVars 0 v hv
  rwa [Nat.zero_add] at h

private theorem nat_testBit_byte_pack (b0 b1 b2 b3 : UInt8) (i : Nat) :
    (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))).testBit i =
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) |||
       (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toNat.testBit i := by
  have hval : (b0.toUInt32 ||| (b1.toUInt32 <<< 8) |||
      (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toNat =
      ((b0.toBitVec.setWidth 32) ||| ((b1.toBitVec.setWidth 32) <<< 8) |||
       ((b2.toBitVec.setWidth 32) <<< 16) ||| ((b3.toBitVec.setWidth 32) <<< 24)).toNat := rfl
  rw [hval, BitVec.testBit_toNat]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have hdiv : ∀ (x y : Nat), x < 256 → (x + 256 * y) / 256 = y := fun x y hx => by omega
  have hmod : ∀ (x y : Nat), x < 256 → (x + 256 * y) % 256 = x := fun x y hx => by omega
  have hsh : ∀ (n s k : Nat), (n / 2 ^ s).testBit k = n.testBit (s + k) := fun n s k => by
    rw [Nat.testBit_div_two_pow, Nat.add_comm]
  have hlt_b : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toNat.testBit k = false := fun b k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) hk))
  by_cases hi8 : i < 8
  · have htb : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))).testBit i =
        b0.toNat.testBit i := by
      have h := Nat.testBit_mod_two_pow
        (x := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) (j := 8) (i := i)
      rw [show (2 ^ 8 : Nat) = 256 from rfl, hmod _ _ h0, decide_eq_true hi8, Bool.true_and] at h
      exact h.symm
    rw [htb, show b0.toBitVec.getLsbD i = b0.toNat.testBit i from rfl]
    simp [show i < 32 by omega, hi8, show i < 16 by omega, show i < 24 by omega]
  · by_cases hi16 : i < 16
    · have htb : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))).testBit i =
          b1.toNat.testBit (i - 8) := by
        have h1' : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))).testBit
            (8 + (i - 8)) = (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)).testBit (i - 8) := by
          rw [← hsh _ 8 (i - 8), show (2 ^ 8 : Nat) = 256 from rfl, hdiv _ _ h0]
        rw [show i = 8 + (i - 8) by omega, h1']
        have h := Nat.testBit_mod_two_pow
          (x := b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) (j := 8) (i := i - 8)
        rw [show (2 ^ 8 : Nat) = 256 from rfl, hmod _ _ h1,
          decide_eq_true (by omega : i - 8 < 8), Bool.true_and] at h
        rw [← h, show 8 + (i - 8) - 8 = i - 8 by omega]
      rw [htb, show b0.toBitVec.getLsbD i = b0.toNat.testBit i from rfl,
        show b1.toBitVec.getLsbD (i - 8) = b1.toNat.testBit (i - 8) from rfl,
        hlt_b b0 i (by omega)]
      simp [show i < 32 by omega, hi8, hi16, show i - 8 < 32 by omega, show i < 24 by omega]
    · by_cases hi24 : i < 24
      · have htb : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))).testBit i =
            b2.toNat.testBit (i - 16) := by
          have h1' : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))).testBit
              (16 + (i - 16)) = (b2.toNat + 256 * b3.toNat).testBit (i - 16) := by
            rw [← hsh _ 16 (i - 16), show (2 ^ 16 : Nat) = 256 * 256 from rfl,
              ← Nat.div_div_eq_div_mul, hdiv _ _ h0, hdiv _ _ h1]
          rw [show i = 16 + (i - 16) by omega, h1']
          have h := Nat.testBit_mod_two_pow (x := b2.toNat + 256 * b3.toNat) (j := 8) (i := i - 16)
          rw [show (2 ^ 8 : Nat) = 256 from rfl, hmod _ _ h2,
            decide_eq_true (by omega : i - 16 < 8), Bool.true_and] at h
          rw [← h, show 16 + (i - 16) - 16 = i - 16 by omega]
        rw [htb, show b0.toBitVec.getLsbD i = b0.toNat.testBit i from rfl,
          show b1.toBitVec.getLsbD (i - 8) = b1.toNat.testBit (i - 8) from rfl,
          show b2.toBitVec.getLsbD (i - 16) = b2.toNat.testBit (i - 16) from rfl,
          hlt_b b0 i (by omega), hlt_b b1 (i - 8) (by omega)]
        simp [show i < 32 by omega, hi8, hi16, hi24, show i - 16 < 32 by omega]
      · by_cases hi32 : i < 32
        · have htb : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))).testBit i =
              b3.toNat.testBit (i - 24) := by
            have h1' : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))).testBit
                (24 + (i - 24)) = b3.toNat.testBit (i - 24) := by
              rw [← hsh _ 24 (i - 24), show (2 ^ 24 : Nat) = 256 * 256 * 256 from rfl,
                ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                hdiv _ _ h0, hdiv _ _ h1, hdiv _ _ h2]
            rw [show i = 24 + (i - 24) by omega, h1', show 24 + (i - 24) - 24 = i - 24 by omega]
          rw [htb, show b0.toBitVec.getLsbD i = b0.toNat.testBit i from rfl,
            show b1.toBitVec.getLsbD (i - 8) = b1.toNat.testBit (i - 8) from rfl,
            show b2.toBitVec.getLsbD (i - 16) = b2.toNat.testBit (i - 16) from rfl,
            show b3.toBitVec.getLsbD (i - 24) = b3.toNat.testBit (i - 24) from rfl,
            hlt_b b0 i (by omega), hlt_b b1 (i - 8) (by omega), hlt_b b2 (i - 16) (by omega)]
          simp [hi32, hi8, hi16, hi24, show i - 24 < 32 by omega]
        · have hlt32 :
              b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 := by
            omega
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt32
            (Nat.pow_le_pow_right (by omega) (by omega)))]
          simp [hi32]

theorem u32At_eq_rd32Bs (bs : List UInt8) (idx : Nat) :
    u32At bs idx = (rd32Bs bs (4 * idx)).toNat := by
  unfold u32At u32OfBytesLE rd32Bs
  exact Nat.eq_of_testBit_eq (nat_testBit_byte_pack _ _ _ _)

theorem bvpEvalBv_var {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w slot : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opVar)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = slot)
    (hslot : slot < u32At bs 2) (hidx : u32At bs (8 + 2 * slot) = slot)
    (hvw : u32At bs (8 + 2 * slot + 1) = w)
    (assign : BVExpr.Assignment) :
    BvpEvalBv nodes assign nid w (BitVec.truncate w (assign.get slot).bv) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha] at hdec
  unfold decodeNode at hdec
  simp only [opVar, Nat.blt, hp.vars_get slot hslot, hvw, Nat.beq_refl,
    Option.some.injEq] at hdec
  subst hdec
  exact ⟨.var (u32At bs (8 + 2 * slot)), hget, by rw [hidx, BVExpr.eval_var]⟩

theorem bvpEvalBv_const {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w off : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opConst)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = off)
    (assign : BVExpr.Assignment) :
    ∃ val : Nat, readConstNatAux cwords off ((w + 31) / 32) 0 = some val ∧
      BvpEvalBv nodes assign nid w (BitVec.ofNat w val) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha] at hdec
  unfold decodeNode at hdec
  simp only [opConst, Nat.blt, Nat.beq] at hdec
  cases hrc : readConstNatAux cwords off ((w + 31) / 32) 0 with
  | none => rw [hrc] at hdec; cases hdec
  | some val =>
    rw [hrc, Option.some.injEq] at hdec; subst hdec
    exact ⟨val, rfl, .const (BitVec.ofNat w val), hget, rfl⟩

theorem bvpEvalBv_bin {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a b op : Nat}
    {va vb : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b)
    (hva : BvpEvalBv nodes assign a w va) (hvb : BvpEvalBv nodes assign b w vb) :
    (op = opAnd → BvpEvalBv nodes assign nid w (va &&& vb)) ∧
    (op = opOr  → BvpEvalBv nodes assign nid w (va ||| vb)) ∧
    (op = opXor → BvpEvalBv nodes assign nid w (va ^^^ vb)) ∧
    (op = opAdd → BvpEvalBv nodes assign nid w (va + vb)) ∧
    (op = opMul → BvpEvalBv nodes assign nid w (va * vb)) ∧
    (op = opUdiv → BvpEvalBv nodes assign nid w (va / vb)) ∧
    (op = opUmod → BvpEvalBv nodes assign nid w (va % vb)) ∧
    (op = opShl  → BvpEvalBv nodes assign nid w (va <<< vb.toNat)) ∧
    (op = opUshr → BvpEvalBv nodes assign nid w (va >>> vb.toNat)) ∧
    (op = opAshr → BvpEvalBv nodes assign nid w (va.sshiftRight vb.toNat)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  obtain ⟨eb, heb, hevb⟩ := hvb
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    intro h; subst h; unfold decodeNode at hdec
    try unfold mkBvBin at hdec
    simp only [opAnd, opOr, opXor, opAdd, opMul, opUdiv, opUmod, opShl, opUshr, opAshr,
      Nat.blt, Nat.beq, hea, heb, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVExpr.eval_bin, BVBinOp.eval, heva, hevb,
      BVExpr.eval_shiftLeft, BVExpr.eval_shiftRight, BVExpr.eval_arithShiftRight,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight']⟩)

theorem bvpEvalBv_un {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a b op : Nat}
    {va : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b)
    (hva : BvpEvalBv nodes assign a w va) :
    (op = opNot  → BvpEvalBv nodes assign nid w (~~~va)) ∧
    (op = opRotL → BvpEvalBv nodes assign nid w (va.rotateLeft b)) ∧
    (op = opRotR → BvpEvalBv nodes assign nid w (va.rotateRight b)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  refine ⟨?_, ?_, ?_⟩ <;> (
    intro h; subst h; unfold decodeNode mkBvUn at hdec
    simp only [opNot, opRotL, opRotR, Nat.blt, Nat.beq, hea, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVExpr.eval_un, BVUnOp.eval, heva]⟩)

theorem bvpEvalBv_extract {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w lo a aw : Nat}
    {va : BitVec aw} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opExtract)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = lo)
    (hb : bvpNodeField bs nid 3 = a) (hva : BvpEvalBv nodes assign a aw va) :
    BvpEvalBv nodes assign nid w (BitVec.extractLsb' lo w va) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  unfold decodeNode at hdec
  simp only [opExtract, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec
  subst hdec
  exact ⟨_, hget, by simp [BVExpr.eval_extract, heva]⟩

theorem bvpEvalBv_append {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a b wa wb : Nat}
    {va : BitVec wa} {vb : BitVec wb} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opAppend)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b) (hsum : w = wa + wb)
    (hva : BvpEvalBv nodes assign a wa va) (hvb : BvpEvalBv nodes assign b wb vb) :
    BvpEvalBv nodes assign nid w (hsum ▸ (va ++ vb)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  obtain ⟨eb, heb, hevb⟩ := hvb
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  unfold decodeNode at hdec
  simp only [opAppend, Nat.blt, Nat.beq, hea, heb, hsum, ↓reduceDIte, Option.some.injEq] at hdec
  subst hdec; subst hsum
  exact ⟨_, hget, by simp [BVExpr.eval_append, heva, hevb]⟩

theorem bvpEvalBv_replicate {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a wa k : Nat}
    {va : BitVec wa} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opReplicate)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = k) (hprod : w = wa * k)
    (hva : BvpEvalBv nodes assign a wa va) :
    BvpEvalBv nodes assign nid w (hprod ▸ BitVec.replicate k va) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  unfold decodeNode at hdec
  simp only [opReplicate, Nat.blt, Nat.beq, hea, hprod, ↓reduceDIte, Option.some.injEq] at hdec
  subst hdec; subst hprod
  exact ⟨_, hget, by simp [BVExpr.eval_replicate, heva]⟩

theorem bvpEvalBool_pred {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a b w op : Nat}
    {va vb : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b)
    (hva : BvpEvalBv nodes assign a w va) (hvb : BvpEvalBv nodes assign b w vb) :
    (op = opEq  → BvpEvalBool nodes assign nid (va = vb)) ∧
    (op = opUlt → BvpEvalBool nodes assign nid (va.ult vb = true)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  obtain ⟨eb, heb, hevb⟩ := hvb
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  constructor
  · intro h; subst h; unfold decodeNode mkPredBin at hdec
    simp only [opEq, Nat.blt, Nat.beq, hea, heb, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval, heva, hevb]⟩
  · intro h; subst h; unfold decodeNode mkPredBin at hdec
    simp only [opUlt, Nat.blt, Nat.beq, hea, heb, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval, heva, hevb]⟩

theorem bvpEvalBool_getLsbD {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a bit w : Nat}
    {va : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opGetLsbD)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = bit) (hva : BvpEvalBv nodes assign a w va) :
    BvpEvalBool nodes assign nid (va.getLsbD bit = true) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  unfold decodeNode at hdec
  simp only [opGetLsbD, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec
  subst hdec
  exact ⟨_, hget, by simp [BVLogicalExpr.eval, BVPred.eval, heva]⟩

theorem bvpEvalBool_bconst {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid bit : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opBConst)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = bit)
    (assign : BVExpr.Assignment) :
    (bit = 1 → BvpEvalBool nodes assign nid True) ∧
    (bit = 0 → BvpEvalBool nodes assign nid False) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha] at hdec
  constructor <;> (
    intro h; subst h; unfold decodeNode at hdec
    simp only [opBConst, Nat.blt, Nat.beq] at hdec
    have h1 : (true && Nat.ble 2 2) = true := rfl
    have h0 : (true && Nat.ble 1 2) = true := rfl
    try rw [h1] at hdec
    try rw [h0] at hdec
    simp only [Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval]⟩)

theorem bvpEvalBool_bnot {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a : Nat} {P : Prop}
    {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opBNot)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hpa : BvpEvalBool nodes assign a P) :
    BvpEvalBool nodes assign nid (¬ P) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hpa
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha] at hdec
  unfold decodeNode at hdec
  simp only [opBNot, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec
  subst hdec
  refine ⟨_, hget, ?_⟩
  simp only [BVLogicalExpr.eval, Bool.not_eq_true']
  cases h : ea.eval assign <;> simp [h] at heva ⊢ <;> exact heva

theorem bvpEvalBool_gate {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a b op : Nat} {P Q : Prop}
    {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b)
    (hpa : BvpEvalBool nodes assign a P) (hpb : BvpEvalBool nodes assign b Q) :
    (op = opGateAnd → BvpEvalBool nodes assign nid (P ∧ Q)) ∧
    (op = opGateOr  → BvpEvalBool nodes assign nid (P ∨ Q)) ∧
    (op = opGateXor → BvpEvalBool nodes assign nid (Core.smtXor P Q)) ∧
    (op = opGateBeq → BvpEvalBool nodes assign nid (P ↔ Q)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hpa
  obtain ⟨eb, heb, hevb⟩ := hpb
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; unfold decodeNode mkGateNode at hdec
    simp only [opGateAnd, Nat.blt, Nat.beq, hea, heb, Option.some.injEq] at hdec; subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, Gate.eval, heva, hevb]⟩
  · intro h; subst h; unfold decodeNode mkGateNode at hdec
    simp only [opGateOr, Nat.blt, Nat.beq, hea, heb, Option.some.injEq] at hdec; subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, Gate.eval, heva, hevb]⟩
  · intro h; subst h; unfold decodeNode mkGateNode at hdec
    simp only [opGateXor, Nat.blt, Nat.beq, hea, heb, Option.some.injEq] at hdec; subst hdec
    refine ⟨_, hget, ?_⟩
    simp only [BVLogicalExpr.eval, Gate.eval, Core.smtXor]
    cases ha' : ea.eval assign <;> cases hb' : eb.eval assign <;>
      simp [ha', hb'] at heva hevb ⊢
    · exact ⟨fun hp => absurd hp heva, fun _ => hevb⟩
    · exact Or.inr ⟨heva, hevb⟩
    · exact Or.inl ⟨heva, hevb⟩
    · exact ⟨fun _ => hevb, fun hnp => absurd heva hnp⟩
  · intro h; subst h; unfold decodeNode mkGateNode at hdec
    simp only [opGateBeq, Nat.blt, Nat.beq, hea, heb, Option.some.injEq] at hdec; subst hdec
    refine ⟨_, hget, ?_⟩
    simp only [BVLogicalExpr.eval, Gate.eval]
    cases ha' : ea.eval assign <;> cases hb' : eb.eval assign <;>
      simp [ha', hb'] at heva hevb ⊢
    · exact ⟨fun h => absurd h heva, fun h => absurd h hevb⟩
    · exact fun h => heva (h.mpr hevb)
    · exact fun h => hevb (h.mp heva)
    · exact ⟨fun _ => hevb, fun _ => heva⟩

theorem bvpEvalBool_ite {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a b c : Nat} {C P Q : Prop}
    {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opIte)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b) (hc : bvpNodeField bs nid 4 = c)
    (hpc : BvpEvalBool nodes assign a C) (hpt : BvpEvalBool nodes assign b P)
    (hpe : BvpEvalBool nodes assign c Q) :
    BvpEvalBool nodes assign nid (Core.smtIte C P Q) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hpc
  obtain ⟨eb, heb, hevb⟩ := hpt
  obtain ⟨ec, hec, hevc⟩ := hpe
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb, hc] at hdec
  unfold decodeNode at hdec
  simp only [opIte, Nat.blt, Nat.beq, hea, heb, hec, Option.some.injEq] at hdec
  subst hdec
  refine ⟨_, hget, ?_⟩
  simp only [BVLogicalExpr.eval, Core.smtIte]
  cases ha' : ea.eval assign <;> simp [ha'] at heva ⊢
  · simp only [heva, ↓reduceIte]; exact hevc
  · simp only [heva, ↓reduceIte]; exact hevb

theorem bvpEvalBool_iff_congr {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nid : Nat} {P Q : Prop} (h : BvpEvalBool nodes assign nid P) (hiff : P ↔ Q) :
    BvpEvalBool nodes assign nid Q := by
  obtain ⟨e, he, hev⟩ := h
  exact ⟨e, he, hev.trans hiff⟩

/-! ## 4. Pure BitVec 47-Op Algebraic Equivalence Lemmas (`<= std3`) -/

theorem bv_neg_eq_not_add_one {w : Nat} (x : BitVec w) : ~~~x + 1#w = -x := by
  rw [BitVec.neg_eq_not_add]

theorem bv_allOnes_eq_not_zero (w : Nat) : ~~~(0#w) = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bv_intMin_eq_append {w : Nat} (hw : 1 < w) :
    have hsum : w = 1 + (w - 1) := by omega
    hsum ▸ ((1#1) ++ (0#(w - 1))) = BitVec.intMin w := by
  intro hsum
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcast : ∀ (m n : Nat) (h : m = n) (x : BitVec n) (j : Nat),
      (h ▸ x).getLsbD j = x.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [hcast w (1 + (w - 1)) hsum _ i, BitVec.getLsbD_append, BitVec.getLsbD_intMin]
  by_cases hlt : i < w - 1
  · simp [hlt, show ¬ (i + 1 = w) by omega]
  · have hiw : i = w - 1 := by omega
    subst hiw
    simp [Nat.lt_irrefl, show w - 1 + 1 = w by omega, show w - 1 - (w - 1) = 0 by omega]

theorem bv_zeroExtend_eq_append {xw k : Nat} (x : BitVec xw) :
    have hsum : xw + k = k + xw := Nat.add_comm xw k
    hsum ▸ ((0#k) ++ x) = BitVec.zeroExtend (xw + k) x := by
  intro hsum
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec n) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [hcast _ _ hsum _ i, BitVec.getLsbD_append, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hlt : i < xw
  · simp [hlt, hi]
  · simp only [hlt, ↓reduceIte, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
      (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem bv_signExtend_eq_append {xw k : Nat} (hxw : 0 < xw) (_hk : 0 < k) (x : BitVec xw) :
    have hsum : xw + k = k + xw := Nat.add_comm xw k
    have hrep : k = 1 * k := (Nat.one_mul k).symm
    let hi : BitVec k := hrep ▸ BitVec.replicate k (BitVec.extractLsb' (xw - 1) 1 x)
    hsum ▸ (hi ++ x) = BitVec.signExtend (xw + k) x := by
  intro hsum hrep hi
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec n) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [hcast _ _ hsum _ i, BitVec.getLsbD_append, BitVec.getLsbD_signExtend]
  by_cases hlt : i < xw
  · simp [hlt, hiLt]
  · simp only [hlt, ↓reduceIte, hiLt, decide_true, Bool.true_and]
    dsimp only [hi]
    rw [hcast _ _ hrep _ (i - xw), BitVec.getLsbD_replicate, BitVec.getLsbD_extractLsb',
      BitVec.msb_eq_getLsbD_last]
    have hmod : (i - xw) % 1 = 0 := Nat.mod_one _
    simp [hmod, show (0 : Nat) < 1 by omega, show xw - 1 < xw by omega,
      show i - xw < k by omega]

private theorem two_pow_eq_mul_two {w : Nat} (hw : 0 < w) :
    2 ^ w = 2 ^ (w - 1) * 2 := by
  conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]

private theorem int_natCast_two_pow (k : Nat) : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by
  simp

private theorem two_pow_int_eq_two_mul {w : Nat} (hw : 0 < w) :
    (2 ^ w : Int) = 2 * 2 ^ (w - 1) := by
  have h : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    rw [two_pow_eq_mul_two hw, Nat.mul_comm]
  exact_mod_cast h

private theorem bv_toInt_ge_neg {w : Nat} (hw : 0 < w) (x : BitVec w) :
    -(2 ^ (w - 1) : Int) ≤ x.toInt := by
  have hpow := two_pow_eq_mul_two hw
  have hc1 := int_natCast_two_pow (w - 1)
  have hc2 := int_natCast_two_pow w
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem bv_toInt_lt_pos {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toInt < 2 ^ (w - 1) := by
  have hpow := two_pow_eq_mul_two hw
  have hc1 := int_natCast_two_pow (w - 1)
  have hc2 := int_natCast_two_pow w
  have hx := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem bv_is_zero_bv1 {w : Nat} (hw : 0 < w) (x : BitVec w) :
    ~~~(BitVec.extractLsb' (w - 1) 1 (x ||| (-x))) = BitVec.ofBool (x == 0#w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_ofBool, Nat.add_zero, show (0 : Nat) < 1 by omega, decide_true,
    Bool.true_and]
  by_cases hx : x = 0#w
  · subst hx; simp [BitVec.neg_zero]
  · simp only [beq_eq_false_iff_ne.mpr hx]
    have hpow := two_pow_eq_mul_two hw
    have hmsb : x.getLsbD (w - 1) = true ∨ (-x).getLsbD (w - 1) = true := by
      have hne : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq (by simpa using h0))
      by_cases h1 : x.getLsbD (w - 1) = true
      · exact Or.inl h1
      · right
        have hlt : x.toNat < 2 ^ (w - 1) := by
          have hbit : x.getLsbD (w - 1) = false := by cases h : x.getLsbD (w - 1) <;> simp_all
          rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide] at hbit
          have : ¬ (2 ^ (w - 1) ≤ x.toNat) := by simpa using hbit
          omega
        have hneg : (-x).toNat = 2 ^ w - x.toNat := by
          rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega)]
        rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
        simp [hneg]; omega
    rcases hmsb with h1 | h1 <;> simp [h1]

theorem bv_smtUDiv_eq_or_mask {w : Nat} (_hw : 0 < w) (x y : BitVec w) :
    have hrep : w = 1 * w := (Nat.one_mul w).symm
    (x / y) ||| (hrep ▸ BitVec.replicate w (BitVec.ofBool (y == 0#w))) = BitVec.smtUDiv x y := by
  intro hrep
  unfold BitVec.smtUDiv
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec n) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [BitVec.getLsbD_or, hcast _ _ hrep _ i, BitVec.getLsbD_replicate]
  by_cases hy : y = 0#w
  · subst hy; simp [hi, Nat.mod_one]
  · simp [hy, hi, Nat.mod_one, beq_eq_false_iff_ne.mpr hy]

theorem bv_comp_eq_is_zero_xor {w : Nat} (x y : BitVec w) :
    BitVec.ofBool ((x ^^^ y) == 0#w) = BitVec.ofBool (x == y) := by
  congr 1
  by_cases h : x = y
  · subst h; simp
  · have hne : x ^^^ y ≠ 0#w := fun hz => h (BitVec.xor_eq_zero_iff.mp hz)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private theorem bv_xor_intMin_eq_add {w : Nat} (hw : 0 < w) (z : BitVec w) :
    z ^^^ BitVec.intMin w = z + BitVec.intMin w := by
  have hpow := two_pow_eq_mul_two hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have htop : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_intMin, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_intMin]
  change (z.getLsbD i ^^ decide (i + 1 = w)) = ((z + BitVec.intMin w).toNat).testBit i
  rw [BitVec.toNat_add, htop]
  by_cases hlt : i < w - 1
  · have hneq : ¬ (i + 1 = w) := by omega
    simp only [hneq, decide_false, Bool.bne_false]
    have htb : ((z.toNat + 2 ^ (w - 1)) % 2 ^ w).testBit i =
        (z.toNat + 2 ^ (w - 1)).testBit i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    rw [htb, show 2 ^ (w - 1) = 2 ^ (i + 1) * 2 ^ (w - 1 - (i + 1)) by
      rw [← Nat.pow_add]; congr 1; omega]
    have hmod : (z.toNat + 2 ^ (i + 1) * 2 ^ (w - 1 - (i + 1))) % 2 ^ (i + 1) =
        z.toNat % 2 ^ (i + 1) := Nat.add_mul_mod_self_left _ _ _
    have h1 := Nat.testBit_mod_two_pow (x := z.toNat + 2 ^ (i + 1) * 2 ^ (w - 1 - (i + 1)))
      (j := i + 1) (i := i)
    have h2 := Nat.testBit_mod_two_pow (x := z.toNat) (j := i + 1) (i := i)
    rw [hmod, decide_eq_true (Nat.lt_succ_self i), Bool.true_and] at h1
    rw [decide_eq_true (Nat.lt_succ_self i), Bool.true_and] at h2
    rw [← h1, h2]; rfl
  · have hiw : i = w - 1 := by omega
    subst hiw
    simp only [show w - 1 + 1 = w by omega, decide_true, Bool.bne_true]
    have hz := z.isLt
    have hmod : (z.toNat + 2 ^ (w - 1)) % 2 ^ w =
        if z.toNat < 2 ^ (w - 1) then z.toNat + 2 ^ (w - 1) else z.toNat - 2 ^ (w - 1) := by
      by_cases h : z.toNat < 2 ^ (w - 1)
      · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [h, ↓reduceIte]
        rw [show z.toNat + 2 ^ (w - 1) = 2 ^ w + (z.toNat - 2 ^ (w - 1)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hmsb : ∀ n : Nat, n < 2 ^ w → (n.testBit (w - 1) = decide (2 ^ (w - 1) ≤ n)) := by
      intro n hn
      have hdiv : n / 2 ^ (w - 1) = if 2 ^ (w - 1) ≤ n then 1 else 0 := by
        split <;> rename_i h'
        · have h1 : 1 ≤ n / 2 ^ (w - 1) := Nat.div_pos h' hpos
          have h2 : n / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        · exact Nat.div_eq_of_lt (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      split <;> rename_i h' <;> simp [h']
    by_cases h : z.toNat < 2 ^ (w - 1)
    · simp only [h, ↓reduceIte]
      rw [hmsb _ (by omega), show z.getLsbD (w - 1) = z.toNat.testBit (w - 1) from rfl, hmsb _ hz]
      simp [show ¬ (2 ^ (w - 1) ≤ z.toNat) by omega,
        show 2 ^ (w - 1) ≤ z.toNat + 2 ^ (w - 1) by omega]
    · simp only [h, ↓reduceIte]
      rw [hmsb _ (by omega), show z.getLsbD (w - 1) = z.toNat.testBit (w - 1) from rfl, hmsb _ hz]
      simp [show 2 ^ (w - 1) ≤ z.toNat by omega,
        show ¬ (2 ^ (w - 1) ≤ z.toNat - 2 ^ (w - 1)) by omega]

theorem bv_slt_eq_ult_xor_intMin {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.slt y = (x ^^^ BitVec.intMin w).ult (y ^^^ BitVec.intMin w) := by
  have hpow := two_pow_eq_mul_two hw
  have hpowI := two_pow_int_eq_two_mul hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have htop : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_intMin, Nat.mod_eq_of_lt (by omega)]
  have hflip : ∀ z : BitVec w,
      ((z ^^^ BitVec.intMin w).toNat : Int) = z.toInt + 2 ^ (w - 1) := by
    intro z
    have hc1 := int_natCast_two_pow (w - 1)
    have hc2 := int_natCast_two_pow w
    rw [bv_xor_intMin_eq_add hw, BitVec.toNat_add, htop, BitVec.toInt_eq_toNat_cond]
    have hz := z.isLt
    by_cases hlt : 2 * z.toNat < 2 ^ w
    · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [hlt, ↓reduceIte]
      rw [show z.toNat + 2 ^ (w - 1) = 2 ^ w + (z.toNat - 2 ^ (w - 1)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, BitVec.ult_iff_toNat_lt]
  have hx := hflip x; have hy := hflip y
  omega

theorem bv_negOverflow_eq_intMin {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.negOverflow = (x == BitVec.intMin w) := by
  unfold BitVec.negOverflow
  have hpow := two_pow_eq_mul_two hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have him : (BitVec.intMin w).toInt = -(2 ^ (w - 1) : Int) := by
    rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (by omega)]; simp
  rw [← him]
  by_cases h : x = BitVec.intMin w
  · subst h; simp
  · have hne : x.toInt ≠ (BitVec.intMin w).toInt := fun heq => h (BitVec.eq_of_toInt_eq heq)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

theorem bv_uaddOverflow_eq_ult {w : Nat} (x y : BitVec w) :
    x.uaddOverflow y = (x + y).ult x := by
  apply Bool.eq_iff_iff.mpr
  unfold BitVec.uaddOverflow
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add, decide_eq_true_iff]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hsum : x.toNat + y.toNat = 2 ^ w + (x.toNat + y.toNat - 2 ^ w) := by omega
    have hm : (x.toNat + y.toNat) % 2 ^ w = x.toNat + y.toNat - 2 ^ w := by
      conv => lhs; rw [hsum]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm]; omega

theorem bv_usubOverflow_eq_ult {w : Nat} (x y : BitVec w) :
    x.usubOverflow y = x.ult y := by
  apply Bool.eq_iff_iff.mpr
  unfold BitVec.usubOverflow
  rw [BitVec.ult_iff_toNat_lt, decide_eq_true_iff]

private theorem bv_msb_iff_toInt_neg {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.getLsbD (w - 1) = true ↔ x.toInt < 0 := by
  have hpow := two_pow_eq_mul_two hw
  have hc2 := int_natCast_two_pow w
  rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp [h, show ¬ (2 ^ (w - 1) ≤ x.toNat) by omega]
  · simp [h, show 2 ^ (w - 1) ≤ x.toNat by omega]; omega

private theorem bmod_two_pow_eq {w : Nat} (hw : 0 < w) {a : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ a) (hhi : a < 2 ^ (w - 1)) :
    a.bmod (2 ^ w) = a := by
  have hpow := two_pow_int_eq_two_mul hw
  have hcast : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
  exact Int.bmod_eq_of_le_mul_two (by rw [hcast]; omega) (by rw [hcast]; omega)

private theorem bmod_add_two_pow {w : Nat} (a k : Int) :
    (a + k * (2 ^ w : Nat)).bmod (2 ^ w) = a.bmod (2 ^ w) := by
  simp only [Int.bmod_def, Int.add_mul_emod_self_right]

theorem bv_saddOverflow_eq_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.saddOverflow y =
      ((x.getLsbD (w - 1) == y.getLsbD (w - 1)) &&
       (x.getLsbD (w - 1) ^^ (x + y).getLsbD (w - 1))) := by
  unfold BitVec.saddOverflow
  have hpow := two_pow_int_eq_two_mul hw
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have hadd : (x + y).toInt =
      if x.toInt + y.toInt ≥ 2 ^ (w - 1) then x.toInt + y.toInt - 2 ^ w
      else if x.toInt + y.toInt < -2 ^ (w - 1) then x.toInt + y.toInt + 2 ^ w
      else x.toInt + y.toInt := by
    rw [BitVec.toInt_add]
    by_cases hhi : x.toInt + y.toInt ≥ 2 ^ (w - 1)
    · simp only [hhi, ↓reduceIte]
      have hs := bmod_add_two_pow (w := w) (x.toInt + y.toInt) (-1)
      have hc := int_natCast_two_pow w
      rw [show x.toInt + y.toInt + (-1) * (2 ^ w : Nat) = x.toInt + y.toInt - 2 ^ w by omega] at hs
      rw [← hs]; exact bmod_two_pow_eq hw (by omega) (by omega)
    · simp only [hhi, ↓reduceIte]
      by_cases hlo : x.toInt + y.toInt < -2 ^ (w - 1)
      · simp only [hlo, ↓reduceIte]
        have hs := bmod_add_two_pow (w := w) (x.toInt + y.toInt) 1
        have hc := int_natCast_two_pow w
        rw [show x.toInt + y.toInt + 1 * (2 ^ w : Nat) = x.toInt + y.toInt + 2 ^ w by omega] at hs
        rw [← hs]; exact bmod_two_pow_eq hw (by omega) (by omega)
      · simp only [hlo, ↓reduceIte]; exact bmod_two_pow_eq hw (by omega) (by omega)
  have hbx := bv_msb_iff_toInt_neg hw x
  have hby := bv_msb_iff_toInt_neg hw y
  have hbr := bv_msb_iff_toInt_neg hw (x + y)
  rw [hadd] at hbr
  cases hx' : x.getLsbD (w - 1) <;> cases hy' : y.getLsbD (w - 1) <;>
    cases hr' : (x + y).getLsbD (w - 1) <;>
    simp [hx', hy', hr'] at hbx hby hbr ⊢ <;> omega

theorem bv_ssubOverflow_eq_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.ssubOverflow y =
      ((x.getLsbD (w - 1) ^^ y.getLsbD (w - 1)) &&
       (x.getLsbD (w - 1) ^^ (x - y).getLsbD (w - 1))) := by
  unfold BitVec.ssubOverflow
  have hpow := two_pow_int_eq_two_mul hw
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have hsub : (x - y).toInt =
      if x.toInt - y.toInt ≥ 2 ^ (w - 1) then x.toInt - y.toInt - 2 ^ w
      else if x.toInt - y.toInt < -2 ^ (w - 1) then x.toInt - y.toInt + 2 ^ w
      else x.toInt - y.toInt := by
    rw [BitVec.toInt_sub]
    by_cases hhi : x.toInt - y.toInt ≥ 2 ^ (w - 1)
    · simp only [hhi, ↓reduceIte]
      have hs := bmod_add_two_pow (w := w) (x.toInt - y.toInt) (-1)
      have hc := int_natCast_two_pow w
      rw [show x.toInt - y.toInt + (-1) * (2 ^ w : Nat) = x.toInt - y.toInt - 2 ^ w by omega] at hs
      rw [← hs]; exact bmod_two_pow_eq hw (by omega) (by omega)
    · simp only [hhi, ↓reduceIte]
      by_cases hlo : x.toInt - y.toInt < -2 ^ (w - 1)
      · simp only [hlo, ↓reduceIte]
        have hs := bmod_add_two_pow (w := w) (x.toInt - y.toInt) 1
        have hc := int_natCast_two_pow w
        rw [show x.toInt - y.toInt + 1 * (2 ^ w : Nat) = x.toInt - y.toInt + 2 ^ w by omega] at hs
        rw [← hs]; exact bmod_two_pow_eq hw (by omega) (by omega)
      · simp only [hlo, ↓reduceIte]; exact bmod_two_pow_eq hw (by omega) (by omega)
  have hbx := bv_msb_iff_toInt_neg hw x
  have hby := bv_msb_iff_toInt_neg hw y
  have hbr := bv_msb_iff_toInt_neg hw (x - y)
  rw [hsub] at hbr
  cases hx' : x.getLsbD (w - 1) <;> cases hy' : y.getLsbD (w - 1) <;>
    cases hr' : (x - y).getLsbD (w - 1) <;>
    simp [hx', hy', hr'] at hbx hby hbr ⊢ <;> omega

theorem bv_umulOverflow_eq_hi {w : Nat} (x y : BitVec w) :
    x.umulOverflow y =
      !(BitVec.extractLsb' w w
          (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) == 0#w) := by
  unfold BitVec.umulOverflow
  have hx := x.isLt; have hy := y.isLt
  have hprod : (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y).toNat =
      x.toNat * y.toNat := by
    change (BitVec.setWidth (w + w) x * BitVec.setWidth (w + w) y).toNat = x.toNat * y.toNat
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]
    have hlt : x.toNat * y.toNat < 2 ^ (w + w) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
    exact Nat.mod_eq_of_lt hlt
  have hhi : (BitVec.extractLsb' w w
      (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y)).toNat =
      (x.toNat * y.toNat) / 2 ^ w := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hprod]
    have hdiv : (x.toNat * y.toNat) / 2 ^ w < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← Nat.pow_add]
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
    exact Nat.mod_eq_of_lt hdiv
  by_cases hov : x.toNat * y.toNat ≥ 2 ^ w
  · simp only [hov, decide_true]
    have hne : BitVec.extractLsb' w w
        (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) ≠ 0#w := by
      intro h0
      have h0n := congrArg BitVec.toNat h0
      rw [hhi, BitVec.toNat_zero] at h0n
      have := Nat.div_pos hov (Nat.two_pow_pos w); omega
    simp [beq_eq_false_iff_ne.mpr hne]
  · simp only [hov, decide_false]
    have heq : BitVec.extractLsb' w w
        (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) = 0#w := by
      apply BitVec.eq_of_toNat_eq; rw [hhi, BitVec.toNat_zero]
      exact Nat.div_eq_of_lt (by omega)
    simp [heq]

theorem bv_smulOverflow_eq_hi {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    have hrep : w = 1 * w := (Nat.one_mul w).symm
    x.smulOverflow y =
      !(BitVec.extractLsb' w w
          (BitVec.signExtend (w + w) x * BitVec.signExtend (w + w) y) ==
        hrep ▸ BitVec.replicate w
          (BitVec.extractLsb' (w - 1) 1
            (BitVec.signExtend (w + w) x * BitVec.signExtend (w + w) y))) := by
  intro hrep
  unfold BitVec.smulOverflow
  let p := BitVec.signExtend (w + w) x * BitVec.signExtend (w + w) y
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec n) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  have hp_toInt : p.toInt = x.toInt * y.toInt := by
    have hsx : (BitVec.signExtend (w + w) x).toInt = x.toInt :=
      BitVec.toInt_signExtend_of_le (by omega)
    have hsy : (BitVec.signExtend (w + w) y).toInt = y.toInt :=
      BitVec.toInt_signExtend_of_le (by omega)
    have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
    have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
    have hc1 := int_natCast_two_pow (w - 1)
    have hc2 := int_natCast_two_pow (w + w - 1)
    have hxa : x.toInt.natAbs ≤ 2 ^ (w - 1) := by omega
    have hya : y.toInt.natAbs ≤ 2 ^ (w - 1) := by omega
    have hprod_na : (x.toInt * y.toInt).natAbs ≤ 2 ^ (w - 1) * 2 ^ (w - 1) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hxa hya
    have hpow2 : 2 ^ (w + w - 1) = 2 ^ (w - 1) * 2 ^ w := by
      rw [show w + w - 1 = (w - 1) + w by omega, Nat.pow_add]
    have hpoww := two_pow_eq_mul_two hw
    have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    have hprod_lt : (x.toInt * y.toInt).natAbs < 2 ^ (w + w - 1) := by
      have : 2 ^ (w - 1) * 2 ^ (w - 1) < 2 ^ (w - 1) * 2 ^ w :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      omega
    rw [BitVec.toInt_mul, hsx, hsy]
    exact bmod_two_pow_eq (w := w + w) (by omega) (by omega) (by omega)
  have hlo_eq : BitVec.signExtend (w + w) (BitVec.extractLsb' 0 w p) = p ↔
      BitVec.extractLsb' w w p =
        hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p) := by
    constructor
    · intro hse
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', hcast _ _ hrep _ j, BitVec.getLsbD_replicate,
        BitVec.getLsbD_extractLsb']
      have := congrArg (fun v => v.getLsbD (w + j)) hse
      rw [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last] at this
      simp only [show w + j < w + w by omega, decide_true, Bool.true_and,
        show ¬ (w + j < w) by omega, ↓reduceIte] at this
      rw [BitVec.getLsbD_extractLsb'] at this
      simp only [Nat.zero_add, show w - 1 < w by omega, decide_true, Bool.true_and] at this
      simp only [hj, show j < 1 * w by omega, Nat.mod_one, show (0 : Nat) < 1 by omega,
        decide_true, Bool.true_and, Nat.add_zero]
      exact this.symm
    · intro hhi
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last,
        BitVec.getLsbD_extractLsb']
      by_cases hlt : j < w
      · simp [hj, hlt]
      · have := congrArg (fun v => v.getLsbD (j - w)) hhi
        rw [BitVec.getLsbD_extractLsb', hcast _ _ hrep _ (j - w), BitVec.getLsbD_replicate,
          BitVec.getLsbD_extractLsb'] at this
        simp only [show j - w < w by omega, show j - w < 1 * w by omega, decide_true,
          Bool.true_and, Nat.mod_one, show w + (j - w) = j by omega, Nat.add_zero,
          show (0 : Nat) < 1 by omega] at this
        simp only [hj, hlt, ↓reduceIte, decide_true, Bool.true_and, show w - 1 < w by omega,
          Nat.zero_add]
        exact this.symm
  have hrange : (-(2 ^ (w - 1) : Int) ≤ p.toInt ∧ p.toInt < 2 ^ (w - 1)) ↔
      BitVec.signExtend (w + w) (BitVec.extractLsb' 0 w p) = p := by
    constructor
    · rintro ⟨hlo, hhi⟩
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_extractLsb',
        Nat.shiftRight_zero]
      have hmod : (p.toNat : Int).bmod (2 ^ w) = p.toInt.bmod (2 ^ w) := by
        rw [BitVec.toInt_eq_toNat_cond]
        split
        · rfl
        · have h2 : ((2 ^ (w + w) : Nat) : Int) = (2 ^ w : Int) * ((2 ^ w : Nat) : Int) := by
            rw [Nat.pow_add, Int.natCast_mul, int_natCast_two_pow]
          have hs := bmod_add_two_pow (w := w) (p.toNat : Int) (-(2 ^ w : Int))
          rw [show (p.toNat : Int) + -(2 ^ w : Int) * ((2 ^ w : Nat) : Int) =
              (p.toNat : Int) - ((2 ^ (w + w) : Nat) : Int) by
            rw [h2, Int.neg_mul]; omega] at hs
          exact hs.symm
      rw [hmod]
      exact bmod_two_pow_eq hw hlo hhi
    · intro hse
      rw [← hse, BitVec.toInt_signExtend_of_le (by omega)]
      exact ⟨bv_toInt_ge_neg hw (BitVec.extractLsb' 0 w p),
             bv_toInt_lt_pos hw (BitVec.extractLsb' 0 w p)⟩
  rw [← hp_toInt]
  change (decide (p.toInt ≥ 2 ^ (w - 1)) || decide (p.toInt < -2 ^ (w - 1))) =
    !(BitVec.extractLsb' w w p == hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p))
  by_cases h : BitVec.extractLsb' w w p =
      hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p)
  · have ⟨hlo, hhi⟩ := hrange.mpr (hlo_eq.mpr h)
    rw [beq_iff_eq.mpr h, Bool.not_true]
    simp [show ¬ (p.toInt ≥ 2 ^ (w - 1)) by omega, show ¬ (p.toInt < -2 ^ (w - 1)) by omega]
  · have hnot : ¬ (-(2 ^ (w - 1) : Int) ≤ p.toInt ∧ p.toInt < 2 ^ (w - 1)) :=
      fun hr => h (hlo_eq.mp (hrange.mp hr))
    rw [beq_eq_false_iff_ne.mpr h, Bool.not_false]
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

theorem bv_sdivOverflow_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.sdivOverflow y = (x == BitVec.intMin w && y == BitVec.allOnes w) := by
  unfold BitVec.sdivOverflow
  have hpow := two_pow_eq_mul_two hw
  have hc1 := int_natCast_two_pow (w - 1)
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have him : (BitVec.intMin w).toInt = -(2 ^ (w - 1) : Int) := by
    rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (by omega)]; simp
  have hao : (BitVec.allOnes w).toInt = -1 := by
    rw [BitVec.toInt_allOnes]; simp [hw]
  by_cases hxy : x = BitVec.intMin w ∧ y = BitVec.allOnes w
  · rcases hxy with ⟨rfl, rfl⟩
    have hdiv : (-(2 ^ (w - 1) : Int)) / (-1 : Int) = 2 ^ (w - 1) := by
      rw [Int.ediv_neg, Int.ediv_one, Int.neg_neg]
    rw [him, hao, hdiv]
    simp
  · have hfalse : (x == BitVec.intMin w && y == BitVec.allOnes w) = false := by
      by_cases h1 : x = BitVec.intMin w
      · have h2 : y ≠ BitVec.allOnes w := fun h => hxy ⟨h1, h⟩
        simp [h1, beq_eq_false_iff_ne.mpr h2]
      · simp [beq_eq_false_iff_ne.mpr h1]
    rw [hfalse]
    have hbounds : -(2 ^ (w - 1) : Int) ≤ x.toInt / y.toInt ∧ x.toInt / y.toInt < 2 ^ (w - 1) := by
      by_cases hyz : y.toInt = 0
      · rw [hyz, Int.ediv_zero]; omega
      · by_cases hy1' : y.toInt = 1
        · rw [hy1', Int.ediv_one]; omega
        · by_cases hym1 : y.toInt = -1
          · have hxne : x.toInt ≠ -(2 ^ (w - 1) : Int) := fun heq =>
              hxy ⟨BitVec.eq_of_toInt_eq (by rw [heq, him]),
                   BitVec.eq_of_toInt_eq (by rw [hym1, hao])⟩
            rw [hym1, Int.ediv_neg, Int.ediv_one]; omega
          · have hw2 : 2 ≤ w := by
              by_cases hw1 : w = 1
              · subst hw1; simp at hy0 hy1; omega
              · omega
            have h2w : (2 : Int) ≤ 2 ^ (w - 1) := by
              have : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              exact_mod_cast this
            have hge2 : ∀ (b : Int), 2 ≤ b →
                -(2 ^ (w - 1) : Int) < x.toInt / b ∧ x.toInt / b < 2 ^ (w - 1) := by
              intro b hb
              have hlo : (-(2 ^ (w - 1) : Int) + 1) * b ≤ x.toInt := by
                have hle : 0 ≤ (2 ^ (w - 1) : Int) - 1 := by omega
                have hmul := Int.mul_le_mul_of_nonneg_left hb hle
                have hneg : ((2 ^ (w - 1) : Int) - 1) * b = -((-(2 ^ (w - 1) : Int) + 1) * b) := by
                  rw [← Int.neg_mul]; congr 1; omega
                omega
              have hhi : x.toInt < (2 ^ (w - 1) : Int) * b := by
                have h1 : (2 ^ (w - 1) : Int) * 2 ≤ (2 ^ (w - 1) : Int) * b :=
                  Int.mul_le_mul_of_nonneg_left hb (by omega)
                omega
              have hdlo : -(2 ^ (w - 1) : Int) + 1 ≤ x.toInt / b :=
                (Int.le_ediv_iff_mul_le (by omega)).mpr hlo
              have hdhi : x.toInt / b < 2 ^ (w - 1) :=
                (Int.ediv_lt_iff_lt_mul (by omega)).mpr hhi
              omega
            by_cases hypos : 2 ≤ y.toInt
            · have := hge2 y.toInt hypos; omega
            · have hyneg : 2 ≤ -y.toInt := by omega
              have h := hge2 (-y.toInt) hyneg
              rw [show x.toInt / y.toInt = -(x.toInt / (-y.toInt)) by
                rw [← Int.ediv_neg, Int.neg_neg]]
              omega
    simp [show ¬ (2 ^ (w - 1) ≤ x.toInt / y.toInt) by omega,
          show ¬ (x.toInt / y.toInt < -(2 ^ (w - 1) : Int)) by omega]

theorem bv_rotateLeft_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.rotateLeft (k % w) = x.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_rotateLeft]

theorem bv_rotateRight_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.rotateRight (k % w) = x.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_rotateRight]

theorem bv_ofInt_toInt_eq {w : Nat} (hw : 0 < w) {n : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ n) (hhi : n < 2 ^ (w - 1)) :
    (BitVec.ofInt w n).toInt = n := by
  rw [BitVec.toInt_ofInt]
  exact bmod_two_pow_eq hw hlo hhi

theorem bv_ofInt_ubvToInt {w xw : Nat} (x : BitVec xw) :
    BitVec.ofInt w (x.toNat : Int) = BitVec.zeroExtend w x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact (BitVec.toNat_setWidth (i := w) (x := x)).symm

theorem bv_ofInt_sbvToInt {w xw : Nat} (x : BitVec xw) :
    BitVec.ofInt w x.toInt = BitVec.signExtend w x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend]
  by_cases h : xw ≤ w
  · rw [Nat.min_eq_right h]
    by_cases hxw0 : xw = 0
    · subst hxw0
      have h0 : x.toInt = 0 := by
        rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; simp at this ⊢; omega
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
      have hcw := int_natCast_two_pow w
      rw [h0, Int.bmod_def, Int.bmod_def]
      simp [Int.zero_emod, show (0 : Int) < (2 ^ w + 1) / 2 by omega]
    · have hx0 := bv_toInt_ge_neg (by omega) x; have hx1 := bv_toInt_lt_pos (by omega) x
      have hle : (2 ^ (xw - 1) : Int) ≤ 2 ^ (w - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      rw [bmod_two_pow_eq (by omega) (by omega) (by omega),
          bmod_two_pow_eq (by omega) hx0 hx1]
  · rw [Nat.min_eq_left (by omega)]

/-! ## 5. Multi-Limb `PROB` Literal ↔ `BVP1` `readConstNatAux` Bridge -/

theorem readConstNatAux_cwords_match {cwords : BinTree Nat} {f : Nat → Nat} {base nw : Nat}
    (hc : ∀ j < nw, cwords.get? (base + j) = some (f j)) (h32 : ∀ j < nw, f j < 2 ^ 32) :
    ∃ val : Nat, readConstNatAux cwords base nw 0 = some val ∧
      ∀ b < nw * 32, val.testBit b = (f (b / 32)).testBit (b % 32) := by
  obtain ⟨val, hrc, hbits⟩ := readConstNatAux_of_cwords (cwords := cwords) (f := f) (base := base)
    nw 0 hc
  exact ⟨val, hrc, fun b hb => hbits b hb h32⟩

theorem bitVec_ofNat_eq_of_words {w : Nat} (v1 v2 : Nat)
    (h : ∀ j < (w + 31) / 32,
      (if j + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0 then
        ((v1 / 2 ^ (32 * j)) % 2 ^ 32) % 2 ^ (w % 32) =
        ((v2 / 2 ^ (32 * j)) % 2 ^ 32) % 2 ^ (w % 32)
       else
        (v1 / 2 ^ (32 * j)) % 2 ^ 32 = (v2 / 2 ^ (32 * j)) % 2 ^ 32)) :
    BitVec.ofNat w v1 = BitVec.ofNat w v2 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
  let j := b / 32
  let r := b % 32
  have hj : j < (w + 31) / 32 := by omega
  have htb : ∀ n : Nat, n.testBit b = ((n / 2 ^ (32 * j)) % 2 ^ 32).testBit r := by
    intro n
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : r < 32), Bool.true_and,
      Nat.testBit_div_two_pow]
    congr 1; omega
  rw [htb v1, htb v2]
  have hjh := h j hj
  by_cases htop : j + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0
  · simp only [htop.1, htop.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hjh
    have hrlt : r < w % 32 := by omega
    have hmod : ∀ x : Nat, x.testBit r = (x % 2 ^ (w % 32)).testBit r := fun x => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hrlt, Bool.true_and]
    rw [hmod (v1 / 2 ^ (32 * j) % 2 ^ 32), hmod (v2 / 2 ^ (32 * j) % 2 ^ 32), hjh]
  · simp only [htop, ↓reduceIte] at hjh; rw [hjh]

theorem decodeLimbsNat_word32 {lits : Array UInt64} {a0 a1 j : Nat} :
    (decodeLimbsNat lits a0 a1 / 2 ^ (32 * j)) % 2 ^ 32 =
      if j / 2 < a1 then
        let limb := (lits.getD (a0 + j / 2) 0).toNat
        if j % 2 = 0 then limb % 2 ^ 32 else limb / 2 ^ 32
      else 0 := by
  have hgen : ∀ (k base m : Nat),
      (decodeLimbsNat lits base k / 2 ^ (64 * m)) % 2 ^ 64 =
        if m < k then (lits.getD (base + m) 0).toNat else 0 := by
    intro k
    induction k with
    | zero => intro base m; simp [decodeLimbsNat]
    | succ k ih =>
      intro base m
      unfold decodeLimbsNat
      cases m with
      | zero =>
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte,
          Nat.add_zero]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lits.getD base 0).toNat_lt]
      | succ m' =>
        have hpow : 2 ^ (64 * (m' + 1)) = 2 ^ 64 * 2 ^ (64 * m') := by
          rw [show 64 * (m' + 1) = 64 + 64 * m' by omega, Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64),
          Nat.div_eq_of_lt (lits.getD base 0).toNat_lt, Nat.zero_add]
        have := ih (base + 1) m'
        rw [show base + 1 + m' = base + (m' + 1) by omega] at this
        simpa [Nat.succ_lt_succ_iff] using this
  have hlimb := hgen a1 a0 (j / 2)
  by_cases hpar : j % 2 = 0
  · have h32 : 32 * j = 64 * (j / 2) := by omega
    rw [h32, hpar]; simp only [↓reduceIte]
    have hdvd : (decodeLimbsNat lits a0 a1 / 2 ^ (64 * (j / 2))) % 2 ^ 32 =
        ((decodeLimbsNat lits a0 a1 / 2 ^ (64 * (j / 2))) % 2 ^ 64) % 2 ^ 32 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    rw [hdvd, hlimb]
    split <;> simp
  · have h32 : 32 * j = 64 * (j / 2) + 32 := by omega
    rw [h32, Nat.pow_add, ← Nat.div_div_eq_div_mul]; simp only [hpar, ↓reduceIte]
    have hhi : ∀ n : Nat, (n / 2 ^ 32) % 2 ^ 32 = (n % 2 ^ 64) / 2 ^ 32 := fun n => by
      have : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      rw [this, Nat.mod_mul_right_div_self]
    rw [hhi, hlimb]
    split <;> simp

/-! ## 6. Top-Level `BvArtBridge` + `StepSound.subArt_sound` -> `StepConclSound` -/

/-- **Main Semantic Bridge (`<= std3`):**
Given `ParsedBVP1 progBytes vars cwords nodes bvExpr`, `bvExpr.Unsat`, and the verified
implication that every model `M₀` of `prob` (satisfying live premises and falsifying `concl`)
satisfies `bvExpr` under `mkArtAssign`, establishes `StepConclSound` by invoking
`StepSound.subArt_sound` and `stepConclSound_of_probDag`. -/
theorem subArt_stepConclSound {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    {args : SubArtArgs} {bvExpr : BVLogicalExpr} {vmapBytes : List UInt8} {nVars : Nat}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hparse : BVProg.parse (sliceBytes cert.aux args.progOff args.progLen) = some bvExpr)
    (hunsat : bvExpr.Unsat)
    (hroot : ∀ (M₀ : Model (probToSig prob)), evalProb prob M₀ →
      (∀ k < stepIdx,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M₀ (defaultVarEnv M₀) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M₀ (defaultVarEnv M₀) step.hdr.concl →
      bvExpr.eval (mkArtAssign prob M₀ (defaultVarEnv M₀) vmapBytes nVars) = true) :
    StepConclSound prob cert factTerms stepIdx := by
  refine stepConclSound_of_probDag hwf htyp hstep hconclLt fun M₀ hprob hlive => ?_
  have hbridge : BvArtBridge (probToDag prob) M₀ (defaultVarEnv M₀) bvExpr step.hdr.concl :=
    fun hnc => ⟨mkArtAssign prob M₀ (defaultVarEnv M₀) vmapBytes nVars, hroot M₀ hprob hlive hnc⟩
  exact subArt_sound (probToDag prob) M₀ (defaultVarEnv M₀)
    (sliceBytes cert.aux args.progOff args.progLen) bvExpr step.hdr.concl
    rfl hparse hunsat hbridge

/-! ## 7. Zero-Re-Proof `bbCoreModule_ok` Lifter (`63` Verified `Bitblast` Fns) -/

private theorem list_split_mem {α : Type _} :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∃ pre post, xs = pre ++ x :: post
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | htail
    · exact ⟨[], ys, rfl⟩
    · rcases list_split_mem htail with ⟨pre, post, hsplit⟩
      exact ⟨y :: pre, post, by simp [hsplit]⟩

/-- Closed `ModuleOk` for `bbCoreModule` (`63` fns, `externs = []`) derived directly from
`bitblast_moduleOk` with ZERO re-proofs! -/
theorem bbCoreModule_ok : ModuleOk bitblastEnv bbCoreModule := by
  refine Module.moduleOk_of_checkAcyclic bbCoreModule_checkAcyclic bbCoreModule_wf ?_
  intro fn hfn xs m Q X hspec
  rcases list_split_mem hfn with ⟨pre, post, hsplit⟩
  have hbig : Bitblast.Src.Full.bitblastModule.fns =
      pre ++ fn :: (post ++ [Split.bvSolveBytesFn]) := by
    rw [Bitblast.Src.Full.bitblastModule_fns, bitblastFns_split]
    change bbCoreModule.fns ++ [Split.bvSolveBytesFn] = _
    rw [hsplit]
    simp [List.append_assoc]
  exact (bitblast_moduleOk.fnsOk pre fn (post ++ [Split.bvSolveBytesFn]) hbig).2.2 xs m Q X hspec

/-! ## 8. Helper `Spec` Contracts for `Check/SubArt.lean` (`XFree`, `noExit = true`) -/

@[expose] public section

/-- `sc_bvp_node_off(prog_ptr, nid)`: byte offset of `BVP1` node `nid`. -/
def scBvpNodeOffSpec : Spec [i64, i64] [i64] :=
  fun ⟨progPtr, nid, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧ progBytes.length < 2 ^ 60 ∧
      nid.toNat < u32At progBytes 3 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ r : BitVec 64,
        r.toNat = bvpNodeByteOff progBytes nid.toNat →
        Q (r, ()) m

/-- `sc_bvp_get_arg(prog_ptr, nid, op, w, field)`: checked field lookup (`a/b/c`) on `BVP1` node. -/
def scBvpGetArgSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, op, w, field, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧ progBytes.length < 2 ^ 60 ∧ field.toNat < 3 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ r : BitVec 64,
        ((r = 0xFFFFFFFF#64 ∧
          ¬ (nid.toNat < u32At progBytes 3 ∧
             bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
             bvpNodeField progBytes nid.toNat 1 = w.toNat)) ∨
          (nid.toNat < u32At progBytes 3 ∧
           bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
           bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
           r.toNat = bvpNodeField progBytes nid.toNat (2 + field.toNat))) →
        Q (r, ()) m

/-- `sc_bvp_match_l(prog_ptr, nid, op, w, want_a)`: matches `(op, w, want_a, ?b)` returning `?b`. -/
def scBvpMatchLSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, op, w, wantA, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0xFFFFFFFF#64 ∨
          (nid.toNat < u32At progBytes 3 ∧
           bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
           bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
           bvpNodeField progBytes nid.toNat 2 = wantA.toNat ∧
           r.toNat = bvpNodeField progBytes nid.toNat 3)) →
        Q (r, ()) m

/-- `sc_bvp_match_r(prog_ptr, nid, op, w, want_b)`: matches `(op, w, ?a, want_b)` returning `?a`. -/
def scBvpMatchRSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, op, w, wantB, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0xFFFFFFFF#64 ∨
          (nid.toNat < u32At progBytes 3 ∧
           bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
           bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
           bvpNodeField progBytes nid.toNat 3 = wantB.toNat ∧
           r.toNat = bvpNodeField progBytes nid.toNat 2)) →
        Q (r, ()) m

/-- `sc_bvp_match_un(prog_ptr, nid, op, w, a)`: matches `(op, w, a)`. -/
def scBvpMatchUnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, op, w, a, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          nid.toNat < u32At progBytes 3 ∧
          bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
          bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
          bvpNodeField progBytes nid.toNat 2 = a.toNat) →
        Q (rc, ()) m

/-- `sc_bvp_match_bin(prog_ptr, nid, op, w, a, b)`: matches `(op, w, a, b)`. -/
def scBvpMatchBinSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, op, w, a, b, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          nid.toNat < u32At progBytes 3 ∧
          bvpNodeField progBytes nid.toNat 0 = op.toNat ∧
          bvpNodeField progBytes nid.toNat 1 = w.toNat ∧
          bvpNodeField progBytes nid.toNat 2 = a.toNat ∧
          bvpNodeField progBytes nid.toNat 3 = b.toNat) →
        Q (rc, ()) m

/-- `sc_bvp_check_const01(prog_ptr, nid, w, is_one)`: verifies `nid` evaluates to `0#w` or `1#w`. -/
def scBvpCheckConst01Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, w, isOne, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      (isOne = 0#64 ∨ isOne = 1#64) ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          nid.toNat < u32At progBytes 3 ∧ 0 < w.toNat ∧
          ∀ assign : BVExpr.Assignment,
            BvpEvalBv nodes assign nid.toNat w.toNat
              (if isOne = 1#64 then 1#w.toNat else 0#w.toNat)) →
        Q (rc, ()) m

/-- `sc_bvp_check_const_special(prog_ptr, nid, w, is_intmin)`: `allOnes w` or `intMin w`. -/
def scBvpCheckConstSpecialSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, w, isIntMin, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      (isIntMin = 0#64 ∨ isIntMin = 1#64) ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          nid.toNat < u32At progBytes 3 ∧ 0 < w.toNat ∧
          ∀ assign : BVExpr.Assignment,
            BvpEvalBv nodes assign nid.toNat w.toNat
              (if isIntMin = 1#64 then BitVec.intMin w.toNat else BitVec.allOnes w.toNat)) →
        Q (rc, ()) m

/-- `sc_bvp_check_limbs_const(prob_ptr, lit_a0, lit_a1, prog_ptr, nid, w)`:
verifies `BVP1` `BV_OP_CONST` matches `BitVec.ofNat w (decodeLimbsNat prob.lits a0 a1)`. -/
def scBvpCheckLimbsConstSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, litA0, litA1, progPtr, nid, w, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes progBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
      litA0.toNat + litA1.toNat ≤ prob.lits.size ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          nid.toNat < u32At progBytes 3 ∧ 0 < w.toNat ∧
          ∀ assign : BVExpr.Assignment,
            BvpEvalBv nodes assign nid.toNat w.toNat
              (BitVec.ofNat w.toNat (decodeLimbsNat prob.lits litA0.toNat litA1.toNat))) →
        Q (rc, ()) m

/-- `sc_bvp_check_neg(prog_ptr, nid, w, x)`: verifies `nid` evaluates to `-eval(x)`. -/
def scBvpCheckNegSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, w, x, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          nid.toNat < u32At progBytes 3 ∧
          ∀ (assign : BVExpr.Assignment) (vx : BitVec w.toNat),
            BvpEvalBv nodes assign x.toNat w.toNat vx →
            BvpEvalBv nodes assign nid.toNat w.toNat (-vx)) →
        Q (rc, ()) m

/-- `sc_bvp_check_ext(prog_ptr, nid, xw, x, k_and_sgn)`: verifies `zeroExtend` or `signExtend`. -/
def scBvpCheckExtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, xw, x, kAndSgn, ⟨⟩⟩ m Q _ =>
    let k := kAndSgn.toNat / 2
    let sgn := kAndSgn.toNat % 2
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      xw.toNat + k < 2 ^ 32 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (assign : BVExpr.Assignment) (vx : BitVec xw.toNat),
            BvpEvalBv nodes assign x.toNat xw.toNat vx →
            BvpEvalBv nodes assign nid.toNat (xw.toNat + k)
              (if sgn = 1 then BitVec.signExtend (xw.toNat + k) vx
               else BitVec.zeroExtend (xw.toNat + k) vx)) →
        Q (rc, ()) m

/-- `sc_bvp_check_is_zero(prog_ptr, nid, w, x)`: verifies `BitVec.ofBool (vx == 0#w)`. -/
def scBvpCheckIsZeroSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, nid, w, x, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          nid.toNat < u32At progBytes 3 ∧ 0 < w.toNat ∧
          ∀ (assign : BVExpr.Assignment) (vx : BitVec w.toNat),
            BvpEvalBv nodes assign x.toNat w.toNat vx →
            BvpEvalBv nodes assign nid.toNat 1 (BitVec.ofBool (vx == 0#w.toNat))) →
        Q (rc, ()) m

/-- `sc_bvp_check_fold(prob_ptr, prog_ptr, tmap_ptr, tid, bvp_nid, want_op)`:
verifies pooled variadic Bool/BV left-fold (`and`, `or`, `xor`, `bvand`, `bvor`, `bvxor`,
`bvadd`, `bvmul`, `bvconcat`). -/
def scBvpCheckFoldSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, progPtr, tmapPtr, tid, bvpNid, wantOp, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes progBytes tmapBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (n : NodeRec) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      tid.toNat < prob.nodes.size ∧ prob.nodes[tid.toNat]? = some n ∧ n.ar = .pooled ∧
      4 * tid.toNat ≤ tmapBytes.length ∧ tmapBytes.length < 2 ^ 60 ∧
      ((wantOp.toNat = opGateAnd ∧ n.op = NodeOp.and.toUInt16) ∨
       (wantOp.toNat = opGateOr  ∧ n.op = NodeOp.or.toUInt16) ∨
       (wantOp.toNat = opGateXor ∧ n.op = NodeOp.xor.toUInt16) ∨
       (wantOp.toNat = opAnd     ∧ n.op = NodeOp.bvand.toUInt16) ∨
       (wantOp.toNat = opOr      ∧ n.op = NodeOp.bvor.toUInt16) ∨
       (wantOp.toNat = opXor     ∧ n.op = NodeOp.bvxor.toUInt16) ∨
       (wantOp.toNat = opAdd     ∧ n.op = NodeOp.bvadd.toUInt16) ∨
       (wantOp.toNat = opMul     ∧ n.op = NodeOp.bvmul.toUInt16) ∨
       (wantOp.toNat = opAppend  ∧ n.op = NodeOp.bvconcat.toUInt16)) ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
            ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
            BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
        Q (rc, ()) m

/-- `sc_bvp_check_int_proj(prob_ptr, prog_ptr, tmap_ptr, int_tid, bvp_nid, w_and_safe)`:
verifies `BVP1` node `bvp_nid` equals `BitVec.ofInt w (evalIntNodeArt int_tid)` and (when
`need_safe = 1`) satisfies `-2^(w-1) ≤ evalInt < 2^(w-1)`. -/
def scBvpCheckIntProjSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, progPtr, tmapPtr, intTid, bvpNid, wAndSafe, ⟨⟩⟩ m Q _ =>
    let w := wAndSafe.toNat / 2
    let needSafe := wAndSafe.toNat % 2
    ∃ (prob : SundanceProb) (probBytes progBytes tmapBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (upto : Nat) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      w < 2 ^ 32 ∧ intTid.toNat < upto ∧ upto ≤ prob.nodes.size ∧
      4 * upto ≤ tmapBytes.length ∧ tmapBytes.length < 2 ^ 60 ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          0 < w ∧
          (∃ ni : NodeRec, prob.nodes[intTid.toNat]? = some ni ∧
           ∃ sri : SortRec, prob.sorts[ni.sortId.toNat]? = some sri ∧ sri.kind = .int) ∧
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
            ArtTmapValid prob M ρ assign nodes tmapBytes upto →
            let v := evalIntNodeArt prob M ρ intTid.toNat
            BvpEvalBv nodes assign bvpNid.toNat w (BitVec.ofInt w v) ∧
            (needSafe = 1 → -(2 ^ (w - 1) : Int) ≤ v ∧ v < 2 ^ (w - 1))) →
        Q (rc, ()) m

/-- `sc_bvp_check_bv_simple(prob_ptr, prog_ptr, tmap_ptr, vmap_ptr, tid, bvp_nid)`. -/
def scBvpCheckBvSimpleSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes progBytes tmapBytes vmapBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (nVars : Nat)
      (n : NodeRec) (sr : SortRec) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      ArtVmapValid prob progBytes vmapBytes nVars ∧
      tid.toNat < prob.nodes.size ∧ prob.nodes[tid.toNat]? = some n ∧
      prob.sorts[n.sortId.toNat]? = some sr ∧ sr.kind = .bv ∧
      4 * tid.toNat ≤ tmapBytes.length ∧ tmapBytes.length < 2 ^ 60 ∧ vmapBytes.length < 2 ^ 60 ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
        bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let assign := mkArtAssign prob M ρ vmapBytes nVars
            ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
            BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
        Q (rc, ()) m

/-- `sc_bvp_check_bv_ext(prob_ptr, prog_ptr, tmap_ptr, tid, bvp_nid)`. -/
def scBvpCheckBvExtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes progBytes tmapBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (n : NodeRec) (sr : SortRec) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      tid.toNat < prob.nodes.size ∧ prob.nodes[tid.toNat]? = some n ∧
      prob.sorts[n.sortId.toNat]? = some sr ∧ sr.kind = .bv ∧
      4 * tid.toNat ≤ tmapBytes.length ∧ tmapBytes.length < 2 ^ 60 ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
            ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
            BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
        Q (rc, ()) m

/-- `sc_bvp_check_int_cmp(prob_ptr, prog_ptr, tmap_ptr, tid, bvp_nid)`. -/
def scBvpCheckIntCmpSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes progBytes tmapBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (n : NodeRec) (sr : SortRec) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      tid.toNat < prob.nodes.size ∧ prob.nodes[tid.toNat]? = some n ∧
      prob.sorts[n.sortId.toNat]? = some sr ∧ sr.kind = .bool ∧
      4 * tid.toNat ≤ tmapBytes.length ∧ tmapBytes.length < 2 ^ 60 ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
            ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
            BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
        Q (rc, ()) m

/-- `sc_bvp_check_bool_core(prob_ptr, prog_ptr, tmap_ptr, vmap_ptr, tid, bvp_nid)`. -/
def scBvpCheckBoolCoreSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, progPtr, tmapPtr, vmapPtr, tid, bvpNid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes progBytes tmapBytes vmapBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (nVars : Nat)
      (n : NodeRec) (sr : SortRec) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      ArtVmapValid prob progBytes vmapBytes nVars ∧
      tid.toNat < prob.nodes.size ∧ prob.nodes[tid.toNat]? = some n ∧
      prob.sorts[n.sortId.toNat]? = some sr ∧ sr.kind = .bool ∧
      4 * tid.toNat ≤ tmapBytes.length ∧ tmapBytes.length < 2 ^ 60 ∧ vmapBytes.length < 2 ^ 60 ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
        bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let assign := mkArtAssign prob M ρ vmapBytes nVars
            ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
            BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
        Q (rc, ()) m

/-- `sc_bvp_check_bv_pred(prob_ptr, prog_ptr, tmap_ptr, tid, bvp_nid)`. -/
def scBvpCheckBvPredSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, progPtr, tmapPtr, tid, bvpNid, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes progBytes tmapBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (n : NodeRec) (sr : SortRec) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      tid.toNat < prob.nodes.size ∧ prob.nodes[tid.toNat]? = some n ∧
      prob.sorts[n.sortId.toNat]? = some sr ∧ sr.kind = .bool ∧
      4 * tid.toNat ≤ tmapBytes.length ∧ tmapBytes.length < 2 ^ 60 ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆ bytes tmapPtr tmapBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M) (assign : BVExpr.Assignment),
            ArtTmapValid prob M ρ assign nodes tmapBytes tid.toNat →
            BvpNodeMatches prob M ρ assign nodes tid.toNat bvpNid.toNat) →
        Q (rc, ()) m

/-- `sc_bvp_check_sdiv_branch(prog_ptr, br, a, b, z, w_and_neg)`. -/
def scBvpCheckSdivBranchSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, br, a, b, z, wAndNeg, ⟨⟩⟩ m Q _ =>
    let w := wAndNeg.toNat / 2
    let neg := wAndNeg.toNat % 2
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (assign : BVExpr.Assignment) (va vb vz : BitVec w),
            BvpEvalBv nodes assign a.toNat w va →
            BvpEvalBv nodes assign b.toNat w vb →
            BvpEvalBv nodes assign z.toNat w vz →
            BvpEvalBool nodes assign br.toNat
              (vz = if neg = 1 then -(BitVec.smtUDiv va vb) else BitVec.smtUDiv va vb)) →
        Q (rc, ()) m

/-- `sc_bvp_check_smod_branch(prog_ptr, br, u, y, z, w_and_sub)`. -/
def scBvpCheckSmodBranchSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, br, u, y, z, wAndSub, ⟨⟩⟩ m Q _ =>
    let w := wAndSub.toNat / 2
    let isSub := wAndSub.toNat % 2
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (assign : BVExpr.Assignment) (vu vy vz : BitVec w),
            BvpEvalBv nodes assign u.toNat w vu →
            BvpEvalBv nodes assign y.toNat w vy →
            BvpEvalBv nodes assign z.toNat w vz →
            BvpEvalBool nodes assign br.toNat
              (vz = if vu = 0#w then vu else if isSub = 1 then vy - vu else vu + vy)) →
        Q (rc, ()) m

/-- `sc_bvp_check_signed_div_conj(prog_ptr, cj, x, y, z, w_and_kind)`. -/
def scBvpCheckSignedDivConjSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, cj, x, y, z, wAndKind, ⟨⟩⟩ m Q _ =>
    let w := wAndKind.toNat / 4
    let kind := wAndKind.toNat % 4
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          0 < w ∧
          ∀ (assign : BVExpr.Assignment) (vx vy vz : BitVec w),
            BvpEvalBv nodes assign x.toNat w vx →
            BvpEvalBv nodes assign y.toNat w vy →
            BvpEvalBv nodes assign z.toNat w vz →
            BvpEvalBool nodes assign cj.toNat
              (vz = if kind = 0 then BitVec.smtSDiv vx vy
                    else if kind = 1 then BitVec.srem vx vy
                    else BitVec.smod vx vy)) →
        Q (rc, ()) m

/-- `sc_bvp_extract_def_z(prog_ptr, cj)`: O(1) extractor of candidate witness `BVP1` node `z`. -/
def scBvpExtractDefZSpec : Spec [i64, i64] [i64] :=
  fun ⟨progPtr, _cj, ⟨⟩⟩ m Q _ =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧ progBytes.length < 2 ^ 60 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

/-- `sc_bvp_check_def_conj(prob_ptr, prog_ptr, tmap_ptr, vmap_ptr, cj, n_tmap)`. -/
def scBvpCheckDefConjSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨probPtr, progPtr, tmapPtr, vmapPtr, cj, nTmap, ⟨⟩⟩ m Q _ =>
    ∃ (prob : SundanceProb) (probBytes progBytes tmapBytes vmapBytes : List UInt8)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (nVars : Nat) (R : Mem 64 → Prop),
      decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧ ProbTyped prob ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      ArtVmapValid prob progBytes vmapBytes nVars ∧
      nTmap.toNat ≤ prob.nodes.size ∧ 4 * nTmap.toNat ≤ tmapBytes.length ∧
      tmapBytes.length < 2 ^ 60 ∧ vmapBytes.length < 2 ^ 60 ∧
      (bytes probPtr probBytes ⋆ bytes progPtr progBytes ⋆
        bytes tmapPtr tmapBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let assign := mkArtAssign prob M ρ vmapBytes nVars
            ArtTmapValid prob M ρ assign nodes tmapBytes nTmap.toNat →
            BvpEvalBool nodes assign cj.toNat True) →
        Q (rc, ()) m

/-- `sc_bvp_justify_conj(state_ptr, soff, prog_ptr, tail_ptr, cj)`. -/
def scBvpJustifyConjSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, progPtr, tailPtr, cj, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes progBytes tailBytes : List UInt8)
      (factTerms : List (BitVec 32)) (stepIdx : Nat) (step : DecodedStep)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (nVars nTmap : Nat) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ decodeCertBytes? certBytes = some cert ∧
      ProbDagWf prob ∧ ProbTyped prob ∧ CertDagWf prob cert ∧
      stepIdx < cert.steps.size ∧ cert.steps[stepIdx]? = some step ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      factTerms.length = cert.steps.size ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      tailBytes.length = 16 + 4 * nVars + 4 * nTmap ∧ tailBytes.length < 2 ^ 60 ∧
      (rd32Bs tailBytes 0).toNat = nVars ∧ (rd32Bs tailBytes 4).toNat = nTmap ∧
      ArtVmapValid prob progBytes (sliceBytes tailBytes 16 (4 * nVars)) nVars ∧
      nTmap ≤ prob.nodes.size ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          let vmapBs := sliceBytes tailBytes 16 (4 * nVars)
          let tmapBs := sliceBytes tailBytes (16 + 4 * nVars) (4 * nTmap)
          ∀ (M : Model (probToSig prob)),
            evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            let assign := mkArtAssign prob M (defaultVarEnv M) vmapBs nVars
            ArtTmapValid prob M (defaultVarEnv M) assign nodes tmapBs nTmap →
            BvpEvalBool nodes assign cj.toNat True) →
        Q (rc, ()) m

/-- `sc_bv_lower_verify(state_ptr, soff, prog_ptr, tail_ptr)`. -/
def scBvLowerVerifySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨statePtr, soff, progPtr, tailPtr, ⟨⟩⟩ m Q _ =>
    ∃ (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
      (probBytes certBytes progBytes tailBytes : List UInt8)
      (factTerms : List (BitVec 32)) (stepIdx : Nat) (step : DecodedStep)
      (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
      (nVmap nTmap : Nat) (R : Mem 64 → Prop),
      statePtr = st.workPtr ∧
      decodeProbBytes? probBytes = some prob ∧ decodeCertBytes? certBytes = some cert ∧
      ProbDagWf prob ∧ ProbTyped prob ∧ CertDagWf prob cert ∧
      st.nProbNodes.toNat = prob.nodes.size ∧
      stepIdx < cert.steps.size ∧ cert.steps[stepIdx]? = some step ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx ∧
      factTerms.length = cert.steps.size ∧
      ParsedBVP1 progBytes vars cwords nodes prog ∧ progBytes.length < 2 ^ 60 ∧
      tailBytes.length = 16 + 4 * nVmap + 4 * nTmap ∧ tailBytes.length < 2 ^ 60 ∧
      (rd32Bs tailBytes 0).toNat = nVmap ∧ (rd32Bs tailBytes 4).toNat = nTmap ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        bytes progPtr progBytes ⋆ bytes tailPtr tailBytes ⋆ R) m ∧
      ∀ rc : BitVec 64,
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          let vmapBs := sliceBytes tailBytes 16 (4 * nVmap)
          ∀ (M : Model (probToSig prob)),
            evalProb prob M →
            (∀ k < stepIdx,
              let raw := factTerms.getD k 0xFFFFFFFF#32
              raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
              evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
            ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
            prog.eval (mkArtAssign prob M (defaultVarEnv M) vmapBs nVmap) = true) →
        Q (rc, ()) m

/-- Canonical `27`-row `SpecEntry` table matching `Check.SubArt.sub_art_fns` 1-to-1. -/
def subArtSpecs : List SpecEntry :=
  [ ⟨"sc_bvp_node_off", [i64, i64], [i64], scBvpNodeOffSpec, true⟩
  , ⟨"sc_bvp_get_arg", [i64, i64, i64, i64, i64], [i64], scBvpGetArgSpec, true⟩
  , ⟨"sc_bvp_match_l", [i64, i64, i64, i64, i64], [i64], scBvpMatchLSpec, true⟩
  , ⟨"sc_bvp_match_r", [i64, i64, i64, i64, i64], [i64], scBvpMatchRSpec, true⟩
  , ⟨"sc_bvp_match_un", [i64, i64, i64, i64, i64], [i64], scBvpMatchUnSpec, true⟩
  , ⟨"sc_bvp_match_bin", [i64, i64, i64, i64, i64, i64], [i64], scBvpMatchBinSpec, true⟩
  , ⟨"sc_bvp_check_const01", [i64, i64, i64, i64], [i64], scBvpCheckConst01Spec, true⟩
  , ⟨"sc_bvp_check_const_special", [i64, i64, i64, i64], [i64], scBvpCheckConstSpecialSpec, true⟩
  , ⟨"sc_bvp_check_limbs_const", [i64, i64, i64, i64, i64, i64], [i64],
      scBvpCheckLimbsConstSpec, true⟩
  , ⟨"sc_bvp_check_neg", [i64, i64, i64, i64], [i64], scBvpCheckNegSpec, true⟩
  , ⟨"sc_bvp_check_ext", [i64, i64, i64, i64, i64], [i64], scBvpCheckExtSpec, true⟩
  , ⟨"sc_bvp_check_is_zero", [i64, i64, i64, i64], [i64], scBvpCheckIsZeroSpec, true⟩
  , ⟨"sc_bvp_check_fold", [i64, i64, i64, i64, i64, i64], [i64], scBvpCheckFoldSpec, true⟩
  , ⟨"sc_bvp_check_int_proj", [i64, i64, i64, i64, i64, i64], [i64], scBvpCheckIntProjSpec, true⟩
  , ⟨"sc_bvp_check_bv_simple", [i64, i64, i64, i64, i64, i64], [i64], scBvpCheckBvSimpleSpec, true⟩
  , ⟨"sc_bvp_check_bv_ext", [i64, i64, i64, i64, i64], [i64], scBvpCheckBvExtSpec, true⟩
  , ⟨"sc_bvp_check_int_cmp", [i64, i64, i64, i64, i64], [i64], scBvpCheckIntCmpSpec, true⟩
  , ⟨"sc_bvp_check_bool_core", [i64, i64, i64, i64, i64, i64], [i64], scBvpCheckBoolCoreSpec, true⟩
  , ⟨"sc_bvp_check_bv_pred", [i64, i64, i64, i64, i64], [i64], scBvpCheckBvPredSpec, true⟩
  , ⟨"sc_bvp_check_sdiv_branch", [i64, i64, i64, i64, i64, i64], [i64],
      scBvpCheckSdivBranchSpec, true⟩
  , ⟨"sc_bvp_check_smod_branch", [i64, i64, i64, i64, i64, i64], [i64],
      scBvpCheckSmodBranchSpec, true⟩
  , ⟨"sc_bvp_check_signed_div_conj", [i64, i64, i64, i64, i64, i64], [i64],
      scBvpCheckSignedDivConjSpec, true⟩
  , ⟨"sc_bvp_extract_def_z", [i64, i64], [i64], scBvpExtractDefZSpec, true⟩
  , ⟨"sc_bvp_check_def_conj", [i64, i64, i64, i64, i64, i64], [i64], scBvpCheckDefConjSpec, true⟩
  , ⟨"sc_bvp_justify_conj", [i64, i64, i64, i64, i64], [i64], scBvpJustifyConjSpec, true⟩
  , ⟨"sc_bv_lower_verify", [i64, i64, i64, i64], [i64], scBvLowerVerifySpec, true⟩
  , ⟨"sc_check_sub_art", [i64, i64], [i64], scCheckSubArtSpec, true⟩ ]

end -- @[expose] public section

theorem subArtSpecs_sigs :
    subArtSpecs.map SpecEntry.sig = sub_art_fns.map Fn.sig := by
  decide

theorem subArtSpecs_nodup : (subArtSpecs.map SpecEntry.name).Nodup := by
  decide

theorem subArtSpecs_xfree : ∀ e ∈ subArtSpecs, Spec.XFree e.spec := by
  intro e he
  simp only [subArtSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
