/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.Flatten
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec

/-!
# Sequential Silicon Bridge Kit (`LeanQbe.T.Examples.Cec.Netlist.SeqBridge`)

Pure `<= std3` sequential verification bridge and linear-time binary wire encoders connecting
readable `Quartz` `QSeqModule` specifications (`flattenQSeq m`) and sibling structural gate-level
`ElabNetlist`s under:
1. **Multi-Domain Ticks-as-Enables (`ticksToEnables`):** rewrites per-domain clock ticks into
   explicit primary-input flop enables so `evalNetlistNextDomains nl domains clkTicks inp st`
   equals single-clock `evalNetlistNext true (ticksToEnables nl domains) ...`.
2. **MSB↔LSB I/O Alignment (`revBits`, `revElabIo`):** bridges standard `[msb:lsb]`
   header-ordered Verilog ports (`collectModulePorts`) to LSB-first `qtypeToBits` (`QType.pack`)
   with zero manual bit shuffling.
3. **General `RMap` & Per-Instance `poMask` `TraceEquiv` Assembly (`<= std3`):** assembles upstream
   `compileWordToAigSeq_sound`, `lowerElabToAig_sound`, `fastBuildStepMiterProb`,
   `verifyCecFraig_sound`, and `aigPair_stepMiter_implies_traceEquiv` into closed `TraceEquiv`
   theorems (both Quartz-vs-Netlist and Sibling Netlist-vs-Netlist), plus compare-point sharding
   and concrete `¬ StepMiterHolds` negative-control refutation combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist.SeqBridge

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (u32Bound)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend

@[expose] public section

/-! ## 1. Bit-Vector Marshaling (`joinTicksIn`, `revBits`, `qtypeToBitsMsb`) -/

/-- Concatenate `k` clock-domain tick bits `clkTicks` in front of `n` primary-input bits `inp`. -/
def joinTicksIn {k n : Nat} (clkTicks : Bits k) (inp : Bits n) : Bits (k + n) :=
  fun i =>
    if h : i.val < k then clkTicks ⟨i.val, h⟩
    else inp ⟨i.val - k, by omega⟩

/-- Split `Bits (k + n)` into `(clkTicks : Bits k, inp : Bits n)`. -/
def splitTicksBits {k n : Nat} (v : Bits (k + n)) : Bits k × Bits n :=
  (fun d => v ⟨d.val, by omega⟩, fun i => v ⟨k + i.val, by omega⟩)

/-- Reverse bit indexing (`0 ↔ n - 1`), bridging MSB-first Verilog port order to LSB-first
`qtypeToBits`. -/
def revBits {n : Nat} (bs : Bits n) : Bits n :=
  fun i => bs ⟨n - 1 - i.val, by omega⟩

/-- MSB-first bit packing of a typed Quartz value `v : t.interp`, matching `collectModulePorts`
on a structural Verilog module whose header ports match `t`'s field order. -/
def qtypeToBitsMsb (t : QType) (v : t.interp) : Bits t.size :=
  revBits (qtypeToBits t v)

/-- Unpack MSB-first `Bits t.size` back into `t.interp`. -/
def qtypeOfBitsMsb (t : QType) (bs : Bits t.size) : t.interp :=
  qtypeOfBits t (revBits bs)

/-! ## 2. Direct `ElabNetlist` `SeqCircuit`, PO Masking, `ticksToEnables` & `revElabIo` -/

/-- Mask primary outputs of a `SeqCircuit` according to `poMask` (`poMask[j] = false` masks output
bit `j` to `false`; `nextState` and register state traces `stateAt` remain 100% unmasked). -/
def maskSeqCircuit (poMask : Array Bool) (c : SeqCircuit) : SeqCircuit :=
  { c with outFn := fun inp st j => if poMask.getD j.val true then c.outFn inp st j else false }

/-- Direct gate-level `SeqCircuit` semantics of an `ElabNetlist` (defined directly in terms of
`evalNetlistNext true nl` and `evalNetlistOut nl`, with zero intermediate AIG in its statement). -/
def elabToSeqCircuit (nl : ElabNetlist) (piConsts : List (Nat × Bool) := []) : SeqCircuit where
  nIn := nl.piIds.size
  nOut := nl.poSigs.size
  nReg := nl.flops.size
  initOk := fun _ => True
  assume := fun inp _ => ∀ c ∈ piConsts, (h : c.1 < nl.piIds.size) → inp ⟨c.1, h⟩ = c.2
  nextState := evalNetlistNext true nl
  outFn := evalNetlistOut nl
  blackboxes := []

/-- Direct multi-clock-domain `SeqCircuit` semantics of an `ElabNetlist` parameterized by
`domains : Array ClockDomain` (defined directly via `evalNetlistNextDomains` and `evalNetlistOut`).
-/
def elabToDomainSeqCircuit (nl : ElabNetlist) (domains : Array ClockDomain)
    (piConsts : List (Nat × Bool) := []) : SeqCircuit where
  nIn := domains.size + nl.piIds.size
  nOut := nl.poSigs.size
  nReg := nl.flops.size
  initOk := fun _ => True
  assume := fun inp _ =>
    ∀ c ∈ piConsts, (h : c.1 < domains.size + nl.piIds.size) → inp ⟨c.1, h⟩ = c.2
  nextState := fun allIn st =>
    let (clkTicks, inp) := splitTicksBits allIn
    evalNetlistNextDomains nl domains clkTicks inp st
  outFn := fun allIn st =>
    let (_, inp) := splitTicksBits allIn
    evalNetlistOut nl inp st
  blackboxes := []

/-- Fresh primary-input `NetId`s `base, base + 1, ..., base + k - 1` allocated for domain ticks. -/
def tickPiIds (base k : Nat) : Array NetId :=
  Array.ofFn (n := k) fun d => base + d.val

/-- Re-express multi-clock domain ticks `domains` as ordinary active-high primary-input flop
enables on fresh net IDs `nl.numNets .. nl.numNets + domains.size - 1`. -/
def ticksToEnables (nl : ElabNetlist) (domains : Array ClockDomain) : ElabNetlist :=
  let k := domains.size
  { numNets := nl.numNets + k
  , piIds := tickPiIds nl.numNets k ++ nl.piIds
  , poSigs := nl.poSigs
  , flops := nl.flops.map fun f =>
      let dIdx := ElabNetlist.flopDomainIdx domains f
      let tickSig : NetSig := if dIdx < k then .net (nl.numNets + dIdx) else .const false
      let tickEn : ElabEnable := { enSig := tickSig, enActive := true, teSig? := none }
      { f with enConds := tickEn :: f.enConds }
  , drivers := nl.drivers
  , blackboxes := nl.blackboxes }

/-- Reverse `piIds` and `poSigs` of an `ElabNetlist` so port bit `0` is LSB of the last port
(matching `qtypeToBits` on a `QStruct` whose fields follow the Verilog module header). -/
def revElabIo (nl : ElabNetlist) : ElabNetlist :=
  { nl with piIds := nl.piIds.reverse, poSigs := nl.poSigs.reverse }

/-! ## 3. Kernel-Fast `ElabNetlist → AigerSeq`, `maskAigerOutputs` & `checkRMapWf` -/

/-- List-based (`O(N)` kernel-reducible) PO masking on an `AigerSeq`. -/
def maskAigerOutputs (poMask : Array Bool) (g : AigerSeq) : AigerSeq :=
  let maskedList := (List.range g.outs.size).map fun j =>
    if poMask.getD j true then g.outs.getD j 0 else 0
  { g with outs := maskedList.toArray }

/-- Kernel-fast (`O(N log N)`) lowering of an `ElabNetlist` directly to an `AigerSeq`
(using `fastLowerElabToAig` and list-based `normalizeAndPair`). -/
def fastElabToAigerSeq (nl : ElabNetlist) : Option AigerSeq :=
  if nl.numNets < u32Bound then
    match fastLowerElabToAig nl with
    | .error _ => none
    | .ok (aig, nextLits, outLits) =>
      let I := nl.piIds.size
      let L := nl.flops.size
      let O := nl.poSigs.size
      let A := aig.nodes.size
      if I + L + A ≤ aigerMaxM then
        some
          { I := I
          , L := L
          , O := O
          , A := A
          , latchNext := nextLits
          , latchReset := (List.replicate L LatchReset.undef).toArray
          , outs := outLits
          , ands := (aig.nodes.toList.map normalizeAndPair).toArray }
      else
        none
  else
    none

/-- Decidable linear-time check that a `List Nat` is strictly ascending. -/
def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

/-- Decidable `O(|entries| + |piConsts|)` checker for `RMap.Wf I0 L0 L1`. -/
def checkRMapWf (rm : RMap) (I0 L0 L1 : Nat) : Bool :=
  (rm.entries.size == L1) &&
  rm.entries.toList.all (fun e =>
    match e with
    | .goldBit idx _ => decide (idx < L0)
    | _ => true) &&
  rm.piConsts.all (fun c => decide (c.1 < I0)) &&
  isStrictlySorted (rm.piConsts.map Prod.fst)

/-- Pull back a golden register state `sA : Bits LA` along `rm : RMap` into an implementation
register state `Bits LB` satisfying `(rm.toRegCorr LA LB hrm).Rel sA (pullbackState rm LB sA)`. -/
def pullbackState {LA : Nat} (rm : RMap) (LB : Nat) (sA : Bits LA) : Bits LB :=
  fun i =>
    match rm.entries.getD i.val .free with
    | .goldBit idx inv => (if h : idx < LA then sA ⟨idx, h⟩ else false) ^^ inv
    | .constVal val => val
    | .free => false

end

public section

/-! ## 4. Soundness of Marshaling, `maskSeqCircuit`, `ticksToEnables` & `revElabIo` -/

private theorem nodup_getElem_inj_local {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exfalso
      have hj' : j < xs.length := by simpa using hj
      have hxeq : x = xs[j]'hj' := by simpa using heq
      exact h.1 (hxeq ▸ List.getElem_mem hj')
    · exfalso
      have hi' : i < xs.length := by simpa using hi
      have hxeq : xs[i]'hi' = x := by simpa using heq
      exact h.1 (hxeq ▸ List.getElem_mem hi')
    · exact congrArg (· + 1) (ih h.2 (by simpa using hi) (by simpa using hj) (by simpa using heq))

private theorem nodup_append_singleton_local {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨?_, ih hnd.2 (fun hm => hnot (List.mem_cons_of_mem y hm))⟩
    rintro (h1 | rfl)
    · exact hnd.1 h1
    · exact hnot List.mem_cons_self

private theorem nodup_reverse_local {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact nodup_append_singleton_local (ih h.2) (by simpa using h.1)

private theorem nodup_map_inj_local {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih h.2⟩
    rintro ⟨y, hy, hfy⟩
    exact h.1 (hinj y x hfy ▸ hy)

private theorem list_all_congr_mem {α : Type} (xs : List α) (p1 p2 : α → Bool)
    (h : ∀ x ∈ xs, p1 x = p2 x) : xs.all p1 = xs.all p2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem traceEquiv_congr {c1 c1' c2 c2' : SeqCircuit}
    (heq1 : c1 = c1') (heq2 : c2 = c2')
    {hIn : c2.nIn = c1.nIn} {hOut : c2.nOut = c1.nOut}
    {R0 : Bits c1.nReg → Bits c2.nReg → Prop}
    {hIn' : c2'.nIn = c1'.nIn} {hOut' : c2'.nOut = c1'.nOut}
    {R0' : Bits c1'.nReg → Bits c2'.nReg → Prop}
    (hR : ∀ sG sI, R0' (Bits.cast (congrArg SeqCircuit.nReg heq1) sG)
      (Bits.cast (congrArg SeqCircuit.nReg heq2) sI) → R0 sG sI)
    (h : TraceEquiv c1 c2 hIn hOut R0) :
    TraceEquiv c1' c2' hIn' hOut' R0' := by
  subst heq1 heq2
  intro sG0 sI0 hG hI hR0 tr _trI hAG hAI t
  exact h sG0 sI0 hG hI (hR sG0 sI0 hR0) tr hAG hAI t

@[simp] theorem revBits_revBits {n : Nat} (bs : Bits n) : revBits (revBits bs) = bs := by
  funext i
  simp only [revBits]
  congr 1
  ext
  dsimp only
  omega

theorem qtypeOfBitsMsb_qtypeToBitsMsb (t : QType) (v : t.interp) :
    qtypeOfBitsMsb t (qtypeToBitsMsb t v) = v := by
  unfold qtypeOfBitsMsb qtypeToBitsMsb
  rw [revBits_revBits, qtypeOfBits_qtypeToBits]

@[simp] theorem splitTicksBits_joinTicksIn {k n : Nat} (ct : Bits k) (inp : Bits n) :
    splitTicksBits (joinTicksIn ct inp) = (ct, inp) := by
  apply Prod.ext
  · funext d; simp [splitTicksBits, joinTicksIn]
  · funext i; simp [splitTicksBits, joinTicksIn, show ¬ (k + i.val < k) by omega]

@[simp] theorem joinTicksIn_splitTicksBits {k n : Nat} (v : Bits (k + n)) :
    joinTicksIn (splitTicksBits v).1 (splitTicksBits v).2 = v := by
  funext i
  simp only [joinTicksIn, splitTicksBits]
  by_cases h : i.val < k
  · simp [h]
  · simp only [h, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

theorem stateAt_maskSeqCircuit (c : SeqCircuit) (poMask : Array Bool)
    (s0 : Bits c.nReg) (tr : Nat → Bits c.nIn) (t : Nat) :
    stateAt (maskSeqCircuit poMask c) s0 tr t = stateAt c s0 tr t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change (maskSeqCircuit poMask c).nextState (tr k) (stateAt (maskSeqCircuit poMask c) s0 tr k) =
      c.nextState (tr k) (stateAt c s0 tr k)
    rw [ih]
    rfl

theorem maskSeqCircuit_allTrue (c : SeqCircuit) (poMask : Array Bool)
    (hall : (List.range c.nOut).all (fun j => poMask.getD j true) = true) :
    maskSeqCircuit poMask c = c := by
  cases c
  simp only [maskSeqCircuit, SeqCircuit.mk.injEq, heq_eq_eq, true_and, and_true]
  funext inp st j
  have hmem : j.val ∈ List.range _ := List.mem_range.mpr j.isLt
  have hj := List.all_eq_true.mp hall j.val hmem
  simp [hj]

private theorem combNetExpr_eval_congr_local (e : CombNetExpr) (env1 env2 : NetId → Bool)
    (h : ∀ id ∈ e.deps, env1 id = env2 id) : e.eval env1 = e.eval env2 := by
  induction e with
  | const _ => rfl
  | net id => exact h id (by simp [CombNetExpr.deps])
  | not e ih =>
    simp only [CombNetExpr.eval]
    exact congrArg (!·) (ih fun id hid => h id (by simpa [CombNetExpr.deps] using hid))
  | and a b iha ihb =>
    simp only [CombNetExpr.eval]
    rw [iha fun id hid => h id (by simp [CombNetExpr.deps, hid]),
        ihb fun id hid => h id (by simp [CombNetExpr.deps, hid])]
  | or a b iha ihb =>
    simp only [CombNetExpr.eval]
    rw [iha fun id hid => h id (by simp [CombNetExpr.deps, hid]),
        ihb fun id hid => h id (by simp [CombNetExpr.deps, hid])]
  | xor a b iha ihb =>
    simp only [CombNetExpr.eval]
    rw [iha fun id hid => h id (by simp [CombNetExpr.deps, hid]),
        ihb fun id hid => h id (by simp [CombNetExpr.deps, hid])]
  | ite c t f ihc iht ihf =>
    simp only [CombNetExpr.eval]
    rw [ihc fun id hid => h id (by simp [CombNetExpr.deps, hid]),
        iht fun id hid => h id (by simp [CombNetExpr.deps, hid]),
        ihf fun id hid => h id (by simp [CombNetExpr.deps, hid])]

private theorem netSig_eval_congr_local (s : NetSig) (env1 env2 : NetId → Bool)
    (h : ∀ id ∈ s.deps, env1 id = env2 id) : s.eval env1 = s.eval env2 := by
  cases s with
  | const _ => rfl
  | net id => exact h id (by simp [NetSig.deps])

private theorem optNetSig_eval_congr_local (s? : Option NetSig) (env1 env2 : NetId → Bool)
    (h : ∀ s, s? = some s → ∀ id ∈ s.deps, env1 id = env2 id) :
    (match s? with | none => false | some s => s.eval env1) =
      (match s? with | none => false | some s => s.eval env2) := by
  cases s? with
  | none => rfl
  | some s => exact netSig_eval_congr_local s env1 env2 (h s rfl)

private theorem evalDrivers_congr_below (numNets : Nat) (ds : List CombNetDriver)
    (hds : ∀ d ∈ ds, d.outId < numNets ∧ ∀ id ∈ d.expr.deps, id < numNets)
    (env1 env2 : NetId → Bool)
    (hag : ∀ id < numNets, env1 id = env2 id) :
    (∀ id < numNets, evalDrivers env1 ds id = evalDrivers env2 ds id) ∧
    (∀ id, numNets ≤ id → evalDrivers env1 ds id = env1 id) := by
  induction ds generalizing env1 env2 with
  | nil => exact ⟨hag, fun _ _ => rfl⟩
  | cons d ds ih =>
    have hd := hds d List.mem_cons_self
    have hexpr : d.expr.eval env1 = d.expr.eval env2 :=
      combNetExpr_eval_congr_local d.expr env1 env2 (fun id hid => hag id (hd.2 id hid))
    have hag' : ∀ id < numNets, evalDriver env1 d id = evalDriver env2 d id := by
      intro id hid
      unfold evalDriver
      split
      · exact hexpr
      · exact hag id hid
    have hrec := ih (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
      (evalDriver env1 d) (evalDriver env2 d) hag'
    refine ⟨hrec.1, fun id hge => ?_⟩
    have hneNat : id ≠ d.outId := Nat.ne_of_gt (Nat.lt_of_lt_of_le hd.1 hge)
    have hne : (id == d.outId) = false := beq_false_of_ne hneNat
    unfold evalDrivers
    simp only [List.foldl_cons]
    change evalDrivers (evalDriver env1 d) ds id = env1 id
    rw [hrec.2 id hge]
    simp [evalDriver, hne]

private theorem find_finRange_eq_some_iff {n : Nat} {p : Fin n → Bool} {i : Fin n} :
    (List.finRange n).find? p = some i ↔
      p i = true ∧ ∀ j : Fin n, j.val < i.val → p j = false := by
  constructor
  · intro h
    have hp := List.find?_some h
    refine ⟨hp, fun j hj => ?_⟩
    have hBefore := List.find?_eq_some_iff_append.mp h
    rcases hBefore with ⟨_, xs, ys, hEq, hNot⟩
    have hLen : xs.length = i.val := by
      have hxsLt : xs.length < (List.finRange n).length := by rw [hEq]; simp
      have hAt : (List.finRange n)[xs.length]'hxsLt = i := by simp [hEq]
      have hv : ((List.finRange n)[xs.length]'hxsLt).val = xs.length := by simp
      rw [hAt] at hv
      exact hv.symm
    have hjMem : j ∈ xs := by
      have hjLt : j.val < (xs ++ i :: ys).length := by rw [← hEq]; simp [j.isLt]
      have hAt : (xs ++ i :: ys)[j.val]'hjLt = j := by simp [← hEq]
      rw [List.getElem_append_left (by omega)] at hAt
      rw [← hAt]
      exact List.getElem_mem (by omega)
    cases hpj : p j
    · rfl
    · have hbad := hNot j hjMem; rw [hpj] at hbad; cases hbad
  · rintro ⟨hpi, hprev⟩
    rcases hf : (List.finRange n).find? p with _ | k
    · have hmem : i ∈ List.finRange n := List.mem_finRange i
      exact absurd hpi (by simpa using List.find?_eq_none.mp hf i hmem)
    · have hpk := List.find?_some hf
      rcases Nat.lt_trichotomy k.val i.val with hlt | heq | hgt
      · rw [hprev k hlt] at hpk; cases hpk
      · exact congrArg some (Fin.ext heq)
      · rcases (List.find?_eq_some_iff_append.mp hf).2 with ⟨xs, ys, hEq, hNot⟩
        have hLen : xs.length = k.val := by
          have hxsLt : xs.length < (List.finRange n).length := by rw [hEq]; simp
          have hAt : (List.finRange n)[xs.length]'hxsLt = k := by simp [hEq]
          have hv : ((List.finRange n)[xs.length]'hxsLt).val = xs.length := by simp
          rw [hAt] at hv; exact hv.symm
        have hiMem : i ∈ xs := by
          have hiLt : i.val < (xs ++ k :: ys).length := by rw [← hEq]; simp [i.isLt]
          have hAt : (xs ++ k :: ys)[i.val]'hiLt = i := by simp [← hEq]
          rw [List.getElem_append_left (by omega)] at hAt
          rw [← hAt]
          exact List.getElem_mem (by omega)
        have hbad := hNot i hiMem; rw [hpi] at hbad; cases hbad

theorem ticksToEnables_piIds_size (nl : ElabNetlist) (domains : Array ClockDomain) :
    (ticksToEnables nl domains).piIds.size = domains.size + nl.piIds.size := by
  simp [ticksToEnables, tickPiIds]

theorem ticksToEnables_flops_size (nl : ElabNetlist) (domains : Array ClockDomain) :
    (ticksToEnables nl domains).flops.size = nl.flops.size := by
  simp [ticksToEnables]

theorem ticksToEnables_poSigs_size (nl : ElabNetlist) (domains : Array ClockDomain) :
    (ticksToEnables nl domains).poSigs.size = nl.poSigs.size := rfl

private theorem tickPiIds_append_getElem_left (base k : Nat) (arr : Array NetId)
    {idx : Nat} (hLt : idx < k) (hSz : idx < (tickPiIds base k ++ arr).size) :
    (tickPiIds base k ++ arr)[idx]'hSz = base + idx := by
  rw [Array.getElem_append_left (by simp [tickPiIds, hLt])]
  simp [tickPiIds]

private theorem tickPiIds_append_getElem_right (base k : Nat) (arr : Array NetId)
    {idx : Nat} (hGe : k ≤ idx) (hSz : idx < (tickPiIds base k ++ arr).size) :
    (tickPiIds base k ++ arr)[idx]'hSz = arr[idx - k]'(by simp [tickPiIds] at hSz; omega) := by
  rw [Array.getElem_append_right (by simp [tickPiIds, hGe])]
  simp [tickPiIds]

private theorem initEnv_ticksToEnables_below (nl : ElabNetlist) (domains : Array ClockDomain)
    (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    {id : NetId} (hid : id < nl.numNets) :
    initEnv (ticksToEnables nl domains)
      (Bits.cast (ticksToEnables_piIds_size nl domains).symm (joinTicksIn clkTicks inp))
      (Bits.cast (ticksToEnables_flops_size nl domains).symm st) id =
      initEnv nl inp st id := by
  unfold initEnv
  have hFlQId : ∀ j' : Fin (ticksToEnables nl domains).flops.size,
      (ticksToEnables nl domains).flops[j'].qId =
        (nl.flops[j'.val]'(by have := j'.isLt; simp [ticksToEnables] at this; exact this)).qId := by
    intro j'
    change ((ticksToEnables nl domains).flops[j'.val]'j'.isLt).qId = _
    simp [ticksToEnables]
  have hFlFind :
      (List.finRange (ticksToEnables nl domains).flops.size).find?
        (fun j => (ticksToEnables nl domains).flops[j].qId == id) =
      ((List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id)).map
        (Fin.cast (ticksToEnables_flops_size nl domains).symm) := by
    cases hf : (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
    | none =>
      dsimp only [Option.map]
      rw [List.find?_eq_none]
      intro j' _
      have hjLt : j'.val < nl.flops.size := by
        have := j'.isLt; simp [ticksToEnables] at this; exact this
      rw [hFlQId j']
      exact List.find?_eq_none.mp hf ⟨j'.val, hjLt⟩ (List.mem_finRange _)
    | some j =>
      dsimp only [Option.map]
      rw [find_finRange_eq_some_iff]
      obtain ⟨hj1, hj2⟩ := find_finRange_eq_some_iff.mp hf
      refine ⟨?_, fun m hm => ?_⟩
      · rw [hFlQId _]
        exact hj1
      · have hmLt : m.val < nl.flops.size := by
          have := m.isLt; simp [ticksToEnables] at this; exact this
        rw [hFlQId m]
        exact hj2 ⟨m.val, hmLt⟩ hm
  rcases hpi : (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with _ | i
  · have hpi' : (List.finRange (ticksToEnables nl domains).piIds.size).find?
        (fun i' => (ticksToEnables nl domains).piIds[i'] == id) = none := by
      rw [List.find?_eq_none]
      intro i' _
      by_cases hlt : i'.val < domains.size
      · have hAt : (ticksToEnables nl domains).piIds[i'] = nl.numNets + i'.val :=
          tickPiIds_append_getElem_left nl.numNets domains.size nl.piIds hlt i'.isLt
        rw [hAt]
        intro hEq
        have hEqNat : nl.numNets + i'.val = id := beq_iff_eq.mp hEq
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hid (Nat.le_add_right nl.numNets i'.val)) hEqNat
      · have hGe : domains.size ≤ i'.val := Nat.le_of_not_lt hlt
        have hAt := tickPiIds_append_getElem_right nl.numNets domains.size nl.piIds hGe i'.isLt
        change ¬ ((tickPiIds nl.numNets domains.size ++ nl.piIds)[i'.val]'i'.isLt == id) = true
        rw [hAt]
        exact List.find?_eq_none.mp hpi ⟨i'.val - domains.size, by
          have := i'.isLt; simp [ticksToEnables, tickPiIds] at this; omega⟩ (List.mem_finRange _)
    rw [hpi', hFlFind]
    cases (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) <;> simp [Bits.cast]
  · obtain ⟨hi1, hi2⟩ := find_finRange_eq_some_iff.mp hpi
    have hi' : domains.size + i.val < (ticksToEnables nl domains).piIds.size := by
      rw [ticksToEnables_piIds_size]; omega
    have hpi' : (List.finRange (ticksToEnables nl domains).piIds.size).find?
        (fun i' => (ticksToEnables nl domains).piIds[i'] == id) =
        some ⟨domains.size + i.val, hi'⟩ := by
      rw [find_finRange_eq_some_iff]
      refine ⟨?_, fun m hm => ?_⟩
      · have hAt := tickPiIds_append_getElem_right nl.numNets domains.size nl.piIds
          (Nat.le_add_right _ _) hi'
        change ((tickPiIds nl.numNets domains.size ++
          nl.piIds)[domains.size + i.val]'hi' == id) = true
        rw [hAt]
        simpa using hi1
      · dsimp only at hm
        by_cases hlt : m.val < domains.size
        · have hAt := tickPiIds_append_getElem_left nl.numNets domains.size nl.piIds hlt m.isLt
          change ((tickPiIds nl.numNets domains.size ++ nl.piIds)[m.val]'m.isLt == id) = false
          rw [hAt, beq_eq_false_iff_ne]
          exact ne_comm.mp (Nat.ne_of_lt (Nat.lt_of_lt_of_le hid (Nat.le_add_right _ _)))
        · have hGe : domains.size ≤ m.val := Nat.le_of_not_lt hlt
          have hAt := tickPiIds_append_getElem_right nl.numNets domains.size nl.piIds hGe m.isLt
          change ((tickPiIds nl.numNets domains.size ++ nl.piIds)[m.val]'m.isLt == id) = false
          rw [hAt]
          have hmSubLt : m.val - domains.size < nl.piIds.size := by have := i.isLt; omega
          exact hi2 ⟨m.val - domains.size, hmSubLt⟩ (by dsimp only; omega)
    rw [hpi']
    simp only [Bits.cast_apply, Fin.val_cast, joinTicksIn]
    have hNot : ¬ (domains.size + i.val < domains.size) := by omega
    simp only [hNot, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

private theorem initEnv_ticksToEnables_tick (nl : ElabNetlist) (domains : Array ClockDomain)
    (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (d : Fin domains.size) :
    initEnv (ticksToEnables nl domains)
      (Bits.cast (ticksToEnables_piIds_size nl domains).symm (joinTicksIn clkTicks inp))
      (Bits.cast (ticksToEnables_flops_size nl domains).symm st) (nl.numNets + d.val) =
      clkTicks d := by
  unfold initEnv
  have hd' : d.val < (ticksToEnables nl domains).piIds.size := by
    rw [ticksToEnables_piIds_size]; omega
  have hpi' : (List.finRange (ticksToEnables nl domains).piIds.size).find?
      (fun i' => (ticksToEnables nl domains).piIds[i'] == nl.numNets + d.val) =
      some ⟨d.val, hd'⟩ := by
    rw [find_finRange_eq_some_iff]
    refine ⟨?_, fun m hm => ?_⟩
    · have hAt := tickPiIds_append_getElem_left nl.numNets domains.size nl.piIds d.isLt hd'
      change ((tickPiIds nl.numNets domains.size ++
        nl.piIds)[d.val]'hd' == nl.numNets + d.val) = true
      rw [hAt]; simp
    · dsimp only at hm
      have hlt : m.val < domains.size := Nat.lt_trans hm d.isLt
      have hAt := tickPiIds_append_getElem_left nl.numNets domains.size nl.piIds hlt m.isLt
      change ((tickPiIds nl.numNets domains.size ++
        nl.piIds)[m.val]'m.isLt == nl.numNets + d.val) = false
      rw [hAt, beq_eq_false_iff_ne]
      exact fun hEq => Nat.ne_of_lt hm (Nat.add_left_cancel hEq)
  rw [hpi']
  simp [Bits.cast, joinTicksIn, d.isLt]

/-- **Ticks-as-Enables Well-Formedness Lemma (`<= std3`):**
rewriting multi-clock domain ticks as primary-input flop enables preserves `checkElabWf`. -/
theorem checkElabWf_ticksToEnables {nl : ElabNetlist} (domains : Array ClockDomain)
    (hwf : checkElabWf nl = true) :
    checkElabWf (ticksToEnables nl domains) = true := by
  obtain ⟨hPi, hPo, hFl, hDrv, hSrc, hTopo⟩ := checkElabWf_parts hwf
  unfold checkSourcesWf at hSrc
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hSrc
  rcases hSrc with ⟨⟨⟨hPiNodup, hQNodup⟩, hDisj⟩, hDrvDisj⟩
  have hPiNodupL : nl.piIds.toList.Nodup := of_decide_eq_true hPiNodup
  have hQNodupL : (nl.flops.toList.map (·.qId)).Nodup := of_decide_eq_true hQNodup
  unfold checkElabWf
  have hTicksLt : ∀ id ∈ (tickPiIds nl.numNets domains.size).toList,
      id < nl.numNets + domains.size := by
    intro id hid
    rcases List.mem_iff_getElem.mp hid with ⟨i, hi, rfl⟩
    have hiSz : i < domains.size := by simpa [tickPiIds] using hi
    simp [tickPiIds]; omega
  have hTicksGe : ∀ id ∈ (tickPiIds nl.numNets domains.size).toList, nl.numNets ≤ id := by
    intro id hid
    rcases List.mem_iff_getElem.mp hid with ⟨i, _, rfl⟩
    simp [tickPiIds]
  have hTicksNodup : (tickPiIds nl.numNets domains.size).toList.Nodup := by
    have hPair : (tickPiIds nl.numNets domains.size).toList =
        (List.range domains.size).map (nl.numNets + ·) := by
      apply List.ext_getElem (by simp [tickPiIds])
      intro i hi1 hi2
      simp [tickPiIds]
    rw [hPair]
    exact nodup_map_inj_local (fun _ _ h => Nat.add_left_cancel h) List.nodup_range
  have hPiListEq : (ticksToEnables nl domains).piIds.toList =
      (tickPiIds nl.numNets domains.size).toList ++ nl.piIds.toList := by
    simp [ticksToEnables]
  have hQListEq : (ticksToEnables nl domains).flops.toList.map (·.qId) =
      nl.flops.toList.map (·.qId) := by
    simp [ticksToEnables]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hTopo⟩
  · rw [hPiListEq, List.all_eq_true]
    intro id hid
    rw [decide_eq_true_eq]
    rcases List.mem_append.mp hid with ht | hp
    · exact hTicksLt id ht
    · exact Nat.lt_of_lt_of_le (hPi id hp) (Nat.le_add_right _ _)
  · rw [List.all_eq_true]
    intro s hs
    rw [List.all_eq_true]
    intro id hid
    rw [decide_eq_true_eq]
    exact Nat.lt_of_lt_of_le (hPo s hs id hid) (Nat.le_add_right _ _)
  · rw [List.all_eq_true]
    intro f' hf'
    have hfMap : f' ∈ nl.flops.toList.map (fun f =>
        let dIdx := ElabNetlist.flopDomainIdx domains f
        let tickSig : NetSig :=
          if dIdx < domains.size then .net (nl.numNets + dIdx) else .const false
        let ec : ElabEnable := { enSig := tickSig, enActive := true, teSig? := none }
        { f with enConds := ec :: f.enConds }) := by
      simpa [ticksToEnables] using hf'
    rcases List.mem_map.mp hfMap with ⟨f, hf, rfl⟩
    obtain ⟨hq, hd, hen, hrst⟩ := hFl f hf
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)), ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]; intro id hid; rw [decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le (hd id hid) (Nat.le_add_right _ _)
    · rw [List.all_eq_true]; intro e he; rw [List.all_eq_true]; intro id hid; rw [decide_eq_true_eq]
      rcases List.mem_cons.mp he with rfl | he'
      · dsimp only [ElabEnable.deps] at hid
        rw [List.append_nil] at hid
        by_cases hlt : ElabNetlist.flopDomainIdx domains f < domains.size
        · simp only [hlt, ↓reduceIte, NetSig.deps, List.mem_singleton] at hid
          subst hid
          exact Nat.add_lt_add_left hlt nl.numNets
        · simp [hlt, NetSig.deps] at hid
      · exact Nat.lt_of_lt_of_le (hen e he' id hid) (Nat.le_add_right _ _)
    · rw [List.all_eq_true]; intro id hid; rw [decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le (hrst id hid) (Nat.le_add_right _ _)
  · rw [List.all_eq_true]
    intro d hd
    obtain ⟨ho, hdeps⟩ := hDrv d hd
    refine Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (Nat.lt_of_lt_of_le ho (Nat.le_add_right _ _)), ?_⟩
    rw [List.all_eq_true]; intro id hid; rw [decide_eq_true_eq]
    exact Nat.lt_of_lt_of_le (hdeps id hid) (Nat.le_add_right _ _)
  · unfold checkSourcesWf
    rw [hPiListEq, hQListEq]
    have hPiAllNodup :
        ((tickPiIds nl.numNets domains.size).toList ++ nl.piIds.toList).Nodup := by
      rw [List.nodup_append]
      refine ⟨hTicksNodup, hPiNodupL, fun x hxT x' hxP hEq => ?_⟩
      subst hEq
      exact Nat.not_le_of_gt (hPi x hxP) (hTicksGe x hxT)
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hPiAllNodup, decide_eq_true hQNodupL⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro p hp
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map]
      rintro ⟨f, hf, rfl⟩
      rcases List.mem_append.mp hp with ht | hp0
      · exact Nat.not_le_of_gt (hFl f hf).1 (hTicksGe f.qId ht)
      · exact hDisj f.qId hp0 (List.mem_map.mpr ⟨f, hf, rfl⟩)
    · rw [List.all_eq_true]
      intro d hd
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      refine ⟨fun hmem => ?_, (hDrvDisj d hd).2⟩
      rcases List.mem_append.mp hmem with ht | hp0
      · exact Nat.not_le_of_gt (hDrv d hd).1 (hTicksGe d.outId ht)
      · exact (hDrvDisj d hd).1 hp0

private theorem evalFlopNext_congr_same_rst (clk1 clk2 : Bool) (env1 env2 : NetId → Bool)
    (f1 f2 : ElabFlop) (curQ : Bool)
    (hRstEq : f1.rst = f2.rst)
    (hEn : (clk1 && f1.enConds.all (ElabEnable.eval env1)) =
           (clk2 && f2.enConds.all (ElabEnable.eval env2)))
    (hD : NetSig.eval env1 f1.dSig = NetSig.eval env2 f2.dSig)
    (hRstAct : ∀ rs, f2.rst.sig? = some rs → NetSig.eval env1 rs = NetSig.eval env2 rs)
    (hSetAct : ∀ ss, f2.rst.setSig? = some ss → NetSig.eval env1 ss = NetSig.eval env2 ss) :
    evalFlopNext clk1 env1 f1 curQ = evalFlopNext clk2 env2 f2 curQ := by
  unfold evalFlopNext
  dsimp only
  rw [hRstEq, hEn, hD]
  cases hrs : f2.rst.sig? with
  | none =>
    cases hss : f2.rst.setSig? with
    | none => rfl
    | some ss => simp [hSetAct ss hss]
  | some rs =>
    cases hss : f2.rst.setSig? with
    | none => simp [hRstAct rs hrs]
    | some ss => simp [hRstAct rs hrs, hSetAct ss hss]

/-- **Ticks-as-Enables Next-State Equivalence Lemma (`<= std3`):**
`evalNetlistNext true` on `ticksToEnables nl domains` equals `evalNetlistNextDomains nl domains`
bit-for-bit across all domain tick vectors, primary inputs, and flop states. -/
theorem evalNetlistNext_ticksToEnables {nl : ElabNetlist} (domains : Array ClockDomain)
    (hwf : checkElabWf nl = true)
    (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    Bits.cast (ticksToEnables_flops_size nl domains)
      (evalNetlistNext true (ticksToEnables nl domains)
        (Bits.cast (ticksToEnables_piIds_size nl domains).symm (joinTicksIn clkTicks inp))
        (Bits.cast (ticksToEnables_flops_size nl domains).symm st)) =
      evalNetlistNextDomains nl domains clkTicks inp st := by
  obtain ⟨_, _, hFl, hDrv, _, _⟩ := checkElabWf_parts hwf
  have hDrvEq := evalDrivers_congr_below nl.numNets nl.drivers hDrv
    (initEnv (ticksToEnables nl domains)
      (Bits.cast (ticksToEnables_piIds_size nl domains).symm (joinTicksIn clkTicks inp))
      (Bits.cast (ticksToEnables_flops_size nl domains).symm st))
    (initEnv nl inp st)
    (fun id hid => initEnv_ticksToEnables_below nl domains clkTicks inp st hid)
  funext j
  simp only [Bits.cast_apply, evalNetlistNext, evalNetlistNextDomains]
  have hDrvField : (ticksToEnables nl domains).drivers = nl.drivers := rfl
  rw [hDrvField]
  have hFlAt
    : (ticksToEnables nl domains).flops[j.cast (ticksToEnables_flops_size nl domains).symm] =
      (let f := nl.flops[j]
       { f with enConds :=
          { enSig := if ElabNetlist.flopDomainIdx domains f < domains.size then
              .net (nl.numNets + ElabNetlist.flopDomainIdx domains f) else .const false
          , enActive := true, teSig? := none } :: f.enConds }) := by
    let j' := j.cast (ticksToEnables_flops_size nl domains).symm
    have h1 : (ticksToEnables nl domains).flops[j'] =
        (ticksToEnables nl domains).flops[j.val]'(by simp [ticksToEnables, j.isLt]) := rfl
    have h2 : nl.flops[j] = nl.flops[j.val]'j.isLt := rfl
    dsimp only
    rw [h1, h2]
    simp [ticksToEnables]
  have hFinCast : Fin.cast (ticksToEnables_flops_size nl domains)
      (Fin.cast (ticksToEnables_flops_size nl domains).symm j) = j :=
    Fin.ext rfl
  rw [hFlAt, hFinCast]
  have hfMem : nl.flops[j] ∈ nl.flops.toList := Array.getElem_mem_toList j.isLt
  generalize hfEq : nl.flops[j] = f at hfMem ⊢
  obtain ⟨_, hdB, henB, hrstB⟩ := hFl f hfMem
  apply evalFlopNext_congr_same_rst
  · rfl
  · simp only [List.all_cons, Bool.true_and]
    congr 1
    · unfold ElabEnable.eval
      by_cases hd : ElabNetlist.flopDomainIdx domains f < domains.size
      · simp only [hd, ↓reduceIte, ↓reduceDIte, NetSig.eval, Bool.or_false, beq_true]
        exact (hDrvEq.2 (nl.numNets + ElabNetlist.flopDomainIdx domains f)
          (Nat.le_add_right _ _)).trans
          (initEnv_ticksToEnables_tick nl domains clkTicks inp st
            ⟨ElabNetlist.flopDomainIdx domains f, hd⟩)
      · simp only [hd, ↓reduceIte, ↓reduceDIte, NetSig.eval, Bool.or_false]; rfl
    · refine list_all_congr_mem f.enConds _ _ fun e he => ?_
      unfold ElabEnable.eval
      dsimp only
      have h1 := netSig_eval_congr_local e.enSig
        (evalDrivers (initEnv (ticksToEnables nl domains)
          (Bits.cast (ticksToEnables_piIds_size nl domains).symm (joinTicksIn clkTicks inp))
          (Bits.cast (ticksToEnables_flops_size nl domains).symm st)) nl.drivers)
        (evalDrivers (initEnv nl inp st) nl.drivers)
        (fun id hid => hDrvEq.1 id (henB e he id (by simp [ElabEnable.deps, hid])))
      rw [h1]
      cases hts : e.teSig? with
      | none => rfl
      | some ts =>
        have h2 := netSig_eval_congr_local ts
          (evalDrivers (initEnv (ticksToEnables nl domains)
            (Bits.cast (ticksToEnables_piIds_size nl domains).symm (joinTicksIn clkTicks inp))
            (Bits.cast (ticksToEnables_flops_size nl domains).symm st)) nl.drivers)
          (evalDrivers (initEnv nl inp st) nl.drivers)
          (fun id hid => hDrvEq.1 id (henB e he id (by simp [ElabEnable.deps, hts, List.mem_append,
            hid])))
        dsimp only
        rw [h2]
  · exact netSig_eval_congr_local f.dSig _ _ fun id hid => hDrvEq.1 id (hdB id hid)
  · intro rs hrs
    exact netSig_eval_congr_local rs _ _ fun id hid =>
      hDrvEq.1 id (hrstB id (by simp [ElabReset.deps, hrs, List.mem_append, hid]))
  · intro ss hss
    exact netSig_eval_congr_local ss _ _ fun id hid =>
      hDrvEq.1 id (hrstB id (by simp [ElabReset.deps, hss, List.mem_append, hid]))

/-- **Ticks-as-Enables Output Equivalence Lemma (`<= std3`):**
`evalNetlistOut` on `ticksToEnables nl domains` equals `evalNetlistOut nl` across all inputs. -/
theorem evalNetlistOut_ticksToEnables {nl : ElabNetlist} (domains : Array ClockDomain)
    (hwf : checkElabWf nl = true)
    (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    evalNetlistOut (ticksToEnables nl domains)
      (Bits.cast (ticksToEnables_piIds_size nl domains).symm (joinTicksIn clkTicks inp))
      (Bits.cast (ticksToEnables_flops_size nl domains).symm st) =
      evalNetlistOut nl inp st := by
  obtain ⟨_, hPo, _, hDrv, _, _⟩ := checkElabWf_parts hwf
  have hDrvEq := evalDrivers_congr_below nl.numNets nl.drivers hDrv
    (initEnv (ticksToEnables nl domains)
      (Bits.cast (ticksToEnables_piIds_size nl domains).symm (joinTicksIn clkTicks inp))
      (Bits.cast (ticksToEnables_flops_size nl domains).symm st))
    (initEnv nl inp st)
    (fun id hid => initEnv_ticksToEnables_below nl domains clkTicks inp st hid)
  funext k
  unfold evalNetlistOut
  let k0 : Fin nl.poSigs.size := ⟨k.val, k.isLt⟩
  have hMem : nl.poSigs[k0] ∈ nl.poSigs.toList := Array.getElem_mem_toList k0.isLt
  exact netSig_eval_congr_local nl.poSigs[k0] _ _ fun id hid =>
    hDrvEq.1 id (hPo nl.poSigs[k0] hMem id hid)

theorem revElabIo_piIds_size (nl : ElabNetlist) : (revElabIo nl).piIds.size = nl.piIds.size := by
  simp [revElabIo]

theorem revElabIo_poSigs_size (nl : ElabNetlist) : (revElabIo nl).poSigs.size = nl.poSigs.size := by
  simp [revElabIo]

theorem revElabIo_flops_size (nl : ElabNetlist) : (revElabIo nl).flops.size = nl.flops.size := rfl

theorem checkElabWf_revElabIo {nl : ElabNetlist} (hwf : checkElabWf nl = true) :
    checkElabWf (revElabIo nl) = true := by
  obtain ⟨hPi, hPo, hFl, hDrv, hSrc, hTopo⟩ := checkElabWf_parts hwf
  unfold checkSourcesWf at hSrc
  simp only [Bool.and_eq_true] at hSrc
  rcases hSrc with ⟨⟨⟨hPiNodup, hQNodup⟩, hDisj⟩, hDrvDisj⟩
  have hPiNodupL : nl.piIds.toList.Nodup := of_decide_eq_true hPiNodup
  unfold checkElabWf
  have hPiRevList : (revElabIo nl).piIds.toList = nl.piIds.toList.reverse := by
    simp [revElabIo]
  have hPoRevList : (revElabIo nl).poSigs.toList = nl.poSigs.toList.reverse := by
    simp [revElabIo]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hTopo⟩
  · rw [hPiRevList, List.all_eq_true]; intro id hid; rw [decide_eq_true_eq]
    exact hPi id (List.mem_reverse.mp hid)
  · rw [hPoRevList, List.all_eq_true]; intro s hs; rw [List.all_eq_true]; intro id hid
    rw [decide_eq_true_eq]; exact hPo s (List.mem_reverse.mp hs) id hid
  · rw [List.all_eq_true]; intro f hf
    obtain ⟨hq, hd, hen, hrst⟩ := hFl f hf
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hq, List.all_eq_true.mpr fun id hid => decide_eq_true (hd id hid)⟩,
      List.all_eq_true.mpr fun e he => List.all_eq_true.mpr fun id hid =>
        decide_eq_true (hen e he id hid)⟩,
      List.all_eq_true.mpr fun id hid => decide_eq_true (hrst id hid)⟩
  · rw [List.all_eq_true]; intro d hd
    obtain ⟨ho, hdeps⟩ := hDrv d hd
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ho, List.all_eq_true.mpr fun id hid => decide_eq_true (hdeps id hid)⟩
  · unfold checkSourcesWf
    have hFlEq : (revElabIo nl).flops = nl.flops := rfl
    have hDrvEq : (revElabIo nl).drivers = nl.drivers := rfl
    rw [hPiRevList, hFlEq, hDrvEq]
    have hRevNodup : nl.piIds.toList.reverse.Nodup := nodup_reverse_local hPiNodupL
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hRevNodup, hQNodup⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]; intro p hp
      exact List.all_eq_true.mp hDisj p (List.mem_reverse.mp hp)
    · rw [List.all_eq_true]; intro d hd
      have hd0 := List.all_eq_true.mp hDrvDisj d hd
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, List.mem_reverse] at hd0 ⊢
      exact hd0

private theorem revElabIo_piIds_getElem (nl : ElabNetlist) (i : Fin (revElabIo nl).piIds.size) :
    (revElabIo nl).piIds[i] =
      nl.piIds[(⟨nl.piIds.size - 1 - i.val, by
        have := i.isLt; simp [revElabIo] at this; omega⟩ : Fin nl.piIds.size)] := by
  rcases nl with ⟨numNets, piIds, poSigs, flops, drivers, bbs⟩
  dsimp only [revElabIo] at i ⊢
  change piIds.reverse.toList[i.val]'(by simpa using i.isLt) = _
  simp [List.getElem_reverse]

private theorem revElabIo_poSigs_getElem (nl : ElabNetlist) (k : Fin (revElabIo nl).poSigs.size) :
    (revElabIo nl).poSigs[k] =
      nl.poSigs[(⟨nl.poSigs.size - 1 - k.val, by
        have := k.isLt; simp [revElabIo] at this; omega⟩ : Fin nl.poSigs.size)] := by
  rcases nl with ⟨numNets, piIds, poSigs, flops, drivers, bbs⟩
  dsimp only [revElabIo] at k ⊢
  change poSigs.reverse.toList[k.val]'(by simpa using k.isLt) = _
  simp [List.getElem_reverse]

private theorem initEnv_revElabIo {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    initEnv (revElabIo nl) (Bits.cast (revElabIo_piIds_size nl).symm (revBits inp)) st =
      initEnv nl inp st := by
  have hSrc := (checkElabWf_parts hwf).2.2.2.2.1
  unfold checkSourcesWf at hSrc
  simp only [Bool.and_eq_true] at hSrc
  have hPiNodup : nl.piIds.toList.Nodup := of_decide_eq_true hSrc.1.1.1
  funext id
  unfold initEnv
  cases hpi : (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
  | none =>
    have hpi' : (List.finRange (revElabIo nl).piIds.size).find?
        (fun i' => (revElabIo nl).piIds[i'] == id) = none := by
      rw [List.find?_eq_none]
      intro i' _
      rw [revElabIo_piIds_getElem nl i']
      exact List.find?_eq_none.mp hpi _ (List.mem_finRange _)
    rw [hpi']
    dsimp only
    rcases nl with ⟨numNets, piIds, poSigs, flops, drivers, bbs⟩
    dsimp only [revElabIo]
    cases List.find? (fun j => flops[j].qId == id) (List.finRange flops.size) <;> rfl
  | some i =>
    obtain ⟨hi1, _⟩ := find_finRange_eq_some_iff.mp hpi
    have hiEq : nl.piIds[i] = id := beq_iff_eq.mp hi1
    have hRevIdxLt : nl.piIds.size - 1 - i.val < (revElabIo nl).piIds.size := by
      rw [revElabIo_piIds_size]; omega
    have hpi' : (List.finRange (revElabIo nl).piIds.size).find?
        (fun i' => (revElabIo nl).piIds[i'] == id) =
        some ⟨nl.piIds.size - 1 - i.val, hRevIdxLt⟩ := by
      rw [find_finRange_eq_some_iff]
      refine ⟨?_, fun m hm => ?_⟩
      · rw [revElabIo_piIds_getElem nl ⟨nl.piIds.size - 1 - i.val, hRevIdxLt⟩]
        have hFinEq : (⟨nl.piIds.size - 1 - (nl.piIds.size - 1 - i.val), by have := i.isLt; omega⟩ :
            Fin nl.piIds.size) = i := Fin.ext (by dsimp only; have := i.isLt; omega)
        rw [hFinEq]
        exact hi1
      · dsimp only at hm
        rw [revElabIo_piIds_getElem nl m, beq_eq_false_iff_ne]
        intro hEq
        have hmRev : m.val < nl.piIds.size := by
          have := m.isLt; simpa [revElabIo_piIds_size] using this
        have hInj := nodup_getElem_inj_local hPiNodup
          (i := nl.piIds.size - 1 - m.val) (j := i.val)
          (by simp; omega) (by simp [i.isLt])
          (by simpa using hEq.trans hiEq.symm)
        have := i.isLt; omega
    rw [hpi']
    simp only [Bits.cast_apply, Fin.val_cast, revBits]
    congr 1; ext; dsimp only; have := i.isLt; omega

theorem evalNetlistNext_revElabIo {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    (clkActive : Bool) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    evalNetlistNext clkActive (revElabIo nl)
      (Bits.cast (revElabIo_piIds_size nl).symm (revBits inp)) st =
      evalNetlistNext clkActive nl inp st := by
  unfold evalNetlistNext
  rw [initEnv_revElabIo hwf inp st]
  rfl

theorem evalNetlistOut_revElabIo {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    Bits.cast (revElabIo_poSigs_size nl)
      (evalNetlistOut (revElabIo nl)
        (Bits.cast (revElabIo_piIds_size nl).symm (revBits inp)) st) =
      revBits (evalNetlistOut nl inp st) := by
  unfold evalNetlistOut
  rw [initEnv_revElabIo hwf inp st]
  funext k
  simp only [Bits.cast_apply, revBits]
  rw [revElabIo_poSigs_getElem nl (k.cast (revElabIo_poSigs_size nl).symm)]
  rfl

/-! ## 5. Soundness of `fastElabToAigerSeq`, `maskAigerOutputs` & `checkRMapWf` -/

private theorem isStrictlySorted_pairwise :
    ∀ (xs : List Nat), isStrictlySorted xs = true → xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (fun _ h => nomatch h) .nil
  | a :: b :: rest, h => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := isStrictlySorted_pairwise (b :: rest) h.2
    rcases htail with _ | ⟨hbRest, hRest⟩
    refine .cons ?_ (.cons hbRest hRest)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (hbRest x hmem)

theorem checkRMapWf_sound {rm : RMap} {I0 L0 L1 : Nat}
    (h : checkRMapWf rm I0 L0 L1 = true) : rm.Wf I0 L0 L1 := by
  unfold checkRMapWf at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hsz, hbd⟩, hpi⟩, hsort⟩
  refine
    { entries_sz := hsz
    , entries_bd := fun i hi => by
        have hmem : rm.entries[i] ∈ rm.entries.toList := Array.getElem_mem_toList hi
        have he := hbd rm.entries[i] hmem
        cases hEntry : rm.entries[i] with
        | goldBit idx inv => rw [hEntry] at he; exact of_decide_eq_true he
        | constVal _ => trivial
        | free => trivial
    , pi_bd := fun c hc => of_decide_eq_true (hpi c hc)
    , pi_sorted := isStrictlySorted_pairwise _ hsort }

private theorem toRegCorr_bitMap_goldBit_local {rm : RMap} {I0 L0 L1 : Nat}
    (hrm : rm.Wf I0 L0 L1) (i : Fin L1) {idx : Nat} {inv : Bool}
    (hbm : rm.entries[i.val]'(by rw [hrm.entries_sz]; exact i.isLt) = .goldBit idx inv) :
    ∃ hidx : idx < L0, (rm.toRegCorr L0 L1 hrm).bitMap i = .goldBit ⟨idx, hidx⟩ inv := by
  simp only [RMap.toRegCorr]
  have hidx : idx < L0 := by
    have hb := hrm.entries_bd i.val (by rw [hrm.entries_sz]; exact i.isLt)
    rw [hbm] at hb; exact hb
  refine ⟨hidx, ?_⟩
  split
  · next idx' inv' hbm' =>
    rw [hbm'] at hbm; injection hbm with h1 h2; subst h1 h2; rfl
  · next _ hbm' => rw [hbm'] at hbm; cases hbm
  · next hbm' => rw [hbm'] at hbm; cases hbm

private theorem toRegCorr_bitMap_constVal_local {rm : RMap} {I0 L0 L1 : Nat}
    (hrm : rm.Wf I0 L0 L1) (i : Fin L1) {val : Bool}
    (hbm : rm.entries[i.val]'(by rw [hrm.entries_sz]; exact i.isLt) = .constVal val) :
    (rm.toRegCorr L0 L1 hrm).bitMap i = .constVal val := by
  simp only [RMap.toRegCorr]
  split
  · next _ _ hbm' => rw [hbm'] at hbm; cases hbm
  · next _ hbm' => rw [hbm'] at hbm; injection hbm with h1; subst h1; rfl
  · next hbm' => rw [hbm'] at hbm; cases hbm

private theorem toRegCorr_bitMap_free_local {rm : RMap} {I0 L0 L1 : Nat}
    (hrm : rm.Wf I0 L0 L1) (i : Fin L1)
    (hbm : rm.entries[i.val]'(by rw [hrm.entries_sz]; exact i.isLt) = .free) :
    (rm.toRegCorr L0 L1 hrm).bitMap i = .free := by
  simp only [RMap.toRegCorr]
  split
  · next _ _ hbm' => rw [hbm'] at hbm; cases hbm
  · next _ hbm' => rw [hbm'] at hbm; cases hbm
  · rfl

theorem pullbackState_rel {I0 LA LB : Nat} (rm : RMap) (hrm : rm.Wf I0 LA LB)
    (sA : Bits LA) :
    (rm.toRegCorr LA LB hrm).Rel sA (pullbackState rm LB sA) := by
  refine ⟨fun i => ?_, trivial⟩
  have hi : i.val < rm.entries.size := by rw [hrm.entries_sz]; exact i.isLt
  have hGet : rm.entries.getD i.val .free = rm.entries[i.val]'hi := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  cases hEntry : rm.entries[i.val]'hi with
  | goldBit idx inv =>
    obtain ⟨hidx, hbm⟩ := toRegCorr_bitMap_goldBit_local hrm i hEntry
    rw [hbm]
    unfold pullbackState
    rw [hGet, hEntry]
    simp [hidx]
  | constVal val =>
    rw [toRegCorr_bitMap_constVal_local hrm i hEntry]
    unfold pullbackState
    rw [hGet, hEntry]
  | free =>
    rw [toRegCorr_bitMap_free_local hrm i hEntry]
    trivial

theorem maskAigerOutputs_wf {g : AigerSeq} (hwf : g.Wf) (poMask : Array Bool) :
    (maskAigerOutputs poMask g).Wf := by
  refine
    { m_le := hwf.m_le
    , latchNext_sz := hwf.latchNext_sz
    , latchReset_sz := hwf.latchReset_sz
    , outs_sz := by simp [maskAigerOutputs, hwf.outs_sz]
    , ands_sz := hwf.ands_sz
    , latchNext_bd := hwf.latchNext_bd
    , outs_bd := fun j hj => by
        have hj' : j < g.outs.size := by simpa [maskAigerOutputs] using hj
        have hAt : (maskAigerOutputs poMask g).outs[j]'hj =
            (if poMask.getD j true then g.outs[j]'hj' else 0) := by
          have h1 : (maskAigerOutputs poMask g).outs[j]'hj =
              (maskAigerOutputs poMask g).outs.toList[j]'(by simpa using hj) := rfl
          rw [h1]
          simp [maskAigerOutputs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj']
        rw [hAt]
        split
        · exact hwf.outs_bd j hj'
        · simp
    , ands_wf := hwf.ands_wf }

theorem maskAigerOutputs_toSeqCircuit (g : AigerSeq) (hwf : g.Wf)
    (poMask : Array Bool) (piConsts : List (Nat × Bool)) :
    (maskAigerOutputs poMask g).toSeqCircuit piConsts =
      maskSeqCircuit poMask (g.toSeqCircuit piConsts) := by
  unfold AigerSeq.toSeqCircuit maskSeqCircuit
  dsimp only [maskAigerOutputs]
  congr 1
  funext inp s j
  have hj : j.val < g.outs.size := by rw [hwf.outs_sz]; exact j.isLt
  have hAt : ((List.range g.outs.size).map fun k =>
      if poMask.getD k true then g.outs.getD k 0 else 0).toArray.getD j.val 0 =
      (if poMask.getD j.val true then g.outs.getD j.val 0 else 0) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hj]), Option.getD_some]
    simp
  change g.evalLit inp s (((List.range g.outs.size).map fun k =>
      if poMask.getD k true then g.outs.getD k 0 else 0).toArray.getD j.val 0) = _
  rw [hAt]
  split
  · rfl
  · unfold AigerSeq.evalLit; exact Aig.evalLit_zero _ _

/-- Exact `SeqCircuit` equality (`g1.toSeqCircuit piConsts = elabToSeqCircuit nl piConsts`)
from `fastElabToAigerSeq_sound` (`<= std3`). -/
theorem fastElabToAigerSeq_toSeqCircuit_eq {nl : ElabNetlist} {g1 : AigerSeq}
    (hFastWf : fastCheckElabWf nl = true)
    (hLow : fastElabToAigerSeq nl = some g1) :
    g1.Wf ∧
    g1.I = nl.piIds.size ∧
    g1.L = nl.flops.size ∧
    g1.O = nl.poSigs.size ∧
    (∀ piConsts : List (Nat × Bool), g1.toSeqCircuit piConsts = elabToSeqCircuit nl piConsts) := by
  have hwf : checkElabWf nl = true := fastCheckElabWf_sound hFastWf
  unfold fastElabToAigerSeq at hLow
  by_cases hbd : nl.numNets < u32Bound
  · simp only [hbd, ↓reduceIte] at hLow
    rcases hfl : fastLowerElabToAig nl with _ | ⟨aig, nextLits, outLits⟩
    · simp [hfl] at hLow
    simp only [hfl] at hLow
    have hlowStd : lowerElabToAig nl = .ok (aig, nextLits, outLits) :=
      fastLowerElabToAig_eq hbd hfl
    by_cases hMle : nl.piIds.size + nl.flops.size + aig.nodes.size ≤ aigerMaxM
    · simp only [hMle, ↓reduceIte, Option.some.injEq] at hLow
      let lc : LoweredCircuit :=
        { elabNet := nl
        , trace := { moduleName := "", flops := [], asyncResetCount := 0
                   , syncResetCount := 0, noResetCount := 0 }
        , aig := aig, nextLits := nextLits, outLits := outLits }
      have hAndsEq : (aig.nodes.toList.map normalizeAndPair).toArray =
          aig.nodes.map normalizeAndPair := by
        apply Array.toList_inj.mp; simp
      have hRstEq : (List.replicate nl.flops.size LatchReset.undef).toArray =
          nl.defaultLatchResets := rfl
      have h19 : lc.toAiger19 nl.defaultLatchResets = .ok (Aiger19.ofSeq g1) := by
        unfold LoweredCircuit.toAiger19 LoweredCircuit.toAigerSeq
        have hNotGt : ¬ (aigerMaxM < nl.piIds.size + nl.flops.size + aig.nodes.size) := by omega
        simp [lc, hNotGt, ElabNetlist.defaultLatchResets, Except.map, ← hLow,
          Aiger19.ofSeq, hAndsEq, hRstEq]
      have hs := loweredCircuit_toAiger19_sound hwf hlowStd h19
      subst hLow
      refine ⟨hs.1.base_wf, rfl, rfl, rfl, fun piConsts => ?_⟩
      unfold AigerSeq.toSeqCircuit elabToSeqCircuit
      simp only [SeqCircuit.mk.injEq, heq_eq_eq, true_and, and_true]
      refine ⟨?_, ?_, ?_⟩
      · funext s
        apply propext
        constructor
        · intro _; trivial
        · intro _ i
          have hi : i.val < nl.flops.size := i.isLt
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]),
            Option.getD_some]
          simp
      · funext inp st i
        exact (hs.2.2.2.2.2 inp st rfl rfl).1 i
      · funext inp st j
        exact (hs.2.2.2.2.2 inp st rfl rfl).2 j
    · simp [hMle] at hLow
  · simp [hbd] at hLow

/-! ## 6. Compare-Point Sharding Helper (`miterEquiv_of_fraig_shards`) -/

/-- Verify a `CecProb` via a list of output-chunk FRAIG certificates (`(chunkOuts, steps)`),
reusing `StepMiter.shard_equiv_of_chunks` so large miters can be split per register group. -/
theorem miterEquiv_of_fraig_shards {p : CecProb} (hpwf : ProbWf p) (fuel : Nat)
    (shards : List (List (UInt32 × UInt32) × List FraigStep))
    (hNonEmpty : ∀ sh ∈ shards, 1 ≤ sh.1.length ∧ sh.1.length ≤ cecMaxOut)
    (hSub : ∀ sh ∈ shards, ∀ q ∈ sh.1, q ∈ p.outs)
    (hCov : ∀ q ∈ p.outs, ∃ sh ∈ shards, q ∈ sh.1)
    (hVer : shards.all (fun sh => verifyCecFraig fuel ⟨p.orig, sh.1⟩ sh.2) = true) :
    MiterEquiv p.toMiter := by
  refine shard_equiv_of_chunks p.orig p.outs (shards.map Prod.fst) ?_ ?_
  · intro q hq
    rcases hCov q hq with ⟨sh, hsh, hqsh⟩
    exact ⟨sh.1, List.mem_map.mpr ⟨sh, hsh, rfl⟩, hqsh⟩
  · intro c hc
    rcases List.mem_map.mp hc with ⟨sh, hsh, rfl⟩
    have hne := hNonEmpty sh hsh
    have hsw : ProbWf ⟨p.orig, sh.1⟩ :=
      { orig_wf := hpwf.orig_wf
      , orig_bd := hpwf.orig_bd
      , outs_ne := hne.1
      , outs_le := hne.2
      , outs_bd := fun q hq => hpwf.outs_bd q (hSub sh hsh q hq) }
    have hv := List.all_eq_true.mp hVer sh hsh
    exact verifyCecFraig_sound hsw hv

/-! ## 7. Closed `TraceEquiv` Theorems (`<= std3`) & Negative-Control Refutation -/

/-- **Ticks-as-Enables Multi-Domain `TraceEquiv` Lemma (`<= std3`):**
`elabToDomainSeqCircuit nl domains` (`evalNetlistNextDomains`) is trace-equivalent to
`elabToSeqCircuit (ticksToEnables nl domains)` (`evalNetlistNext true`) on all infinite traces. -/
theorem elabDomainSeqCircuit_traceEquiv_ticksToEnables {nl : ElabNetlist}
    (domains : Array ClockDomain) (hwf : checkElabWf nl = true)
    (piConsts : List (Nat × Bool) := []) :
    TraceEquiv
      (elabToDomainSeqCircuit nl domains piConsts)
      (elabToSeqCircuit (ticksToEnables nl domains) piConsts)
      (ticksToEnables_piIds_size nl domains)
      (ticksToEnables_poSigs_size nl domains)
      (fun sD sE => Bits.cast (ticksToEnables_flops_size nl domains) sE = sD) := by
  have hStep : StepMiterHolds
      (elabToDomainSeqCircuit nl domains piConsts)
      (elabToSeqCircuit (ticksToEnables nl domains) piConsts)
      (ticksToEnables_piIds_size nl domains)
      (ticksToEnables_poSigs_size nl domains)
      (fun sD sE => Bits.cast (ticksToEnables_flops_size nl domains) sE = sD)
      (fun _ _ => True) := by
    intro allIn sD sE inpI _ _ hRel _
    subst hRel
    let ct := (splitTicksBits allIn).1
    let inp := (splitTicksBits allIn).2
    have hJoin : joinTicksIn ct inp = allIn := joinTicksIn_splitTicksBits allIn
    have hCastSt :
        Bits.cast (ticksToEnables_flops_size nl domains).symm
          (Bits.cast (ticksToEnables_flops_size nl domains) sE) = sE := by
      funext i; rfl
    refine ⟨?_, ?_, trivial⟩
    · dsimp only [elabToSeqCircuit, elabToDomainSeqCircuit, inpI]
      have hOut := evalNetlistOut_ticksToEnables domains hwf ct inp
        (Bits.cast (ticksToEnables_flops_size nl domains) sE)
      rw [hJoin, hCastSt] at hOut
      exact hOut
    · dsimp only [elabToSeqCircuit, elabToDomainSeqCircuit, inpI]
      have hNxt := evalNetlistNext_ticksToEnables domains hwf ct inp
        (Bits.cast (ticksToEnables_flops_size nl domains) sE)
      rw [hJoin, hCastSt] at hNxt
      exact hNxt
  have hTe := simStep_implies_traceEquiv hStep
  intro sG0 sI0 hIG hII hR tr trI hAG hAI t
  exact hTe sG0 sI0 hIG hII ⟨hR, trivial⟩ tr hAG hAI t

/-- **Main Quartz ↔ `ElabNetlist` Closed `TraceEquiv` Bridge (`<= std3`):**
Assembles `compileWordToAigSeq_sound`, `lowerElabToAig_sound` (via `fastCheckElabWf_sound` and
`fastElabToAigerSeq_toSeqCircuit_eq`), `fastBuildStepMiterProb`, `verifyCecFraig_sound`, and
`aigPair_stepMiter_implies_traceEquiv` under an arbitrary `RMap` (register permutation,
duplicates, constants, free registers, and PI constants) and per-instance `poMask`. -/
theorem quartzSeq_traceEquiv_elabNetlist_rmap {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq}
    (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist}
    (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq}
    (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (poMask : Array Bool)
    {rm : RMap}
    (hrm : checkRMapWf rm g0.I g0.L g1.L = true)
    {p : CecProb}
    (hp : checkOptCecProbEq
      (fastBuildStepMiterProb (maskAigerOutputs poMask g0) (maskAigerOutputs poMask g1) rm) p =
        true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    ∃ (hIn : nl.piIds.size = [In.size].sum)
      (hOut : nl.poSigs.size = [Out.size].sum)
      (hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size),
      TraceEquiv
        (maskSeqCircuit poMask ((flattenQSeq m).toSeqCircuit rm.piConsts))
        (maskSeqCircuit poMask (elabToSeqCircuit nl rm.piConsts))
        hIn hOut
        (rm.toRegCorr [State.size].sum nl.flops.size hrm').Rel := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some g0 :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hg0)
  obtain ⟨hWf0, hI0, hL0, hO0, _, hCirc0⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨hWf1, hI1, hL1, hO1, hCirc1⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hg1)
  have hWf0M : (maskAigerOutputs poMask g0).Wf := maskAigerOutputs_wf hWf0 poMask
  have hWf1M : (maskAigerOutputs poMask g1).Wf := maskAigerOutputs_wf hWf1 poMask
  have hrm0 : rm.Wf g0.I g0.L g1.L := checkRMapWf_sound hrm
  have hrmM : rm.Wf (maskAigerOutputs poMask g0).I (maskAigerOutputs poMask g0).L
      (maskAigerOutputs poMask g1).L := hrm0
  have hpStd : buildStepMiterProb (maskAigerOutputs poMask g0)
      (maskAigerOutputs poMask g1) rm = some p :=
    (fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  obtain ⟨hIM, hOM⟩ := buildStepMiterProb_io hpStd
  have hInG : g1.I = g0.I := hIM.symm
  have hOutG : g1.O = g0.O := hOM.symm
  have hMiter : MiterEquiv p.toMiter :=
    verifyCecFraig_sound (buildStepMiterProb_wf hWf0M hWf1M hrmM hpStd) hver
  have hTeAig := aigPair_stepMiter_implies_traceEquiv hWf0M hWf1M hrmM hpStd hInG hOutG hMiter
  have hIn : nl.piIds.size = [In.size].sum := hI1.symm.trans (hInG.trans hI0)
  have hOut : nl.poSigs.size = [Out.size].sum := hO1.symm.trans (hOutG.trans hO0)
  have hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size := by
    rwa [hI0, hL0, hL1] at hrm0
  have hEq0 : (maskAigerOutputs poMask g0).toSeqCircuit rm.piConsts =
      maskSeqCircuit poMask ((flattenQSeq m).toSeqCircuit rm.piConsts) := by
    rw [maskAigerOutputs_toSeqCircuit g0 hWf0 poMask rm.piConsts, hCirc0 rm.piConsts]
  have hEq1 : (maskAigerOutputs poMask g1).toSeqCircuit rm.piConsts =
      maskSeqCircuit poMask (elabToSeqCircuit nl rm.piConsts) := by
    rw [maskAigerOutputs_toSeqCircuit g1 hWf1 poMask rm.piConsts, hCirc1 rm.piConsts]
  refine ⟨hIn, hOut, hrm', traceEquiv_congr hEq0 hEq1 ?_ hTeAig⟩
  rcases g0 with ⟨g0I, g0L, g0O, g0A, g0LN, g0LR, g0Outs, g0Ands⟩
  rcases g1 with ⟨g1I, g1L, g1O, g1A, g1LN, g1LR, g1Outs, g1Ands⟩
  dsimp only at hI0 hL0 hO0 hI1 hL1 hO1 hrmM hrm'
  subst hI0 hL0 hO0 hI1 hL1 hO1
  intro _ _ hR
  exact hR

/-- **Unmasked Quartz ↔ `ElabNetlist` Closed `TraceEquiv` Corollary (`<= std3`):**
when every bit of `poMask` is `true`, `quartzSeq_traceEquiv_elabNetlist_rmap` simplifies directly
to unmasked `TraceEquiv ((flattenQSeq m).toSeqCircuit rm.piConsts) (elabToSeqCircuit nl
rm.piConsts)`. -/
theorem quartzSeq_traceEquiv_elabNetlist_unmasked {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq}
    (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist}
    (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq}
    (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (poMask : Array Bool)
    (hMaskAll : (List.range [Out.size].sum).all (fun j => poMask.getD j true) = true)
    {rm : RMap}
    (hrm : checkRMapWf rm g0.I g0.L g1.L = true)
    {p : CecProb}
    (hp : checkOptCecProbEq
      (fastBuildStepMiterProb (maskAigerOutputs poMask g0) (maskAigerOutputs poMask g1) rm) p =
        true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    ∃ (hIn : nl.piIds.size = [In.size].sum)
      (hOut : nl.poSigs.size = [Out.size].sum)
      (hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size),
      TraceEquiv
        ((flattenQSeq m).toSeqCircuit rm.piConsts)
        (elabToSeqCircuit nl rm.piConsts)
        hIn hOut
        (rm.toRegCorr [State.size].sum nl.flops.size hrm').Rel := by
  obtain ⟨hIn, hOut, hrm', hTe⟩ :=
    quartzSeq_traceEquiv_elabNetlist_rmap m hwf hg0 hnlWf hg1 poMask hrm hp fuel steps hver
  have hMaskG : maskSeqCircuit poMask ((flattenQSeq m).toSeqCircuit rm.piConsts) =
      (flattenQSeq m).toSeqCircuit rm.piConsts :=
    maskSeqCircuit_allTrue _ poMask hMaskAll
  have hMaskI : maskSeqCircuit poMask (elabToSeqCircuit nl rm.piConsts) =
      elabToSeqCircuit nl rm.piConsts :=
    maskSeqCircuit_allTrue _ poMask (by simpa [elabToSeqCircuit, hOut] using hMaskAll)
  exact ⟨hIn, hOut, hrm', traceEquiv_congr hMaskG hMaskI (fun _ _ h => h) hTe⟩

/-- **Sibling `ElabNetlist` ↔ `ElabNetlist` Closed `TraceEquiv` Bridge (`<= std3`):**
Proves infinite-trace sequential equivalence between two elaborated gate-level netlists `nlA` and
`nlB` under a name-derived register map `rm : RMap` and per-pair structural `poMask`, assembling
`lowerElabToAig_sound` (via `fastElabToAigerSeq_toSeqCircuit_eq`), `fastBuildStepMiterProb`,
`verifyCecFraig_sound`, and `aigPair_stepMiter_implies_traceEquiv`. -/
theorem elabNetlist_sibling_traceEquiv_rmap
    {nlA nlB : ElabNetlist}
    (hwfA : fastCheckElabWf nlA = true)
    (hwfB : fastCheckElabWf nlB = true)
    {gA gB : AigerSeq}
    (hgA : checkAigSeqEq (fastElabToAigerSeq nlA) gA = true)
    (hgB : checkAigSeqEq (fastElabToAigerSeq nlB) gB = true)
    (poMask : Array Bool)
    {rm : RMap}
    (hrm : checkRMapWf rm gA.I gA.L gB.L = true)
    {p : CecProb}
    (hp : checkOptCecProbEq
      (fastBuildStepMiterProb (maskAigerOutputs poMask gA) (maskAigerOutputs poMask gB) rm) p =
        true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    ∃ (hIn : nlB.piIds.size = nlA.piIds.size)
      (hOut : nlB.poSigs.size = nlA.poSigs.size)
      (hrm' : rm.Wf nlA.piIds.size nlA.flops.size nlB.flops.size),
      TraceEquiv
        (maskSeqCircuit poMask (elabToSeqCircuit nlA rm.piConsts))
        (maskSeqCircuit poMask (elabToSeqCircuit nlB rm.piConsts))
        hIn hOut
        (rm.toRegCorr nlA.flops.size nlB.flops.size hrm').Rel := by
  obtain ⟨hWfA, hIA, hLA, hOA, hCircA⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hwfA (checkAigSeqEq_sound hgA)
  obtain ⟨hWfB, hIB, hLB, hOB, hCircB⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hwfB (checkAigSeqEq_sound hgB)
  have hWfAM : (maskAigerOutputs poMask gA).Wf := maskAigerOutputs_wf hWfA poMask
  have hWfBM : (maskAigerOutputs poMask gB).Wf := maskAigerOutputs_wf hWfB poMask
  have hrm0 : rm.Wf gA.I gA.L gB.L := checkRMapWf_sound hrm
  have hrmM : rm.Wf (maskAigerOutputs poMask gA).I (maskAigerOutputs poMask gA).L
      (maskAigerOutputs poMask gB).L := hrm0
  have hpStd : buildStepMiterProb (maskAigerOutputs poMask gA)
      (maskAigerOutputs poMask gB) rm = some p :=
    (fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  obtain ⟨hIM, hOM⟩ := buildStepMiterProb_io hpStd
  have hInG : gB.I = gA.I := hIM.symm
  have hOutG : gB.O = gA.O := hOM.symm
  have hMiter : MiterEquiv p.toMiter :=
    verifyCecFraig_sound (buildStepMiterProb_wf hWfAM hWfBM hrmM hpStd) hver
  have hTeAig := aigPair_stepMiter_implies_traceEquiv hWfAM hWfBM hrmM hpStd hInG hOutG hMiter
  have hIn : nlB.piIds.size = nlA.piIds.size := hIB.symm.trans (hInG.trans hIA)
  have hOut : nlB.poSigs.size = nlA.poSigs.size := hOB.symm.trans (hOutG.trans hOA)
  have hrm' : rm.Wf nlA.piIds.size nlA.flops.size nlB.flops.size := by
    rwa [hIA, hLA, hLB] at hrm0
  have hEqA : (maskAigerOutputs poMask gA).toSeqCircuit rm.piConsts =
      maskSeqCircuit poMask (elabToSeqCircuit nlA rm.piConsts) := by
    rw [maskAigerOutputs_toSeqCircuit gA hWfA poMask rm.piConsts, hCircA rm.piConsts]
  have hEqB : (maskAigerOutputs poMask gB).toSeqCircuit rm.piConsts =
      maskSeqCircuit poMask (elabToSeqCircuit nlB rm.piConsts) := by
    rw [maskAigerOutputs_toSeqCircuit gB hWfB poMask rm.piConsts, hCircB rm.piConsts]
  refine ⟨hIn, hOut, hrm', traceEquiv_congr hEqA hEqB ?_ hTeAig⟩
  rcases gA with ⟨gAI, gAL, gAO, gAA, gALN, gALR, gAOuts, gAAnds⟩
  rcases gB with ⟨gBI, gBL, gBO, gBA, gBLN, gBLR, gBOuts, gBAnds⟩
  dsimp only at hIA hLA hOA hIB hLB hOB hrmM hrm'
  subst hIA hLA hOA hIB hLB hOB
  intro _ _ hR
  exact hR

/-- Decidable single-vector witness that mapped register `regIdxB` transitions to differing next
states between `nlA` and `nlB` on `(inp, sA)` (used for `vendor_sync` negative-control theorems). -/
def checkSiblingNextMismatch (nlA nlB : ElabNetlist) (rm : RMap)
    (inpVec sAVec : Array Bool) (regIdxB : Nat) : Bool :=
  if hIn : nlB.piIds.size = nlA.piIds.size then
    if hB : regIdxB < nlB.flops.size then
      match rm.entries.getD regIdxB .free with
      | .goldBit idxA inv =>
        if hA : idxA < nlA.flops.size then
          let inp : Bits nlA.piIds.size := fun i => inpVec.getD i.val false
          let sA : Bits nlA.flops.size := fun j => sAVec.getD j.val false
          let sB : Bits nlB.flops.size := pullbackState rm nlB.flops.size sA
          let nxtA := evalNetlistNext true nlA inp sA ⟨idxA, hA⟩
          let nxtB := evalNetlistNext true nlB (Bits.cast hIn.symm inp) sB ⟨regIdxB, hB⟩
          nxtB != (nxtA ^^ inv)
        else false
      | _ => false
    else false
  else false

/-- **Kernel-Checked Negative-Control Refutation (`<= std3`):**
if `checkSiblingNextMismatch nlA nlB rm inpVec sAVec regIdxB = true`, then 1-step equivalence
`StepMiterHolds` between `nlA` and `nlB` under `rm` (and any `poMask`) is provably FALSE! -/
theorem elabNetlist_sibling_step_refuted
    (nlA nlB : ElabNetlist) (poMask : Array Bool) (rm : RMap)
    (hIn : nlB.piIds.size = nlA.piIds.size) (hOut : nlB.poSigs.size = nlA.poSigs.size)
    (hrm : rm.Wf nlA.piIds.size nlA.flops.size nlB.flops.size)
    (hNoPiConsts : rm.piConsts = [])
    (inpVec sAVec : Array Bool) (regIdxB : Nat)
    (hMis : checkSiblingNextMismatch nlA nlB rm inpVec sAVec regIdxB = true) :
    ¬ StepMiterHolds
        (maskSeqCircuit poMask (elabToSeqCircuit nlA rm.piConsts))
        (maskSeqCircuit poMask (elabToSeqCircuit nlB rm.piConsts))
        hIn hOut
        (rm.toRegCorr nlA.flops.size nlB.flops.size hrm).Rel
        (fun _ _ => True) := by
  unfold checkSiblingNextMismatch at hMis
  simp only [hIn, ↓reduceDIte] at hMis
  by_cases hB : regIdxB < nlB.flops.size
  · simp only [hB, ↓reduceDIte] at hMis
    have hR : regIdxB < rm.entries.size := by rw [hrm.entries_sz]; exact hB
    have hGet : rm.entries.getD regIdxB .free = rm.entries[regIdxB]'hR := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hR]
    rw [hGet] at hMis
    cases hbm : rm.entries[regIdxB]'hR with
    | free => simp [hbm] at hMis
    | constVal _ => simp [hbm] at hMis
    | goldBit idxA inv =>
      simp only [hbm] at hMis
      by_cases hA : idxA < nlA.flops.size
      · simp only [hA, ↓reduceDIte] at hMis
        have hNe : evalNetlistNext true nlB
            (Bits.cast hIn.symm (fun i => inpVec.getD i.val false))
            (pullbackState rm nlB.flops.size (fun j => sAVec.getD j.val false)) ⟨regIdxB, hB⟩ ≠
          (evalNetlistNext true nlA (fun i => inpVec.getD i.val false)
            (fun j => sAVec.getD j.val false) ⟨idxA, hA⟩ ^^ inv) :=
          bne_iff_ne.mp hMis
        intro hStep
        let inp : Bits nlA.piIds.size := fun i => inpVec.getD i.val false
        let sA : Bits nlA.flops.size := fun j => sAVec.getD j.val false
        let sB : Bits nlB.flops.size := pullbackState rm nlB.flops.size sA
        have hRel0 := pullbackState_rel rm hrm sA
        have hAssA : (maskSeqCircuit poMask (elabToSeqCircuit nlA rm.piConsts)).assume inp sA := by
          intro c hc; simp [hNoPiConsts] at hc
        have hAssB : (maskSeqCircuit poMask (elabToSeqCircuit nlB rm.piConsts)).assume
            (Bits.cast hIn.symm inp) sB := by
          intro c hc; simp [hNoPiConsts] at hc
        have hRes := hStep inp sA sB hAssA hAssB hRel0 trivial
        have hRegNext := hRes.2.1.1 ⟨regIdxB, hB⟩
        obtain ⟨hidxA, hbmCorr⟩ := toRegCorr_bitMap_goldBit_local hrm ⟨regIdxB, hB⟩ hbm
        rw [hbmCorr] at hRegNext
        dsimp only [maskSeqCircuit, elabToSeqCircuit] at hRegNext
        exact hNe hRegNext
      · simp [hA] at hMis
  · simp [hB] at hMis

/-! ## 8. Linear-Time `ByteArray` Wire Encoders (AIGER 1.0, `RMAP1`, `CEC2`, `FDP1`) -/

/-- Append an ASCII/UTF-8 string to a `ByteArray`. -/
def pushAsciiStr (ba : ByteArray) (s : String) : ByteArray :=
  ba ++ s.toUTF8

/-- Append the decimal ASCII representation of `n` to a `ByteArray`. -/
def pushDecNat (ba : ByteArray) (n : Nat) : ByteArray :=
  pushAsciiStr ba (toString n)

/-- Append a 32-bit unsigned integer in little-endian byte order. -/
def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  let b0 := UInt8.ofNat (w.toNat &&& 0xFF)
  let b1 := UInt8.ofNat ((w.toNat >>> 8) &&& 0xFF)
  let b2 := UInt8.ofNat ((w.toNat >>> 16) &&& 0xFF)
  let b3 := UInt8.ofNat ((w.toNat >>> 24) &&& 0xFF)
  (((ba.push b0).push b1).push b2).push b3

/-- Append a 64-bit unsigned integer in little-endian byte order. -/
def pushU64LE (ba : ByteArray) (w : UInt64) : ByteArray :=
  let lo : UInt32 := UInt32.ofNat (w.toNat &&& 0xFFFFFFFF)
  let hi : UInt32 := UInt32.ofNat ((w.toNat >>> 32) &&& 0xFFFFFFFF)
  pushU32LE (pushU32LE ba lo) hi

/-- Append a 7-bit LEB128 unsigned varint to a `ByteArray`. -/
partial def pushVarint (ba : ByteArray) (x : Nat) : ByteArray :=
  if x < 128 then
    ba.push (UInt8.ofNat x)
  else
    pushVarint (ba.push (UInt8.ofNat ((x &&& 0x7F) + 128))) (x >>> 7)

/-- `O(N)` linear-time canonical binary AIGER 1.0 encoder matching `Cec.Seq.encodeAigerSeq`
byte-for-byte on every well-formed `AigerSeq`. -/
def fastEncodeAigerSeqBA (g : AigerSeq) : ByteArray := Id.run do
  let capEst := 64 + 16 * (g.L + g.O) + 3 * g.A
  let mut ba := ByteArray.emptyWithCapacity capEst
  ba := pushAsciiStr ba s!"aig {g.M} {g.I} {g.L} {g.O} {g.A}\n"
  for idx in [0:g.L] do
    let nxt := g.latchNext.getD idx 0
    let rst := g.latchReset.getD idx .zero
    ba := pushDecNat ba nxt.toNat
    match rst with
    | .zero => ba := ba.push 10
    | .one =>
      ba := ba.push 32
      ba := ba.push 49
      ba := ba.push 10
    | .undef =>
      ba := ba.push 32
      ba := pushDecNat ba (2 * (g.I + 1 + idx))
      ba := ba.push 10
  for j in [0:g.O] do
    let lit := g.outs.getD j 0
    ba := pushDecNat ba lit.toNat
    ba := ba.push 10
  for j in [0:g.A] do
    let (a, b) := g.ands.getD j (0, 0)
    let hi := if a.toNat ≤ b.toNat then b.toNat else a.toNat
    let lo := if a.toNat ≤ b.toNat then a.toNat else b.toNat
    let lhs := 2 * (g.I + g.L + 1 + j)
    ba := pushVarint ba (lhs - hi)
    ba := pushVarint ba (hi - lo)
  return ba

/-- `O(N)` linear-time canonical `RMAP1` encoder matching `Cec.Seq.encodeRMapFull` byte-for-byte. -/
def fastEncodeRMapBA (rm : RMap) : ByteArray := Id.run do
  let cap := 16 + 4 * rm.entries.size + 8 * rm.piConsts.length
  let mut ba := ByteArray.emptyWithCapacity cap
  ba := pushU32LE ba rmapMagic
  ba := pushU32LE ba rmapVersion
  ba := pushU32LE ba (UInt32.ofNat rm.entries.size)
  ba := pushU32LE ba (UInt32.ofNat rm.piConsts.length)
  for e in rm.entries do
    ba := pushU32LE ba (UInt32.ofNat (encodeRMapEntryWord e))
  for (piIdx, val) in rm.piConsts do
    ba := pushU32LE ba (UInt32.ofNat piIdx)
    ba := pushU32LE ba (if val then 1 else 0)
  return ba

/-- `O(N)` linear-time canonical `CEC2` encoder matching `FastEncode.encodeCecProbSized`
byte-for-byte. -/
def fastEncodeCecProbBA (p : CecProb) : ByteArray := Id.run do
  let cap := 20 + 8 * (p.orig.nodes.size + p.outs.length)
  let mut ba := ByteArray.emptyWithCapacity cap
  ba := pushU32LE ba cec2Magic
  ba := pushU32LE ba cec2Version
  ba := pushU32LE ba (UInt32.ofNat p.orig.A)
  ba := pushU32LE ba (UInt32.ofNat p.orig.nodes.size)
  ba := pushU32LE ba (UInt32.ofNat p.outs.length)
  for (l0, l1) in p.orig.nodes do
    ba := pushU32LE ba l0
    ba := pushU32LE ba l1
  for (o0, o1) in p.outs do
    ba := pushU32LE ba o0
    ba := pushU32LE ba o1
  return ba

/-- `O(N)` linear-time `FDP1` pair-pack encoder (`32`-byte header + `aig0Bs` + `aig1Bs` + `rmapBs`)
matching `CecFrontDoorProc.encodeFdPairPack` byte-for-byte. -/
def fastEncodeFdPairPackBA (aig0Bs aig1Bs rmapBs : ByteArray) : ByteArray :=
  let cap := 32 + aig0Bs.size + aig1Bs.size + rmapBs.size
  let ba0 := ByteArray.emptyWithCapacity cap
  let ba1 := pushU64LE ba0 0x0000000131504446
  let ba2 := pushU64LE ba1 (UInt64.ofNat aig0Bs.size)
  let ba3 := pushU64LE ba2 (UInt64.ofNat aig1Bs.size)
  let ba4 := pushU64LE ba3 (UInt64.ofNat rmapBs.size)
  ((ba4 ++ aig0Bs) ++ aig1Bs) ++ rmapBs

end

end LeanQbe.T.Examples.Cec.Netlist.SeqBridge
