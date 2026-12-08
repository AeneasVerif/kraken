/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Pure-Lean Binary AIGER 1.9 Spec, Safety Semantics & Reset Compat (`Cec.Seq.Aiger19`)

Extends `Cec.Seq.Aiger` to full binary AIGER 1.9 (`aig M I L O A[ B[ C[ J[ F]]]]\n`):
- `AigerHdr19`, `parseAigerHdr19`, `parseLitSecAux`, `parseAiger19`, `Aiger19`, `Aiger19.Wf`:
  exact binary AIGER 1.9 parser reusing `parseCh`, `parseDec`, `parseVarint`,
  `parseLatchesAux`, `parseAigOutsAux`, `parseAigAndsAux` from `Cec.Seq.Aiger`.
- Conservativity & well-formedness theorems: `parseAigerHdr19_of_hdr`,
  `parseAiger19_of_parseAigerSeq`, `parseAigerSeq_of_parseAiger19`, `parseAiger19_wf`.
- Safety reachability semantics: `Aiger19.badLits`, `Aiger19.BadReachableAt`,
  `Aiger19.SafeUpTo`, `Aiger19.Safe`, and `badReachableAt_mono_cons`.
- Reset-compatibility predicate `ResetCompat`, `resetCompat_initRel`, `traceEquiv_from_reset`,
  and `aigPair_stepMiter_implies_traceEquiv_from_reset` (deriving `TraceEquiv` from reset
  without assuming initial state correspondence).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq.AigGrind

@[expose] public section

/-! ## 1. AIGER 1.9 Data Model & Safety Semantics -/

/-- Convert a Boolean reset value to `LatchReset` (`false ↦ .zero`, `true ↦ .one`). -/
def LatchReset.ofBool (b : Bool) : LatchReset :=
  if b then .one else .zero

@[simp] theorem LatchReset.ofBool_false : LatchReset.ofBool false = .zero := rfl
@[simp] theorem LatchReset.ofBool_true : LatchReset.ofBool true = .one := rfl

/-- Trusted. AIGER 1.9 binary model = 1.0 core + property sections. -/
structure Aiger19 where
  base     : AigerSeq                 -- I L O A, latchNext/latchReset, outs, ands
  bad      : Array UInt32             -- B
  cons     : Array UInt32             -- C
  justice  : Array (Array UInt32)     -- J (parsed, semantically unused)
  fair     : Array UInt32             -- F (parsed, semantically unused)
  nFields  : Nat                      -- 5..9 header fields actually present
  deriving DecidableEq, Repr

/-- Parsed binary AIGER 1.9 header `(M, I, L, O, A, B, C, J, F, nFields)`. -/
structure AigerHdr19 extends AigerHdr where
  B : Nat
  C : Nat
  J : Nat
  F : Nat
  nFields : Nat
  deriving DecidableEq, Repr

namespace Aiger19

/-- Embed an AIGER 1.0 `AigerSeq` as a 5-field `Aiger19` with empty property sections. -/
def ofSeq (g : AigerSeq) : Aiger19 where
  base := g
  bad := #[]
  cons := #[]
  justice := #[]
  fair := #[]
  nFields := 5

/-- Active safety output literals: `outs` when `B = 0` (HWMCC'10 legacy mode), else `bad`. -/
def badLits (g : Aiger19) : Array UInt32 :=
  if g.bad.size = 0 then g.base.outs else g.bad

/-- Trusted. 1.9 safety semantics: `c U (c ∧ b)` at step `k` on property `i`. -/
def BadReachableAt (g : Aiger19) (i k : Nat) : Prop :=
  ∃ (h : i < g.badLits.size) (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I),
    (g.base.toSeqCircuit).initOk s0 ∧
    (∀ t ≤ k, ∀ c ∈ g.cons.toList,
      g.base.evalLit (tr t) (stateAt g.base.toSeqCircuit s0 tr t) c = true) ∧
    g.base.evalLit (tr k) (stateAt g.base.toSeqCircuit s0 tr k) g.badLits[i] = true

/-- Bounded safety: property `i` does not fire within cycles `0 .. k`. -/
def SafeUpTo (g : Aiger19) (i k : Nat) : Prop :=
  ∀ t ≤ k, ¬ g.BadReachableAt i t

/-- Unbounded safety: property `i` never fires on any cycle. -/
def Safe (g : Aiger19) (i : Nat) : Prop :=
  ∀ t, ¬ g.BadReachableAt i t

/-- Well-formedness of `Aiger19`: `base.Wf` and all property literals bounded by `2*M+1`. -/
structure Wf (g : Aiger19) : Prop where
  base_wf : g.base.Wf
  bad_bd : ∀ i (_h : i < g.bad.size), g.bad[i].toNat ≤ 2 * g.base.M + 1
  cons_bd : ∀ i (_h : i < g.cons.size), g.cons[i].toNat ≤ 2 * g.base.M + 1
  justice_bd : ∀ i (_hi : i < g.justice.size) j (_hj : j < g.justice[i].size),
    g.justice[i][j].toNat ≤ 2 * g.base.M + 1
  fair_bd : ∀ i (_h : i < g.fair.size), g.fair[i].toNat ≤ 2 * g.base.M + 1

theorem Wf.badLits_bd {g : Aiger19} (hwf : g.Wf) :
    ∀ i (_h : i < g.badLits.size), g.badLits[i].toNat ≤ 2 * g.base.M + 1 := by
  intro i hi
  unfold badLits at hi ⊢
  split at hi <;> split
  · exact hwf.base_wf.outs_bd i hi
  · contradiction
  · contradiction
  · exact hwf.bad_bd i hi

end Aiger19

/-! ## 2. Pure Binary AIGER 1.9 Parser -/

/-- Parse the mandatory 5-field header prefix `"aig M I L O A"`. -/
def parseAigerHdrPrefix (bs : List UInt8) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let p1 ← parseCh bs 0 97
  let p2 ← parseCh bs p1 105
  let p3 ← parseCh bs p2 103
  let p4 ← parseCh bs p3 32
  let (m32, p5) ← parseDec bs p4
  let p6 ← parseCh bs p5 32
  let (i32, p7) ← parseDec bs p6
  let p8 ← parseCh bs p7 32
  let (l32, p9) ← parseDec bs p8
  let p10 ← parseCh bs p9 32
  let (o32, p11) ← parseDec bs p10
  let p12 ← parseCh bs p11 32
  let (a32, p13) ← parseDec bs p12
  some (m32.toNat, i32.toNat, l32.toNat, o32.toNat, a32.toNat, p13)

/-- Parse up to `rem` optional space-separated decimal fields terminated by `'\n'`. -/
def parseHdr19Tail (bs : List UInt8) (pos : Nat) :
    Nat → List Nat → Option (List Nat × Nat)
  | 0, acc =>
    match parseCh bs pos 10 with
    | some pEnd => some (acc.reverse, pEnd)
    | none => none
  | rem + 1, acc =>
    match parseCh bs pos 10 with
    | some pEnd => some (acc.reverse, pEnd)
    | none =>
      match parseCh bs pos 32 with
      | none => none
      | some pSp =>
        match parseDec bs pSp with
        | none => none
        | some (v, pNext) => parseHdr19Tail bs pNext rem (v.toNat :: acc)

/-- Trusted. `"aig M I L O A[ B[ C[ J[ F]]]]\n"`; omitted fields are 0. -/
def parseAigerHdr19 (bs : List UInt8) : Option (AigerHdr19 × Nat) := do
  let (M, I, L, O, A, p13) ← parseAigerHdrPrefix bs
  let (fields, p14) ← parseHdr19Tail bs p13 4 []
  if M ≤ aigerMaxM && M == I + L + A then
    some ({
      M := M
      I := I
      L := L
      O := O
      A := A
      B := fields.getD 0 0
      C := fields.getD 1 0
      J := fields.getD 2 0
      F := fields.getD 3 0
      nFields := 5 + fields.length
    }, p14)
  else
    none

/-- Literal-section reader (B, C, F, justice literal lists): `cnt` lines `lit\n`, `lit ≤ 2M+1`. -/
def parseLitSecAux (bs : List UInt8) (M cnt pos : Nat) (acc : Array UInt32) :
    Option (Array UInt32 × Nat) :=
  parseAigOutsAux bs M cnt pos acc

/-- Parse `cnt` justice-size lines (`<sz>\n`), accumulating into `acc`. -/
def parseJusticeSizesAux (bs : List UInt8) :
    Nat → Nat → Array Nat → Option (Array Nat × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc =>
    match parseDec bs pos with
    | none => none
    | some (sz, pos1) =>
      match parseCh bs pos1 10 with
      | none => none
      | some pos2 => parseJusticeSizesAux bs k pos2 (acc.push sz.toNat)

/-- Parse justice literal lists for each size in `sizes[idx .. sizes.size)`. -/
def parseJusticeLitsAux (bs : List UInt8) (M : Nat) (sizes : Array Nat)
    (idx pos : Nat) (acc : Array (Array UInt32)) :
    Option (Array (Array UInt32) × Nat) :=
  if h : idx < sizes.size then
    match parseLitSecAux bs M sizes[idx] pos #[] with
    | none => none
    | some (lits, pos1) =>
      parseJusticeLitsAux bs M sizes (idx + 1) pos1 (acc.push lits)
  else
    some (acc, pos)
termination_by sizes.size - idx

/-- Trusted. Sections in file order: latches, outputs, B, C, J sizes, J lits, F, ANDs. -/
def parseAiger19 (bs : List UInt8) : Option Aiger19 := do
  let (hdr, p1) ← parseAigerHdr19 bs
  let (lnxt, lrst, p2) ← parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[]
  let (outs, p3) ← parseAigOutsAux bs hdr.M hdr.O p2 #[]
  let (bad, p4) ← parseLitSecAux bs hdr.M hdr.B p3 #[]
  let (cons, p5) ← parseLitSecAux bs hdr.M hdr.C p4 #[]
  let (jSizes, p6) ← parseJusticeSizesAux bs hdr.J p5 #[]
  let (justice, p7) ← parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[]
  let (fair, p8) ← parseLitSecAux bs hdr.M hdr.F p7 #[]
  let (ands, _) ← parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[]
  some {
    base := {
      I := hdr.I
      L := hdr.L
      O := hdr.O
      A := hdr.A
      latchNext := lnxt
      latchReset := lrst
      outs := outs
      ands := ands
    }
    bad := bad
    cons := cons
    justice := justice
    fair := fair
    nFields := hdr.nFields
  }

/-! ## 3. Header & Parser Conservativity, Well-Formedness, and Monotonicity -/

private theorem parseHdr19Tail_of_newline {bs : List UInt8} {pos pEnd : Nat}
    (h : parseCh bs pos 10 = some pEnd) :
    parseHdr19Tail bs pos 4 [] = some ([], pEnd) := by
  simp [parseHdr19Tail, h]

private theorem parseHdr19Tail_props {bs : List UInt8} :
    ∀ rem pos acc fields pEnd,
      parseHdr19Tail bs pos rem acc = some (fields, pEnd) →
      acc.length ≤ fields.length ∧ fields.length ≤ acc.length + rem ∧
      (fields.length = acc.length → parseCh bs pos 10 = some pEnd ∧ fields = acc.reverse) := by
  intro rem; induction rem with
  | zero =>
    intro pos acc fields pEnd h
    unfold parseHdr19Tail at h
    rcases hc : parseCh bs pos 10 with _ | p10 <;> simp [hc] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, by simp, fun _ => ⟨rfl, rfl⟩⟩
  | succ rem ih =>
    intro pos acc fields pEnd h
    unfold parseHdr19Tail at h
    rcases hc : parseCh bs pos 10 with _ | p10 <;> simp only [hc] at h
    · rcases hs : parseCh bs pos 32 with _ | pSp <;> simp only [hs] at h; · contradiction
      rcases hd : parseDec bs pSp with _ | ⟨v, pNext⟩ <;> simp only [hd] at h; · contradiction
      obtain ⟨hge, hle, _⟩ := ih pNext (v.toNat :: acc) fields pEnd h
      simp only [List.length_cons] at hge hle
      exact ⟨by omega, by omega, fun _ => by omega⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, by simp, fun _ => ⟨rfl, rfl⟩⟩

private theorem parseAigerHdr_eq_prefix (bs : List UInt8) :
    parseAigerHdr bs = (do
      let (M, I, L, O, A, p13) ← parseAigerHdrPrefix bs
      let p14 ← parseCh bs p13 10
      if M ≤ aigerMaxM && M == I + L + A then
        some ({ M := M, I := I, L := L, O := O, A := A }, p14)
      else none) := by
  unfold parseAigerHdr parseAigerHdrPrefix
  simp only [bind, Option.bind]
  repeat (cases parseCh bs _ _ <;> simp; try (cases parseDec bs _ <;> simp))

/-- Header conservativity: any valid 5-field 1.0 header parses identically as 1.9 with
empty `B/C/J/F` counts and `nFields = 5`. -/
theorem parseAigerHdr19_of_hdr {bs : List UInt8} {h : AigerHdr} {p : Nat}
    (hh : parseAigerHdr bs = some (h, p)) :
    parseAigerHdr19 bs =
      some ({ h with B := 0, C := 0, J := 0, F := 0, nFields := 5 }, p) := by
  rw [parseAigerHdr_eq_prefix] at hh
  unfold parseAigerHdr19
  simp only [bind, Option.bind] at hh ⊢
  rcases hpx : parseAigerHdrPrefix bs with _ | ⟨M, I, L, O, A, p13⟩ <;> simp only [hpx] at hh ⊢
  · contradiction
  rcases h14 : parseCh bs p13 10 with _ | p14 <;> simp only [h14] at hh; · contradiction
  rw [parseHdr19Tail_of_newline h14]; dsimp only
  split at hh <;> try contradiction
  next hc =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl, rfl⟩; simp [hc]

/-- Converse header extraction on 5-field headers. -/
theorem parseAigerHdr_of_hdr19 {bs : List UInt8} {h : AigerHdr19} {p : Nat}
    (hh : parseAigerHdr19 bs = some (h, p)) (h5 : h.nFields = 5) :
    parseAigerHdr bs = some (h.toAigerHdr, p) ∧
      h.B = 0 ∧ h.C = 0 ∧ h.J = 0 ∧ h.F = 0 := by
  rw [parseAigerHdr_eq_prefix]
  unfold parseAigerHdr19 at hh
  simp only [bind, Option.bind] at hh ⊢
  rcases hpx : parseAigerHdrPrefix bs with _ | ⟨M, I, L, O, A, p13⟩ <;> simp only [hpx] at hh ⊢
  · contradiction
  rcases h14 : parseHdr19Tail bs p13 4 [] with _ | ⟨fields, p14⟩ <;> simp only [h14] at hh
  · contradiction
  split at hh <;> try contradiction
  next hc =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl, rfl⟩
  obtain ⟨_, _, hnl⟩ := parseHdr19Tail_props 4 p13 [] fields p14 h14
  obtain ⟨hch10, rfl⟩ := hnl (by dsimp only at h5; omega)
  simp [hch10, hc]

/-- Every `AigerSeq` parsed by `parseAigerSeq` also parses identically under `parseAiger19`
as `Aiger19.ofSeq g`. -/
theorem parseAiger19_of_parseAigerSeq {bs : List UInt8} {g : AigerSeq}
    (h : parseAigerSeq bs = some g) :
    parseAiger19 bs = some (Aiger19.ofSeq g) := by
  unfold parseAigerSeq at h; unfold parseAiger19
  simp only [bind, Option.bind] at h ⊢
  rcases hhdr : parseAigerHdr bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at h; · contradiction
  rw [parseAigerHdr19_of_hdr hhdr]; dsimp only
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩ <;>
    simp only [hl] at h ⊢; · contradiction
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩ <;>
    simp only [ho] at h ⊢; · contradiction
  have hbad : parseLitSecAux bs hdr.M 0 p3 #[] = some (#[], p3) := rfl
  have hjs : parseJusticeSizesAux bs 0 p3 #[] = some (#[], p3) := rfl
  have hjl : parseJusticeLitsAux bs hdr.M #[] 0 p3 #[] = some (#[], p3) := by
    simp [parseJusticeLitsAux]
  simp only [hbad, hjs, hjl]
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[] with _ | ⟨ands, p4⟩ <;>
    simp only [ha, Option.some.injEq] at h ⊢; · contradiction
  subst h; rfl

/-- Converse: any 5-field `Aiger19` parsed by `parseAiger19` parses identically under
`parseAigerSeq` to `h.base`. -/
theorem parseAigerSeq_of_parseAiger19 {bs : List UInt8} {h : Aiger19}
    (hp : parseAiger19 bs = some h) (h5 : h.nFields = 5) :
    parseAigerSeq bs = some h.base := by
  unfold parseAiger19 at hp; unfold parseAigerSeq
  simp only [bind, Option.bind] at hp ⊢
  rcases hhdr : parseAigerHdr19 bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at hp; · contradiction
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩ <;>
    simp only [hl] at hp; · contradiction
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩ <;>
    simp only [ho] at hp; · contradiction
  rcases hb : parseLitSecAux bs hdr.M hdr.B p3 #[] with _ | ⟨bad, p4⟩ <;>
    simp only [hb] at hp; · contradiction
  rcases hc : parseLitSecAux bs hdr.M hdr.C p4 #[] with _ | ⟨cons, p5⟩ <;>
    simp only [hc] at hp; · contradiction
  rcases hjs : parseJusticeSizesAux bs hdr.J p5 #[] with _ | ⟨jSizes, p6⟩ <;>
    simp only [hjs] at hp; · contradiction
  rcases hjl : parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[] with _ | ⟨justice, p7⟩ <;>
    simp only [hjl] at hp; · contradiction
  rcases hf : parseLitSecAux bs hdr.M hdr.F p7 #[] with _ | ⟨fair, p8⟩ <;>
    simp only [hf] at hp; · contradiction
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[] with _ | ⟨ands, p9⟩ <;>
    simp only [ha, Option.some.injEq] at hp; · contradiction
  subst hp
  obtain ⟨hhdr0, hB0, hC0, hJ0, hF0⟩ := parseAigerHdr_of_hdr19 hhdr h5
  rw [hhdr0]; dsimp only; simp only [hl, ho]
  rw [hB0] at hb; simp [parseLitSecAux, parseAigOutsAux] at hb; rcases hb with ⟨rfl, rfl⟩
  rw [hC0] at hc; simp [parseLitSecAux, parseAigOutsAux] at hc; rcases hc with ⟨rfl, rfl⟩
  rw [hJ0] at hjs; simp [parseJusticeSizesAux] at hjs; rcases hjs with ⟨rfl, rfl⟩
  simp [parseJusticeLitsAux] at hjl; rcases hjl with ⟨rfl, rfl⟩
  rw [hF0] at hf; simp [parseLitSecAux, parseAigOutsAux] at hf; rcases hf with ⟨rfl, rfl⟩
  simp only [ha]

private theorem parseAigerHdr19_wf {bs : List UInt8} {hdr : AigerHdr19} {p1 : Nat}
    (h : parseAigerHdr19 bs = some (hdr, p1)) :
    hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A ∧
      5 ≤ hdr.nFields ∧ hdr.nFields ≤ 9 := by
  unfold parseAigerHdr19 at h; simp only [bind, Option.bind] at h
  rcases hpx : parseAigerHdrPrefix bs with _ | ⟨M, I, L, O, A, p13⟩ <;> simp only [hpx] at h
  · contradiction
  rcases h14 : parseHdr19Tail bs p13 4 [] with _ | ⟨fields, p14⟩ <;> simp only [h14] at h
  · contradiction
  obtain ⟨_, hle, _⟩ := parseHdr19Tail_props 4 p13 [] fields p14 h14
  split at h <;> try contradiction
  next hc =>
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases h with ⟨rfl, _⟩
  exact ⟨hc.1, hc.2, by dsimp only; omega, by dsimp only; simp at hle; omega⟩

private theorem parseJusticeLitsAux_wf {bs : List UInt8} {M : Nat} {sizes : Array Nat} :
    ∀ k idx pos acc res pos',
      k = sizes.size - idx →
      idx ≤ sizes.size →
      (∀ i (hi : i < acc.size) j (hj : j < acc[i].size), acc[i][j].toNat ≤ 2 * M + 1) →
      parseJusticeLitsAux bs M sizes idx pos acc = some (res, pos') →
      ∀ i (hi : i < res.size) j (hj : j < res[i].size), res[i][j].toNat ≤ 2 * M + 1 := by
  intro k; induction k with
  | zero =>
    intro idx pos acc res pos' hk hle hbd h
    obtain rfl : idx = sizes.size := by omega
    unfold parseJusticeLitsAux at h
    simp only [Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact hbd
  | succ k ih =>
    intro idx pos acc res pos' hk hle hbd h
    have hlt : idx < sizes.size := by omega
    unfold parseJusticeLitsAux at h; simp only [hlt, ↓reduceDIte] at h
    rcases hl : parseLitSecAux bs M sizes[idx] pos #[] with _ | ⟨lits, pos1⟩ <;>
      simp only [hl] at h; · contradiction
    obtain ⟨_, hl_bd⟩ := parseAigOutsAux_wf hl (fun _ hi => by simp at hi)
    refine ih (idx + 1) pos1 (acc.push lits) res pos' (by omega) hlt (fun i hi j hj => ?_) h
    by_cases hi' : i < acc.size <;> simp only [Array.getElem_push, hi', ↓reduceDIte] at hj ⊢
    · exact hbd i hi' j hj
    · exact hl_bd j hj

private theorem parseAiger19_wf_nFields {bs : List UInt8} {g : Aiger19}
    (h : parseAiger19 bs = some g) : g.Wf ∧ 5 ≤ g.nFields ∧ g.nFields ≤ 9 := by
  unfold parseAiger19 at h; simp only [bind, Option.bind] at h
  rcases hhdr : parseAigerHdr19 bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at h; · contradiction
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩ <;>
    simp only [hl] at h; · contradiction
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩ <;>
    simp only [ho] at h; · contradiction
  rcases hb : parseLitSecAux bs hdr.M hdr.B p3 #[] with _ | ⟨bad, p4⟩ <;>
    simp only [hb] at h; · contradiction
  rcases hc : parseLitSecAux bs hdr.M hdr.C p4 #[] with _ | ⟨cons, p5⟩ <;>
    simp only [hc] at h; · contradiction
  rcases hjs : parseJusticeSizesAux bs hdr.J p5 #[] with _ | ⟨jSizes, p6⟩ <;>
    simp only [hjs] at h; · contradiction
  rcases hjl : parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[] with _ | ⟨justice, p7⟩ <;>
    simp only [hjl] at h; · contradiction
  rcases hf : parseLitSecAux bs hdr.M hdr.F p7 #[] with _ | ⟨fair, p8⟩ <;>
    simp only [hf] at h; · contradiction
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[] with _ | ⟨ands, p9⟩ <;>
    simp only [ha, Option.some.injEq] at h; · contradiction
  subst h
  obtain ⟨hm_le, hm_eq, hnf_lo, hnf_hi⟩ := parseAigerHdr19_wf hhdr
  obtain ⟨hln_sz, hlr_sz, hln_bd⟩ :=
    parseLatchesAux_wf (hdr.L - 0) 0 p1 #[] #[] lnxt lrst p2 rfl (Nat.zero_le _) rfl rfl
      (fun _ hi => by simp at hi) hl
  obtain ⟨ho_sz, ho_bd⟩ := parseAigOutsAux_wf ho (fun _ hi => by simp at hi)
  obtain ⟨_, hb_bd⟩ := parseAigOutsAux_wf hb (fun _ hi => by simp at hi)
  obtain ⟨_, hc_bd⟩ := parseAigOutsAux_wf hc (fun _ hi => by simp at hi)
  have hj_bd := parseJusticeLitsAux_wf (jSizes.size - 0) 0 p6 #[] justice p7 rfl
    (Nat.zero_le _) (fun _ hi => by simp at hi) hjl
  obtain ⟨_, hf_bd⟩ := parseAigOutsAux_wf hf (fun _ hi => by simp at hi)
  obtain ⟨ha_sz, ha_bd⟩ :=
    parseAigAndsAux_wf (by unfold aigerMaxM at *; omega) (hdr.A - 0) 0 p8 #[] ands p9 rfl
      (Nat.zero_le _) rfl (fun _ hi => by simp at hi) ha
  exact ⟨⟨⟨by dsimp only [AigerSeq.M]; unfold aigerMaxM at hm_le; omega,
    hln_sz, hlr_sz, by simpa using ho_sz, ha_sz,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hln_bd i hi,
    fun j hj => by simpa [AigerSeq.M, ← hm_eq] using ho_bd j hj, ha_bd⟩,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hb_bd i hi,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hc_bd i hi,
    fun i hi j hj => by simpa [AigerSeq.M, ← hm_eq] using hj_bd i hi j hj,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hf_bd i hi⟩, hnf_lo, hnf_hi⟩

/-- Every successfully parsed `Aiger19` is well-formed (`g.Wf`). -/
theorem parseAiger19_wf {bs : List UInt8} {g : Aiger19}
    (h : parseAiger19 bs = some g) : g.Wf :=
  (parseAiger19_wf_nFields h).1

/-- Parsed `Aiger19` always records `5 ≤ g.nFields ≤ 9`. -/
theorem parseAiger19_nFields {bs : List UInt8} {g : Aiger19}
    (h : parseAiger19 bs = some g) : 5 ≤ g.nFields ∧ g.nFields ≤ 9 :=
  (parseAiger19_wf_nFields h).2

/-- Dropping/weakening constraints in `Aiger19.cons` only enlarges `BadReachableAt`. -/
theorem badReachableAt_mono_cons {g g' : Aiger19}
    (hbase : g'.base = g.base) (hbad : g'.bad = g.bad)
    (hsub : ∀ c ∈ g'.cons.toList, c ∈ g.cons.toList)
    {i k : Nat} (h : g.BadReachableAt i k) :
    g'.BadReachableAt i k := by
  rcases g with ⟨base, bad, cons, justice, fair, nFields⟩
  rcases g' with ⟨base', bad', cons', justice', fair', nFields'⟩
  dsimp only at hbase hbad hsub
  subst hbase hbad
  rcases h with ⟨hi, s0, tr, hinit, hcons, hbadHit⟩
  refine ⟨hi, s0, tr, hinit, fun t ht c hc => hcons t ht c (hsub c hc), hbadHit⟩

/-- Specialization of `badReachableAt_mono_cons` dropping all constraints. -/
theorem badReachableAt_drop_cons (g : Aiger19) {i k : Nat} (h : g.BadReachableAt i k) :
    ({ g with cons := #[] } : Aiger19).BadReachableAt i k :=
  badReachableAt_mono_cons (g := g) (g' := { g with cons := #[] })
    rfl rfl (fun _ hc => by simp at hc) h

/-- Strengthening constraints preserves `SafeUpTo`. -/
theorem safeUpTo_mono_cons {g g' : Aiger19}
    (hbase : g'.base = g.base) (hbad : g'.bad = g.bad)
    (hsub : ∀ c ∈ g'.cons.toList, c ∈ g.cons.toList)
    {i k : Nat} (h : g'.SafeUpTo i k) :
    g.SafeUpTo i k :=
  fun t ht hbadReach => h t ht (badReachableAt_mono_cons hbase hbad hsub hbadReach)

/-- Strengthening constraints preserves `Safe`. -/
theorem safe_mono_cons {g g' : Aiger19}
    (hbase : g'.base = g.base) (hbad : g'.bad = g.bad)
    (hsub : ∀ c ∈ g'.cons.toList, c ∈ g.cons.toList)
    {i : Nat} (h : g'.Safe i) :
    g.Safe i :=
  fun t hbadReach => h t (badReachableAt_mono_cons hbase hbad hsub hbadReach)

/-! ## 4. Reset Compatibility (`ResetCompat`) & `TraceEquiv` from Reset -/

/-- Reset-compatibility condition between gold `g0` and impl `g1` under `rm : RMap`:
- `.goldBit idx inv`: both latches have definite constant resets matching up to `inv`.
- `.constVal v`: impl latch resets to constant `v`.
- `.free`: unconstrained. -/
def ResetCompat (g0 g1 : AigerSeq) (rm : RMap) : Prop :=
  ∀ j < g1.L,
    match rm.entries.getD j .free with
    | .goldBit idx inv =>
      ∃ b : Bool,
        g1.latchReset.getD j .undef = LatchReset.ofBool b ∧
        g0.latchReset.getD idx .undef = LatchReset.ofBool (b ^^ inv)
    | .constVal v =>
      g1.latchReset.getD j .undef = LatchReset.ofBool v
    | .free => True

/-- Computable reset-compatibility checker mirroring C0 `fd19_check_resets`. -/
def checkResetCompat (g0 g1 : AigerSeq) (rm : RMap) : Bool :=
  (List.finRange g1.L).all fun j =>
    match rm.entries.getD j.val .free with
    | .goldBit idx inv =>
      match g1.latchReset.getD j.val .undef, g0.latchReset.getD idx .undef with
      | .zero, r0 => r0 == LatchReset.ofBool inv
      | .one, r0 => r0 == LatchReset.ofBool (!inv)
      | .undef, _ => false
    | .constVal v =>
      g1.latchReset.getD j.val .undef == LatchReset.ofBool v
    | .free => true

theorem checkResetCompat_eq_true_iff (g0 g1 : AigerSeq) (rm : RMap) :
    checkResetCompat g0 g1 rm = true ↔ ResetCompat g0 g1 rm := by
  unfold checkResetCompat ResetCompat; rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hj' := h ⟨j, hj⟩ (List.mem_finRange ⟨j, hj⟩)
    dsimp only at hj' ⊢
    cases hm : rm.entries.getD j .free <;> rw [hm] at hj'
    · next idx inv =>
      cases hr1 : g1.latchReset.getD j .undef <;> rw [hr1] at hj'
      · exact ⟨false, rfl, by simpa [beq_iff_eq] using hj'⟩
      · exact ⟨true, rfl, by simpa [beq_iff_eq] using hj'⟩
      · cases hj'
    · exact beq_iff_eq.mp hj'
    · trivial
  · intro h j _
    have hj := h j.val j.isLt
    cases hm : rm.entries.getD j.val .free <;> rw [hm] at hj
    · rcases hj with ⟨b, hb1, hb0⟩; dsimp only; rw [hb1, hb0]; cases b <;> simp
    · simp [hj]

private theorem initOk_of_ofBool {g : AigerSeq} {pc : List (Nat × Bool)} {s : Bits g.L}
    (hInit : (g.toSeqCircuit pc).initOk s) {i : Fin g.L} {b : Bool}
    (hb : g.latchReset.getD i.val .undef = LatchReset.ofBool b) :
    s i = b := by
  have hi := hInit i; rw [hb] at hi; cases b <;> simpa [LatchReset.ofBool] using hi

/-- Reset compatibility implies `(rm.toRegCorr g0.L g1.L hrm).Rel` on any pair of
reset-valid initial states `(sG, sI)`. -/
theorem resetCompat_initRel {g0 g1 : AigerSeq} {rm : RMap}
    (hrm : rm.Wf g0.I g0.L g1.L) (hc : ResetCompat g0 g1 rm)
    {pc : List (Nat × Bool)}
    (sG : Bits g0.L) (sI : Bits g1.L)
    (hG : (g0.toSeqCircuit pc).initOk sG) (hI : (g1.toSeqCircuit pc).initOk sI) :
    (rm.toRegCorr g0.L g1.L hrm).Rel sG sI := by
  refine ⟨fun j => ?_, trivial⟩
  have hcj := hc j.val j.isLt
  have hj_sz : j.val < rm.entries.size := by rw [hrm.entries_sz]; exact j.isLt
  rw [aig_array_getD_eq_getElem hj_sz] at hcj
  dsimp only [RMap.toRegCorr]
  split
  · next _ idx inv hbm =>
    split at hbm <;> simp at hbm
    next idx' inv' hbm' =>
    rcases hbm with ⟨rfl, rfl⟩
    simp only [hbm'] at hcj
    rcases hcj with ⟨b, hb1, hb0⟩
    have hidx : idx' < g0.L := by simpa [hbm'] using hrm.entries_bd j.val hj_sz
    rw [initOk_of_ofBool hI hb1, initOk_of_ofBool (i := ⟨idx', hidx⟩) hG hb0]
    cases b <;> cases inv' <;> rfl
  · next _ val hbm =>
    split at hbm <;> simp at hbm
    next val' hbm' =>
    subst hbm; simp only [hbm'] at hcj; exact initOk_of_ofBool hI hcj
  · trivial

/-- Lift `TraceEquiv` under `rm.toRegCorr` to `TraceEquiv` from arbitrary reset-valid
initial states (`fun _ _ => True`) whenever `ResetCompat g0 g1 rm` holds. -/
theorem traceEquiv_from_reset {g0 g1 : AigerSeq} {rm : RMap}
    (hrm : rm.Wf g0.I g0.L g1.L) (hc : ResetCompat g0 g1 rm)
    {pc : List (Nat × Bool)}
    {hIn : (g1.toSeqCircuit pc).nIn = (g0.toSeqCircuit pc).nIn}
    {hOut : (g1.toSeqCircuit pc).nOut = (g0.toSeqCircuit pc).nOut}
    (hTe : TraceEquiv (g0.toSeqCircuit pc) (g1.toSeqCircuit pc)
      hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) :
    TraceEquiv (g0.toSeqCircuit pc) (g1.toSeqCircuit pc) hIn hOut (fun _ _ => True) := by
  intro sG0 sI0 hG hI _ tr trI hAssG hAssI t
  exact hTe sG0 sI0 hG hI (resetCompat_initRel hrm hc sG0 sI0 hG hI) tr hAssG hAssI t

/-- End-to-end step-miter + reset compatibility theorem: `MiterEquiv p.toMiter` together with
`ResetCompat g0 g1 rm` implies cycle-for-cycle `TraceEquiv` from reset (`fun _ _ => True`)
without assuming matching initial states. -/
theorem aigPair_stepMiter_implies_traceEquiv_from_reset
    {g0 g1 : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L) (hc : ResetCompat g0 g1 rm)
    {p : CecProb} (hp : buildStepMiterProb g0 g1 rm = some p)
    (hIn : g1.I = g0.I) (hOut : g1.O = g0.O)
    (hm : MiterEquiv p.toMiter) :
    TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
      hIn hOut (fun _ _ => True) :=
  traceEquiv_from_reset hrm hc
    (aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hp hIn hOut hm)

end

end LeanQbe.T.Examples.Cec.Seq
