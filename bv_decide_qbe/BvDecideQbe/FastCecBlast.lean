/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe.FastParse
public import BvDecideQbe.FastCecBlastCore
public import LeanQbe.T.Examples.Cec.BvAigBridge
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode

/-!
# Kernel-Fast `RevAig` + Packed-`Nat` `CEC2` / `AIGER` Miter Bitblaster (`BvDecideQbe.FastCecBlast`)

Eliminates the `O(M^2)` `unpackWordsLinear` bignum-division bottleneck and the `O(G^2)`
`Aig.nodes.push` kernel list-copy bottleneck when discharging `runExec` `SizedBytes` equality
obligations for `cecProc` and `ariscaProc`:
1. `unpackWordsFast`: `O(M log M)` binary bit-slicing unpacker proved equal to `unpackWordsLinear`.
2. `revBlastWordsToMiter`: `O(1)`-cons `RevAig` + strict-spine `radixForce` `BinTree` mirror of
   `Cec.blastWordsToMiter`, proved equal via `revMkAndChecked_toAig` (`<= std3`, `0` `sorry`).
3. `fastBlastPackedCecSized` & `fastBlastPackedAigerSized`: direct `O(G)` Horner `SizedBytes`
   encoders proved equal to `(blastWordsToCecProb (unpackWordsLinear ...)).map encodeCecProbSized`
   and `(blastWordsToAigerMiter (unpackWordsLinear ...)).map encodeAigerSeqSized`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.FastCecBlast

open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (BinTree u32Bound isU32)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz.Backend
open BvDecideQbe.FastCecBlastCore

/-! ## 1. `O(M log M)` Binary Bit-Slicing Word Unpacker (`unpackWordsFast`) -/

@[expose] noncomputable def unpackWordsFast (wordCount packed : Nat) : List Nat :=
  unpackWordsTree wordCount packed

private theorem nat_shiftRight_eq_div_pow_loc (x k : Nat) :
    Nat.shiftRight x k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

theorem unpackWordsFast_eq (wordCount packed : Nat) :
    unpackWordsFast wordCount packed = unpackWordsLinear wordCount packed :=
  unpackWordsTree_eq wordCount packed

/-! ## 2. `O(1)`-Cons `RevAig` Gate & `O(W)` `List UInt32` Vector Operators -/

@[expose] noncomputable def revMkOrChecked (r : RevAig) (a b : UInt32) :
    Option (RevAig × UInt32) :=
  match fastMkAndChecked r (a ^^^ 1) (b ^^^ 1) with
  | some (r1, n) => some (r1, n ^^^ 1)
  | none => none

@[expose] noncomputable def revMkXorChecked (r : RevAig) (a b : UInt32) :
    Option (RevAig × UInt32) :=
  match fastMkAndChecked r a b with
  | none => none
  | some (r1, p1) =>
    match fastMkAndChecked r1 (a ^^^ 1) (b ^^^ 1) with
    | none => none
    | some (r2, p2) => fastMkAndChecked r2 (p1 ^^^ 1) (p2 ^^^ 1)

@[expose] noncomputable def revMkBeqChecked (r : RevAig) (a b : UInt32) :
    Option (RevAig × UInt32) :=
  match revMkXorChecked r a b with
  | some (r1, x) => some (r1, x ^^^ 1)
  | none => none

@[expose] noncomputable def revMkIteChecked (r : RevAig) (c t f : UInt32) :
    Option (RevAig × UInt32) :=
  match fastMkAndChecked r c t with
  | none => none
  | some (r1, p1) =>
    match fastMkAndChecked r1 (c ^^^ 1) f with
    | none => none
    | some (r2, p2) => revMkOrChecked r2 p1 p2

@[expose] def revZipWithGo (step : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32))
    (lhs rhs : Array UInt32) : Nat → Nat → RevAig → Array UInt32 → Option (RevAig × Array UInt32)
  | 0, _, r, acc => some (r, acc)
  | rem + 1, idx, r, acc =>
    match step r (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => none
    | some (r1, bit) => revZipWithGo step lhs rhs rem (idx + 1) r1 (acc.push bit)

@[expose] noncomputable def revAndVec (r : RevAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (RevAig × Array UInt32) :=
  fastZipWithGo fastMkAndChecked w lhs.toList rhs.toList r []

@[expose] noncomputable def revOrVec (r : RevAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (RevAig × Array UInt32) :=
  fastZipWithGo revMkOrChecked w lhs.toList rhs.toList r []

@[expose] noncomputable def revXorVec (r : RevAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (RevAig × Array UInt32) :=
  fastZipWithGo revMkXorChecked w lhs.toList rhs.toList r []

@[expose] noncomputable def revMuxVec (r : RevAig) (w : Nat) (cond : UInt32)
    (tVec fVec : Array UInt32) : Option (RevAig × Array UInt32) :=
  fastZipWithGo (fun rCur t f => revMkIteChecked rCur cond t f) w tVec.toList fVec.toList r []

@[expose] noncomputable def revEqGo (lhs rhs : Array UInt32) :
    Nat → Nat → RevAig → UInt32 → Option (RevAig × UInt32)
  | 0, _, r, acc => some (r, acc)
  | rem + 1, idx, r, acc =>
    match revMkBeqChecked r (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => none
    | some (r1, eqBit) =>
      match fastMkAndChecked r1 acc eqBit with
      | none => none
      | some (r2, acc') => revEqGo lhs rhs rem (idx + 1) r2 acc'

@[expose] noncomputable def revEqVec (r : RevAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (RevAig × UInt32) :=
  fastEqGo revMkBeqChecked fastMkAndChecked w lhs.toList rhs.toList r 1

@[expose] noncomputable def revFullAdder (r : RevAig) (a b cin : UInt32) :
    Option (RevAig × UInt32 × UInt32) :=
  match revMkXorChecked r a b with
  | none => none
  | some (r1, axb) =>
    match revMkXorChecked r1 axb cin with
    | none => none
    | some (r2, sumBit) =>
      match fastMkAndChecked r2 a b with
      | none => none
      | some (r3, ab) =>
        match fastMkAndChecked r3 axb cin with
        | none => none
        | some (r4, axbCin) =>
          match revMkOrChecked r4 ab axbCin with
          | none => none
          | some (r5, cout) => some (r5, sumBit, cout)

@[expose] noncomputable def revAddCarryGo (lhs rhs : Array UInt32) :
    Nat → Nat → RevAig → UInt32 → Array UInt32 → Option (RevAig × Array UInt32 × UInt32)
  | 0, _, r, carry, acc => some (r, acc, carry)
  | rem + 1, idx, r, carry, acc =>
    match revFullAdder r (lhs.getD idx 0) (rhs.getD idx 0) carry with
    | none => none
    | some (r1, sBit, cout) => revAddCarryGo lhs rhs rem (idx + 1) r1 cout (acc.push sBit)

@[expose] noncomputable def revAddVec (r : RevAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (RevAig × Array UInt32) :=
  match fastAddCarryGo revFullAdder w lhs.toList rhs.toList r 0 [] with
  | some (r', sumVec, _) => some (r', sumVec)
  | none => none

@[expose] noncomputable def revSubBorrow (r : RevAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (RevAig × Array UInt32 × UInt32) :=
  match fastAddCarryGo revFullAdder w lhs.toList (fastNotVec w rhs).toList r 1 [] with
  | some (r', diffVec, cout) => some (r', diffVec, cout ^^^ 1)
  | none => none

@[expose] noncomputable def revUltVec (r : RevAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (RevAig × UInt32) :=
  match revSubBorrow r w lhs rhs with
  | some (r', _, ultLit) => some (r', ultLit)
  | none => none

@[expose] noncomputable def revMulGo (w : Nat) (lhs rhs : Array UInt32) (rem : Nat) :
    Nat → RevAig → Array UInt32 → Option (RevAig × Array UInt32) :=
  Nat.rec
    (fun _ r acc => some (r, acc))
    (fun _ ih k r acc =>
      let k1 := Nat.add k 1
      let shifted := fastConstShlVec w k1 lhs
      let zeros := fastZerosVec w
      match revMuxVec r w (listGetD k1 rhs.toList) shifted zeros with
      | none => none
      | some (r1, term) =>
        match revAddVec r1 w acc term with
        | none => none
        | some (r2, acc') => ih k1 r2 acc')
    rem

@[expose] noncomputable def revMulVec (r : RevAig) (w : Nat) (lhs rhs : Array UInt32) :
    Option (RevAig × Array UInt32) :=
  Bool.rec
    (let zeros := fastZerosVec w
     match revMuxVec r w (listGetD 0 rhs.toList) lhs zeros with
     | none => none
     | some (r1, acc0) => revMulGo w lhs rhs (Nat.sub w 1) 0 r1 acc0)
    (some (r, #[]))
    (Nat.beq w 0)

@[expose] noncomputable def revDivModGo (w : Nat) (nVec dVec : Array UInt32) (rem : Nat) :
    Nat → RevAig → Array UInt32 → Array UInt32 → Option (RevAig × Array UInt32 × Array UInt32) :=
  Nat.rec
    (fun _ r qVec rVec => some (r, qVec, rVec))
    (fun _ ih k r qVec rVec =>
      let rPrime := fastShiftConcatVec w rVec (listGetD (Nat.sub (Nat.sub w 1) k) nVec.toList)
      match revSubBorrow r w rPrime dVec with
      | none => none
      | some (r1, diff, borrow) =>
        match revMuxVec r1 w borrow rPrime diff with
        | none => none
        | some (r2, rNext) =>
          let qNext := fastShiftConcatVec w qVec (borrow ^^^ 1)
          ih (Nat.add k 1) r2 qNext rNext)
    rem

@[expose] noncomputable def revDivModVec (r : RevAig) (w : Nat) (nVec dVec : Array UInt32) :
    Option (RevAig × Array UInt32 × Array UInt32) :=
  let zeros := fastZerosVec w
  match revDivModGo w nVec dVec w 0 r zeros zeros with
  | none => none
  | some (r1, qRaw, rRaw) =>
    match revEqVec r1 w dVec zeros with
    | none => none
    | some (r2, dZero) =>
      match revMuxVec r2 w dZero zeros qRaw with
      | none => none
      | some (r3, qOut) =>
        match revMuxVec r3 w dZero nVec rRaw with
        | none => none
        | some (r4, rOut) => some (r4, qOut, rOut)

@[expose] noncomputable def revClzGo (w : Nat) (src : Array UInt32) (rem : Nat) :
    Nat → RevAig → Array UInt32 → Option (RevAig × Array UInt32) :=
  Nat.rec
    (fun _ r acc => some (r, acc))
    (fun _ ih k r acc =>
      let kVec := fastConstVec w (Nat.sub (Nat.sub w 1) k)
      match revMuxVec r w (listGetD k src.toList) kVec acc with
      | none => none
      | some (r1, acc') => ih (Nat.add k 1) r1 acc')
    rem

@[expose] noncomputable def revClzVec (r : RevAig) (w : Nat) (src : Array UInt32) :
    Option (RevAig × Array UInt32) :=
  revClzGo w src w 0 r (fastConstVec w w)

@[expose] noncomputable def revCpopGo (w : Nat) (src : Array UInt32) (rem : Nat) :
    Nat → RevAig → Array UInt32 → Option (RevAig × Array UInt32) :=
  Nat.rec
    (fun _ r acc => some (r, acc))
    (fun _ ih k r acc =>
      match revAddVec r w acc (fastOneBitVec w (listGetD k src.toList)) with
      | none => none
      | some (r1, acc') => ih (Nat.add k 1) r1 acc')
    rem

@[expose] noncomputable def revCpopVec (r : RevAig) (w : Nat) (src : Array UInt32) :
    Option (RevAig × Array UInt32) :=
  revCpopGo w src w 0 r (fastZerosVec w)

@[expose] noncomputable def revVarShiftGo (kind : ShiftKind) (w : Nat) (rhs : Array UInt32)
    (rem : Nat) : Nat → RevAig → Array UInt32 → Option (RevAig × Array UInt32) :=
  Nat.rec
    (fun _ r cur => some (r, cur))
    (fun _ ih p r cur =>
      let shifted := fastConstShiftKind kind w (Nat.pow 2 p) cur
      match revMuxVec r w (listGetD p rhs.toList) shifted cur with
      | none => none
      | some (r1, cur') => ih (Nat.add p 1) r1 cur')
    rem

@[expose] noncomputable def revVarShiftVec (kind : ShiftKind) (r : RevAig) (w nw : Nat)
    (lhs rhs : Array UInt32) : Option (RevAig × Array UInt32) :=
  revVarShiftGo kind w rhs nw 0 r lhs

/-! ## 3. `RevAig` ↔ `Aig` Congruence Lemmas (`<= std3`) -/

private def RevInv (r : RevAig) : Prop :=
  r.gatesRev.length = r.nGates

private def mapToAig {α : Type} (p : RevAig × α) : Aig × α :=
  (p.1.toAig, p.2)

private theorem pureVal_sim {α : Type} {r : RevAig} (hr : RevInv r) (x : α) :
    (some (r, x)).map mapToAig = some (r.toAig, x) ∧
    ∀ r' y, some (r, x) = some (r', y) → RevInv r' :=
  ⟨rfl, fun _ _ h => by injection h with h; cases h; exact hr⟩

private theorem revMkAndChecked_sim {r : RevAig} (hr : RevInv r) (a b : UInt32) :
    (revMkAndChecked r a b).map mapToAig = mkAndChecked r.toAig a b ∧
    ∀ r' o, revMkAndChecked r a b = some (r', o) → RevInv r' := by
  unfold revMkAndChecked mkAndChecked aigMkAnd RevInv at *
  rw [show r.toAig.A = r.nPi from rfl, show r.toAig.nodes.size = r.nGates by
    simp [RevAig.toAig, hr]]
  cases Nat.blt (r.nPi + 1 + r.nGates) aigerMaxM
  · simp
  · dsimp only
    by_cases h0 : (a == 0 || b == 0) = true
    · simp [h0, mapToAig, hr]
    · by_cases h1 : (a == 1) = true
      · simp [h0, h1, mapToAig, hr]
      · by_cases h2 : (b == 1) = true
        · simp [h0, h1, h2, mapToAig, hr]
        · by_cases h3 : (a == b) = true
          · simp [h0, h1, h2, h3, mapToAig, hr]
          · by_cases h4 : (a == (b ^^^ 1)) = true
            · simp [h0, h1, h2, h3, h4, mapToAig, hr]
            · by_cases h5 : a > b <;>
              (simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, Bool.false_eq_true]
               refine ⟨?_, ?_⟩
               · simp [mapToAig, RevAig.toAig, Aig.pushNode, hr]
               · intro r' _ h; injection h with h; cases h; simp [hr])

private theorem cases_sim {α : Type}
    {m1 : Option (RevAig × α)} {m2 : Option (Aig × α)}
    (h1 : m1.map mapToAig = m2 ∧ ∀ r' x, m1 = some (r', x) → RevInv r') :
    (m1 = none ∧ m2 = none) ∨
    ∃ r1 x, RevInv r1 ∧ m1 = some (r1, x) ∧ m2 = some (r1.toAig, x) := by
  cases hm1 : m1 with
  | none =>
    rw [hm1] at h1
    dsimp only [Option.map] at h1
    exact Or.inl ⟨rfl, h1.1.symm⟩
  | some p =>
    rcases p with ⟨r1, x⟩
    rw [hm1] at h1
    dsimp only [Option.map, mapToAig] at h1
    exact Or.inr ⟨r1, x, h1.2 r1 x rfl, rfl, h1.1.symm⟩

open Lean.Parser.Tactic in
local macro "sim_bind " h:term " => "
    r1:rcasesPatLo x:rcasesPatLo hr1:rcasesPatLo : tactic =>
  `(tactic| (
    rcases cases_sim $h with ⟨h_n1, h_n2⟩ | ⟨$r1, $x, $hr1, h_s1, h_s2⟩
    focus (rw [h_n1, h_n2]; exact ⟨rfl, fun _ _ hc => nomatch hc⟩)
    rw [h_s1, h_s2]; try dsimp only))

open Lean.Parser.Tactic in
local macro "sim_bind2 " h:term " => "
    r1:rcasesPatLo a:rcasesPatLo c:rcasesPatLo hr1:rcasesPatLo : tactic =>
  `(tactic| (
    rcases cases_sim $h with ⟨h_n1, h_n2⟩ | ⟨$r1, ⟨$a, $c⟩, $hr1, h_s1, h_s2⟩
    focus (rw [h_n1, h_n2]; exact ⟨rfl, fun _ _ hc => nomatch hc⟩)
    rw [h_s1, h_s2]; try dsimp only))

private theorem map_sim {α β : Type}
    {m1 : Option (RevAig × α)} {m2 : Option (Aig × α)} (f : α → β)
    (h1 : m1.map mapToAig = m2 ∧ ∀ r' x, m1 = some (r', x) → RevInv r') :
    (m1.map (fun (r', x) => (r', f x))).map mapToAig =
      m2.map (fun (g', x) => (g', f x)) ∧
    ∀ r' y, m1.map (fun (r', x) => (r', f x)) = some (r', y) → RevInv r' := by
  cases hm1 : m1 with
  | none =>
    rw [hm1] at h1
    rw [← h1.1]
    exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some p =>
    rcases p with ⟨r1, x⟩
    rw [hm1] at h1
    rw [← h1.1]
    refine ⟨rfl, ?_⟩
    intro r' y hy
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl, rfl⟩
    exact h1.2 r1 x rfl

private theorem map2_sim {α γ β : Type}
    {m1 : Option (RevAig × α × γ)} {m2 : Option (Aig × α × γ)} (f : α → γ → β)
    (h1 : m1.map mapToAig = m2 ∧ ∀ r' x, m1 = some (r', x) → RevInv r') :
    (m1.map (fun (r', a, c) => (r', f a c))).map mapToAig =
      m2.map (fun (g', a, c) => (g', f a c)) ∧
    ∀ r' y, m1.map (fun (r', a, c) => (r', f a c)) = some (r', y) → RevInv r' := by
  cases hm1 : m1 with
  | none =>
    rw [hm1] at h1
    rw [← h1.1]
    exact ⟨rfl, fun _ _ h => nomatch h⟩
  | some p =>
    rcases p with ⟨r1, a, c⟩
    rw [hm1] at h1
    rw [← h1.1]
    refine ⟨rfl, ?_⟩
    intro r' y hy
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl, rfl⟩
    exact h1.2 r1 (a, c) rfl

private theorem fastMkAndChecked_sim {r : RevAig} (hr : RevInv r) (a b : UInt32) :
    (fastMkAndChecked r a b).map mapToAig = mkAndChecked r.toAig a b ∧
    ∀ r' o, fastMkAndChecked r a b = some (r', o) → RevInv r' := by
  rw [fastMkAndChecked_eq]
  exact revMkAndChecked_sim hr a b

private theorem revMkOrChecked_sim {r : RevAig} (hr : RevInv r) (a b : UInt32) :
    (revMkOrChecked r a b).map mapToAig = mkOrChecked r.toAig a b ∧
    ∀ r' o, revMkOrChecked r a b = some (r', o) → RevInv r' := by
  unfold revMkOrChecked mkOrChecked
  have h1 := fastMkAndChecked_sim hr (a ^^^ 1) (b ^^^ 1)
  rcases hm : fastMkAndChecked r (a ^^^ 1) (b ^^^ 1) with _ | ⟨r1, n⟩ <;>
    rw [hm] at h1 <;> rw [← h1.1]
  · exact ⟨rfl, fun _ _ h => nomatch h⟩
  · exact pureVal_sim (h1.2 r1 n rfl) (n ^^^ 1)

private theorem revMkXorChecked_sim {r : RevAig} (hr : RevInv r) (a b : UInt32) :
    (revMkXorChecked r a b).map mapToAig = mkXorChecked r.toAig a b ∧
    ∀ r' o, revMkXorChecked r a b = some (r', o) → RevInv r' := by
  unfold revMkXorChecked mkXorChecked
  sim_bind fastMkAndChecked_sim hr a b => r1 p1 hr1
  sim_bind fastMkAndChecked_sim hr1 (a ^^^ 1) (b ^^^ 1) => r2 p2 hr2
  exact fastMkAndChecked_sim hr2 (p1 ^^^ 1) (p2 ^^^ 1)

private theorem revMkBeqChecked_sim {r : RevAig} (hr : RevInv r) (a b : UInt32) :
    (revMkBeqChecked r a b).map mapToAig = mkBeqChecked r.toAig a b ∧
    ∀ r' o, revMkBeqChecked r a b = some (r', o) → RevInv r' := by
  unfold revMkBeqChecked mkBeqChecked
  sim_bind revMkXorChecked_sim hr a b => r1 x hr1
  exact pureVal_sim hr1 (x ^^^ 1)

private theorem revMkIteChecked_sim {r : RevAig} (hr : RevInv r) (c t f : UInt32) :
    (revMkIteChecked r c t f).map mapToAig = mkIteChecked r.toAig c t f ∧
    ∀ r' o, revMkIteChecked r c t f = some (r', o) → RevInv r' := by
  unfold revMkIteChecked mkIteChecked
  sim_bind fastMkAndChecked_sim hr c t => r1 p1 hr1
  sim_bind fastMkAndChecked_sim hr1 (c ^^^ 1) f => r2 p2 hr2
  exact revMkOrChecked_sim hr2 p1 p2

private theorem revZipWithGo_sim
    {stepR : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)}
    {stepG : Aig → UInt32 → UInt32 → Option (Aig × UInt32)}
    (hstep : ∀ {r : RevAig}, RevInv r → ∀ a b,
      (stepR r a b).map mapToAig = stepG r.toAig a b ∧
      ∀ r' o, stepR r a b = some (r', o) → RevInv r')
    (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r : RevAig}, RevInv r → ∀ (acc : Array UInt32),
      (revZipWithGo stepR lhs rhs rem idx r acc).map mapToAig =
        blastZipWithGo stepG lhs rhs rem idx r.toAig acc ∧
      ∀ r' o, revZipWithGo stepR lhs rhs rem idx r acc = some (r', o) → RevInv r'
  | 0, _, _, hr, _ => pureVal_sim hr _
  | rem + 1, idx, _, hr, acc => by
    unfold revZipWithGo blastZipWithGo
    sim_bind hstep hr (lhs.getD idx 0) (rhs.getD idx 0) => r1 bit hr1
    exact revZipWithGo_sim hstep lhs rhs rem (idx + 1) hr1 (acc.push bit)

private theorem fastZipWithGo_eq_rev
    (step : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32))
    (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) (r : RevAig) (acc : Array UInt32),
      fastZipWithGo step rem (lhs.toList.drop idx) (rhs.toList.drop idx) r
        acc.toList.reverse =
      revZipWithGo step lhs rhs rem idx r acc
  | 0, idx, r, acc => fastZipWithGo_zero step _ _ r acc
  | rem + 1, idx, r, acc => by
    rw [fastZipWithGo_succ, revZipWithGo, array_getD_eq_hd0_drop lhs idx,
      array_getD_eq_hd0_drop rhs idx]
    cases step r (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => rfl
    | some p =>
      rcases p with ⟨r1, bit⟩
      dsimp only
      rw [drop_succ_tl lhs.toList idx, drop_succ_tl rhs.toList idx]
      have hpush : bit :: acc.toList.reverse = (acc.push bit).toList.reverse := by
        simp [Array.toList_push]
      rw [hpush]
      exact fastZipWithGo_eq_rev step lhs rhs rem (idx + 1) r1 (acc.push bit)

private theorem revAndVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (lhs rhs : Array UInt32) :
    (revAndVec r w lhs rhs).map mapToAig = blastAndVec r.toAig w lhs rhs ∧
    ∀ r' o, revAndVec r w lhs rhs = some (r', o) → RevInv r' := by
  have heq : revAndVec r w lhs rhs = revZipWithGo fastMkAndChecked lhs rhs w 0 r #[] :=
    fastZipWithGo_eq_rev fastMkAndChecked lhs rhs w 0 r #[]
  rw [heq]
  exact revZipWithGo_sim fastMkAndChecked_sim lhs rhs w 0 hr #[]

private theorem revOrVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (lhs rhs : Array UInt32) :
    (revOrVec r w lhs rhs).map mapToAig = blastOrVec r.toAig w lhs rhs ∧
    ∀ r' o, revOrVec r w lhs rhs = some (r', o) → RevInv r' := by
  have heq : revOrVec r w lhs rhs = revZipWithGo revMkOrChecked lhs rhs w 0 r #[] :=
    fastZipWithGo_eq_rev revMkOrChecked lhs rhs w 0 r #[]
  rw [heq]
  exact revZipWithGo_sim revMkOrChecked_sim lhs rhs w 0 hr #[]

private theorem revXorVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (lhs rhs : Array UInt32) :
    (revXorVec r w lhs rhs).map mapToAig = blastXorVec r.toAig w lhs rhs ∧
    ∀ r' o, revXorVec r w lhs rhs = some (r', o) → RevInv r' := by
  have heq : revXorVec r w lhs rhs = revZipWithGo revMkXorChecked lhs rhs w 0 r #[] :=
    fastZipWithGo_eq_rev revMkXorChecked lhs rhs w 0 r #[]
  rw [heq]
  exact revZipWithGo_sim revMkXorChecked_sim lhs rhs w 0 hr #[]

private theorem revMuxVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (cond : UInt32)
    (tVec fVec : Array UInt32) :
    (revMuxVec r w cond tVec fVec).map mapToAig = blastMuxVec r.toAig w cond tVec fVec ∧
    ∀ r' o, revMuxVec r w cond tVec fVec = some (r', o) → RevInv r' := by
  have heq : revMuxVec r w cond tVec fVec =
      revZipWithGo (fun rCur t f => revMkIteChecked rCur cond t f) tVec fVec w 0 r #[] :=
    fastZipWithGo_eq_rev _ tVec fVec w 0 r #[]
  rw [heq]
  exact revZipWithGo_sim (fun hr' t f => revMkIteChecked_sim hr' cond t f) tVec fVec w 0 hr #[]

private theorem revEqGo_sim (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r : RevAig}, RevInv r → ∀ (acc : UInt32),
      (revEqGo lhs rhs rem idx r acc).map mapToAig = blastEqGo lhs rhs rem idx r.toAig acc ∧
      ∀ r' o, revEqGo lhs rhs rem idx r acc = some (r', o) → RevInv r'
  | 0, _, _, hr, _ => pureVal_sim hr _
  | rem + 1, idx, _, hr, acc => by
    unfold revEqGo blastEqGo
    sim_bind revMkBeqChecked_sim hr (lhs.getD idx 0) (rhs.getD idx 0) => r1 eqBit hr1
    sim_bind fastMkAndChecked_sim hr1 acc eqBit => r2 acc' hr2
    exact revEqGo_sim lhs rhs rem (idx + 1) hr2 acc'

private theorem fastEqGo_eq_rev (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) (r : RevAig) (acc : UInt32),
      fastEqGo revMkBeqChecked fastMkAndChecked rem
        (lhs.toList.drop idx) (rhs.toList.drop idx) r acc =
      revEqGo lhs rhs rem idx r acc
  | 0, _, _, _ => rfl
  | rem + 1, idx, r, acc => by
    rw [fastEqGo_succ, revEqGo, array_getD_eq_hd0_drop lhs idx, array_getD_eq_hd0_drop rhs idx]
    cases revMkBeqChecked r (lhs.getD idx 0) (rhs.getD idx 0) with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨r1, eqBit⟩
      dsimp only
      cases fastMkAndChecked r1 acc eqBit with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨r2, acc'⟩
        rw [drop_succ_tl lhs.toList idx, drop_succ_tl rhs.toList idx]
        exact fastEqGo_eq_rev lhs rhs rem (idx + 1) r2 acc'

private theorem revEqVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (lhs rhs : Array UInt32) :
    (revEqVec r w lhs rhs).map mapToAig = blastEqVec r.toAig w lhs rhs ∧
    ∀ r' o, revEqVec r w lhs rhs = some (r', o) → RevInv r' := by
  have heq : revEqVec r w lhs rhs = revEqGo lhs rhs w 0 r 1 :=
    fastEqGo_eq_rev lhs rhs w 0 r 1
  rw [heq]
  exact revEqGo_sim lhs rhs w 0 hr 1

private theorem revFullAdder_sim {r : RevAig} (hr : RevInv r) (a b cin : UInt32) :
    (revFullAdder r a b cin).map mapToAig = blastFullAdder r.toAig a b cin ∧
    ∀ r' o, revFullAdder r a b cin = some (r', o) → RevInv r' := by
  unfold revFullAdder blastFullAdder
  sim_bind revMkXorChecked_sim hr a b => r1 axb hr1
  sim_bind revMkXorChecked_sim hr1 axb cin => r2 sumBit hr2
  sim_bind fastMkAndChecked_sim hr2 a b => r3 ab hr3
  sim_bind fastMkAndChecked_sim hr3 axb cin => r4 axbCin hr4
  sim_bind revMkOrChecked_sim hr4 ab axbCin => r5 cout hr5
  exact pureVal_sim hr5 (sumBit, cout)

private theorem revAddCarryGo_sim (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) {r : RevAig}, RevInv r → ∀ (carry : UInt32) (acc : Array UInt32),
      (revAddCarryGo lhs rhs rem idx r carry acc).map mapToAig =
        blastAddCarryGo lhs rhs rem idx r.toAig carry acc ∧
      ∀ r' o, revAddCarryGo lhs rhs rem idx r carry acc = some (r', o) → RevInv r'
  | 0, _, _, hr, _, _ => pureVal_sim hr _
  | rem + 1, idx, _, hr, carry, acc => by
    unfold revAddCarryGo blastAddCarryGo
    sim_bind2 revFullAdder_sim hr (lhs.getD idx 0) (rhs.getD idx 0) carry => r1 sBit cout hr1
    exact revAddCarryGo_sim lhs rhs rem (idx + 1) hr1 cout (acc.push sBit)

private theorem fastAddCarryGo_eq_rev (lhs rhs : Array UInt32) :
    ∀ (rem idx : Nat) (r : RevAig) (carry : UInt32) (acc : Array UInt32),
      fastAddCarryGo revFullAdder rem (lhs.toList.drop idx) (rhs.toList.drop idx) r carry
        acc.toList.reverse =
      revAddCarryGo lhs rhs rem idx r carry acc
  | 0, idx, r, carry, acc => fastAddCarryGo_zero revFullAdder _ _ r carry acc
  | rem + 1, idx, r, carry, acc => by
    rw [fastAddCarryGo_succ, revAddCarryGo, array_getD_eq_hd0_drop lhs idx,
      array_getD_eq_hd0_drop rhs idx]
    cases revFullAdder r (lhs.getD idx 0) (rhs.getD idx 0) carry with
    | none => rfl
    | some p =>
      rcases p with ⟨r1, sBit, cout⟩
      dsimp only
      rw [drop_succ_tl lhs.toList idx, drop_succ_tl rhs.toList idx]
      have hpush : sBit :: acc.toList.reverse = (acc.push sBit).toList.reverse := by
        simp [Array.toList_push]
      rw [hpush]
      exact fastAddCarryGo_eq_rev lhs rhs rem (idx + 1) r1 cout (acc.push sBit)

private theorem revAddVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (lhs rhs : Array UInt32) :
    (revAddVec r w lhs rhs).map mapToAig = blastAddVec r.toAig w lhs rhs ∧
    ∀ r' o, revAddVec r w lhs rhs = some (r', o) → RevInv r' := by
  unfold revAddVec blastAddVec
  have heq : fastAddCarryGo revFullAdder w lhs.toList rhs.toList r 0 [] =
      revAddCarryGo lhs rhs w 0 r 0 #[] :=
    fastAddCarryGo_eq_rev lhs rhs w 0 r 0 #[]
  rw [heq]
  sim_bind2 revAddCarryGo_sim lhs rhs w 0 hr 0 #[] => r1 sumVec cout hr1
  exact pureVal_sim hr1 sumVec

private theorem revSubBorrow_sim {r : RevAig} (hr : RevInv r) (w : Nat) (lhs rhs : Array UInt32) :
    (revSubBorrow r w lhs rhs).map mapToAig = blastSubBorrow r.toAig w lhs rhs ∧
    ∀ r' o, revSubBorrow r w lhs rhs = some (r', o) → RevInv r' := by
  unfold revSubBorrow blastSubBorrow
  rw [fastNotVec_eq]
  have heq : fastAddCarryGo revFullAdder w lhs.toList (blastNotVec w rhs).toList r 1 [] =
      revAddCarryGo lhs (blastNotVec w rhs) w 0 r 1 #[] :=
    fastAddCarryGo_eq_rev lhs (blastNotVec w rhs) w 0 r 1 #[]
  rw [heq]
  sim_bind2 revAddCarryGo_sim lhs (blastNotVec w rhs) w 0 hr 1 #[] => r1 diffVec cout hr1
  exact pureVal_sim hr1 (diffVec, cout ^^^ 1)

private theorem revUltVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (lhs rhs : Array UInt32) :
    (revUltVec r w lhs rhs).map mapToAig = blastUltVec r.toAig w lhs rhs ∧
    ∀ r' o, revUltVec r w lhs rhs = some (r', o) → RevInv r' := by
  unfold revUltVec blastUltVec
  sim_bind2 revSubBorrow_sim hr w lhs rhs => r1 diff ultLit hr1
  exact pureVal_sim hr1 ultLit

private theorem revMulGo_succ (w : Nat) (lhs rhs : Array UInt32) (rem k : Nat)
    (r : RevAig) (acc : Array UInt32) :
    revMulGo w lhs rhs (rem + 1) k r acc =
      match revMuxVec r w (listGetD (k + 1) rhs.toList)
          (fastConstShlVec w (k + 1) lhs) (fastZerosVec w) with
      | none => none
      | some (r1, term) =>
        match revAddVec r1 w acc term with
        | none => none
        | some (r2, acc') => revMulGo w lhs rhs rem (k + 1) r2 acc' := rfl

private theorem revMulGo_sim (w : Nat) (lhs rhs : Array UInt32) :
    ∀ (rem k : Nat) {r : RevAig}, RevInv r → ∀ (acc : Array UInt32),
      (revMulGo w lhs rhs rem k r acc).map mapToAig = blastMulGo w lhs rhs rem k r.toAig acc ∧
      ∀ r' o, revMulGo w lhs rhs rem k r acc = some (r', o) → RevInv r'
  | 0, _, _, hr, _ => pureVal_sim hr _
  | rem + 1, k, _, hr, acc => by
    rw [revMulGo_succ, listGetD_eq, fastConstShlVec_eq, fastZerosVec_eq]
    unfold blastMulGo
    dsimp only
    sim_bind revMuxVec_sim hr w (rhs.getD (k + 1) 0) (constShlVec w (k + 1) lhs)
      (blastConstVec w 0#w) => r1 term hr1
    sim_bind revAddVec_sim hr1 w acc term => r2 acc' hr2
    exact revMulGo_sim w lhs rhs rem (k + 1) hr2 acc'

private theorem revMulVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (lhs rhs : Array UInt32) :
    (revMulVec r w lhs rhs).map mapToAig = blastMulVec r.toAig w lhs rhs ∧
    ∀ r' o, revMulVec r w lhs rhs = some (r', o) → RevInv r' := by
  unfold revMulVec blastMulVec
  have hbeq : (w == 0) = Nat.beq w 0 := rfl
  have hsub : Nat.sub w 1 = w - 1 := rfl
  rw [hbeq, hsub, fastZerosVec_eq, listGetD_eq]
  cases Nat.beq w 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    sim_bind revMuxVec_sim hr w (rhs.getD 0 0) lhs (blastConstVec w 0#w) => r1 acc0 hr1
    exact revMulGo_sim w lhs rhs (w - 1) 0 hr1 acc0
  · exact pureVal_sim hr #[]

private theorem revDivModGo_succ (w : Nat) (nVec dVec : Array UInt32) (rem k : Nat)
    (r : RevAig) (qVec rVec : Array UInt32) :
    revDivModGo w nVec dVec (rem + 1) k r qVec rVec =
      let rPrime := fastShiftConcatVec w rVec (listGetD (w - 1 - k) nVec.toList)
      match revSubBorrow r w rPrime dVec with
      | none => none
      | some (r1, diff, borrow) =>
        match revMuxVec r1 w borrow rPrime diff with
        | none => none
        | some (r2, rNext) =>
          revDivModGo w nVec dVec rem (k + 1) r2
            (fastShiftConcatVec w qVec (borrow ^^^ 1)) rNext := rfl

private theorem revDivModGo_sim (w : Nat) (nVec dVec : Array UInt32) :
    ∀ (rem k : Nat) {r : RevAig}, RevInv r → ∀ (qVec rVec : Array UInt32),
      (revDivModGo w nVec dVec rem k r qVec rVec).map mapToAig =
        blastDivModGo w nVec dVec rem k r.toAig qVec rVec ∧
      ∀ r' o, revDivModGo w nVec dVec rem k r qVec rVec = some (r', o) → RevInv r'
  | 0, _, _, hr, _, _ => pureVal_sim hr _
  | rem + 1, k, _, hr, qVec, rVec => by
    rw [revDivModGo_succ, listGetD_eq, fastShiftConcatVec_eq]
    unfold blastDivModGo
    dsimp only
    sim_bind2 revSubBorrow_sim hr w (shiftConcatVec w rVec (nVec.getD (w - 1 - k) 0)) dVec =>
      r1 diff borrow hr1
    sim_bind revMuxVec_sim hr1 w borrow (shiftConcatVec w rVec (nVec.getD (w - 1 - k) 0)) diff =>
      r2 rNext hr2
    rw [fastShiftConcatVec_eq]
    exact revDivModGo_sim w nVec dVec rem (k + 1) hr2
      (shiftConcatVec w qVec (borrow ^^^ 1)) rNext

private theorem revDivModVec_sim {r : RevAig} (hr : RevInv r) (w : Nat)
    (nVec dVec : Array UInt32) :
    (revDivModVec r w nVec dVec).map mapToAig = blastDivModVec r.toAig w nVec dVec ∧
    ∀ r' o, revDivModVec r w nVec dVec = some (r', o) → RevInv r' := by
  unfold revDivModVec blastDivModVec
  dsimp only
  rw [fastZerosVec_eq]
  sim_bind2 revDivModGo_sim w nVec dVec w 0 hr (blastConstVec w 0#w) (blastConstVec w 0#w) =>
    r1 qRaw rRaw hr1
  sim_bind revEqVec_sim hr1 w dVec (blastConstVec w 0#w) => r2 dZero hr2
  sim_bind revMuxVec_sim hr2 w dZero (blastConstVec w 0#w) qRaw => r3 qOut hr3
  sim_bind revMuxVec_sim hr3 w dZero nVec rRaw => r4 rOut hr4
  exact pureVal_sim hr4 (qOut, rOut)

private theorem revClzGo_succ (w : Nat) (src : Array UInt32) (rem k : Nat)
    (r : RevAig) (acc : Array UInt32) :
    revClzGo w src (rem + 1) k r acc =
      match revMuxVec r w (listGetD k src.toList) (fastConstVec w (w - 1 - k)) acc with
      | none => none
      | some (r1, acc') => revClzGo w src rem (k + 1) r1 acc' := rfl

private theorem revClzGo_sim (w : Nat) (src : Array UInt32) :
    ∀ (rem k : Nat) {r : RevAig}, RevInv r → ∀ (acc : Array UInt32),
      (revClzGo w src rem k r acc).map mapToAig = blastClzGo w src rem k r.toAig acc ∧
      ∀ r' o, revClzGo w src rem k r acc = some (r', o) → RevInv r'
  | 0, _, _, hr, _ => pureVal_sim hr _
  | rem + 1, k, _, hr, acc => by
    rw [revClzGo_succ, listGetD_eq, fastConstVec_eq]
    unfold blastClzGo
    dsimp only
    sim_bind revMuxVec_sim hr w (src.getD k 0)
      (blastConstVec w (BitVec.ofNat w (w - 1 - k))) acc => r1 acc' hr1
    exact revClzGo_sim w src rem (k + 1) hr1 acc'

private theorem revClzVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (src : Array UInt32) :
    (revClzVec r w src).map mapToAig = blastClzVec r.toAig w src ∧
    ∀ r' o, revClzVec r w src = some (r', o) → RevInv r' := by
  unfold revClzVec blastClzVec
  rw [fastConstVec_eq]
  exact revClzGo_sim w src w 0 hr (blastConstVec w (BitVec.ofNat w w))

private theorem revCpopGo_succ (w : Nat) (src : Array UInt32) (rem k : Nat)
    (r : RevAig) (acc : Array UInt32) :
    revCpopGo w src (rem + 1) k r acc =
      match revAddVec r w acc (fastOneBitVec w (listGetD k src.toList)) with
      | none => none
      | some (r1, acc') => revCpopGo w src rem (k + 1) r1 acc' := rfl

private theorem revCpopGo_sim (w : Nat) (src : Array UInt32) :
    ∀ (rem k : Nat) {r : RevAig}, RevInv r → ∀ (acc : Array UInt32),
      (revCpopGo w src rem k r acc).map mapToAig = blastCpopGo w src rem k r.toAig acc ∧
      ∀ r' o, revCpopGo w src rem k r acc = some (r', o) → RevInv r'
  | 0, _, _, hr, _ => pureVal_sim hr _
  | rem + 1, k, _, hr, acc => by
    rw [revCpopGo_succ, listGetD_eq, fastOneBitVec_eq]
    unfold blastCpopGo
    sim_bind revAddVec_sim hr w acc (oneBitVec w (src.getD k 0)) => r1 acc' hr1
    exact revCpopGo_sim w src rem (k + 1) hr1 acc'

private theorem revCpopVec_sim {r : RevAig} (hr : RevInv r) (w : Nat) (src : Array UInt32) :
    (revCpopVec r w src).map mapToAig = blastCpopVec r.toAig w src ∧
    ∀ r' o, revCpopVec r w src = some (r', o) → RevInv r' := by
  unfold revCpopVec blastCpopVec
  rw [fastZerosVec_eq]
  exact revCpopGo_sim w src w 0 hr (blastConstVec w 0#w)

private theorem revVarShiftGo_succ (kind : ShiftKind) (w : Nat) (rhs : Array UInt32)
    (rem p : Nat) (r : RevAig) (cur : Array UInt32) :
    revVarShiftGo kind w rhs (rem + 1) p r cur =
      match revMuxVec r w (listGetD p rhs.toList)
          (fastConstShiftKind kind w (2 ^ p) cur) cur with
      | none => none
      | some (r1, cur') => revVarShiftGo kind w rhs rem (p + 1) r1 cur' := rfl

private theorem revVarShiftGo_sim (kind : ShiftKind) (w : Nat) (rhs : Array UInt32) :
    ∀ (rem p : Nat) {r : RevAig}, RevInv r → ∀ (cur : Array UInt32),
      (revVarShiftGo kind w rhs rem p r cur).map mapToAig =
        blastVarShiftGo kind w rhs rem p r.toAig cur ∧
      ∀ r' o, revVarShiftGo kind w rhs rem p r cur = some (r', o) → RevInv r'
  | 0, _, _, hr, _ => pureVal_sim hr _
  | rem + 1, p, _, hr, cur => by
    rw [revVarShiftGo_succ, listGetD_eq, fastConstShiftKind_eq]
    unfold blastVarShiftGo
    dsimp only
    sim_bind revMuxVec_sim hr w (rhs.getD p 0) (constShiftKind kind w (2 ^ p) cur) cur =>
      r1 cur' hr1
    exact revVarShiftGo_sim kind w rhs rem (p + 1) hr1 cur'

private theorem revVarShiftVec_sim (kind : ShiftKind) {r : RevAig} (hr : RevInv r)
    (w nw : Nat) (lhs rhs : Array UInt32) :
    (revVarShiftVec kind r w nw lhs rhs).map mapToAig =
      blastVarShiftVec kind r.toAig w nw lhs rhs ∧
    ∀ r' o, revVarShiftVec kind r w nw lhs rhs = some (r', o) → RevInv r' :=
  revVarShiftGo_sim kind w rhs nw 0 hr lhs

/-! ## 4. `RevAig` + Strict-Spine `BinTree` 32-Opcode Node Bitblaster -/

@[expose] noncomputable def revBlastBvBin (r : RevAig) (bnodes : BinTree BlastNode) (w a b : Nat)
    (bop : BVBinOp) : Option (RevAig × BlastNode) :=
  match fastGet? bnodes a, fastGet? bnodes b with
  | some (.bv lw lhs), some (.bv rw rhs) =>
    match Nat.beq lw w && Nat.beq rw w with
    | true =>
      match bop with
      | .and => (revAndVec r w lhs rhs).map fun (r1, o) => (r1, .bv w o)
      | .or => (revOrVec r w lhs rhs).map fun (r1, o) => (r1, .bv w o)
      | .xor => (revXorVec r w lhs rhs).map fun (r1, o) => (r1, .bv w o)
      | .add => (revAddVec r w lhs rhs).map fun (r1, o) => (r1, .bv w o)
      | .mul => (revMulVec r w lhs rhs).map fun (r1, o) => (r1, .bv w o)
      | .udiv => (revDivModVec r w lhs rhs).map fun (r1, q, _) => (r1, .bv w q)
      | .umod => (revDivModVec r w lhs rhs).map fun (r1, _, rm) => (r1, .bv w rm)
    | false => none
  | _, _ => none

@[expose] noncomputable def revBlastBvUn (r : RevAig) (bnodes : BinTree BlastNode) (w a : Nat)
    (uop : BVUnOp) : Option (RevAig × BlastNode) :=
  match fastGet? bnodes a with
  | some (.bv ew src) =>
    match Nat.beq ew w with
    | true =>
      match uop with
      | .not => some (r, .bv w (fastNotVec w src))
      | .rotateLeft n => some (r, .bv w (blastRotLVec w n src))
      | .rotateRight n => some (r, .bv w (blastRotRVec w n src))
      | .arithShiftRightConst n => some (r, .bv w (fastConstAshrVec w n src))
      | .reverse => some (r, .bv w (fastReverseVec w src))
      | .clz => (revClzVec r w src).map fun (r1, o) => (r1, .bv w o)
      | .cpop => (revCpopVec r w src).map fun (r1, o) => (r1, .bv w o)
    | false => none
  | _ => none

@[expose] noncomputable def revBlastGateNode (r : RevAig) (bnodes : BinTree BlastNode)
    (w a b : Nat) (gt : Gate) : Option (RevAig × BlastNode) :=
  match Nat.beq w 1 with
  | true =>
    match (fastGet? bnodes a).bind BlastNode.boolLit?,
          (fastGet? bnodes b).bind BlastNode.boolLit? with
    | some la, some lb =>
      let res := match gt with
        | .and => fastMkAndChecked r la lb
        | .xor => revMkXorChecked r la lb
        | .beq => revMkBeqChecked r la lb
        | .or => revMkOrChecked r la lb
      res.map fun (r1, o) => (r1, .bool o)
    | _, _ => none
  | false => none

@[expose] noncomputable def revBlastDecodeNode (r : RevAig) (bvars : BinTree VarAlloc)
    (cwords : BinTree Nat) (bnodes : BinTree BlastNode) (op w a b c : Nat) :
    Option (RevAig × BlastNode) :=
  match Nat.blt op 16 with
  | true =>
    match Nat.blt op 8 with
    | true =>
      match Nat.blt op 4 with
      | true =>
        match Nat.blt op 2 with
        | true =>
          match Nat.beq op 0 with
          | true =>
            match fastGet? bvars a with
            | some va =>
              match Nat.beq va.width w with
              | true => some (r, .bv w (fastVarVec va))
              | false => none
            | none => none
          | false =>
            let nw := (w + 31) / 32
            match fastReadConstAux cwords a nw 0 with
            | some val => some (r, .bv w (fastConstVec w val))
            | none => none
        | false =>
          match Nat.beq op 2 with
          | true =>
            match fastGet? bnodes b with
            | some (.bv _ src) => some (r, .bv w (fastExtractVec a w src))
            | _ => none
          | false => revBlastBvBin r bnodes w a b .and
      | false =>
        match Nat.blt op 6 with
        | true =>
          match Nat.beq op 4 with
          | true => revBlastBvBin r bnodes w a b .or
          | false => revBlastBvBin r bnodes w a b .xor
        | false =>
          match Nat.beq op 6 with
          | true => revBlastBvBin r bnodes w a b .add
          | false => revBlastBvBin r bnodes w a b .mul
    | false =>
      match Nat.blt op 12 with
      | true =>
        match Nat.blt op 10 with
        | true =>
          match Nat.beq op 8 with
          | true => revBlastBvBin r bnodes w a b .udiv
          | false => revBlastBvBin r bnodes w a b .umod
        | false =>
          match Nat.beq op 10 with
          | true => revBlastBvUn r bnodes w a .not
          | false => revBlastBvUn r bnodes w a (.rotateLeft b)
      | false =>
        match Nat.blt op 14 with
        | true =>
          match Nat.beq op 12 with
          | true => revBlastBvUn r bnodes w a (.rotateRight b)
          | false => revBlastBvUn r bnodes w a (.arithShiftRightConst b)
        | false =>
          match Nat.beq op 14 with
          | true => revBlastBvUn r bnodes w a .reverse
          | false => revBlastBvUn r bnodes w a .clz
  | false =>
    match Nat.blt op 24 with
    | true =>
      match Nat.blt op 20 with
      | true =>
        match Nat.blt op 18 with
        | true =>
          match Nat.beq op 16 with
          | true => revBlastBvUn r bnodes w a .cpop
          | false =>
            match fastGet? bnodes a, fastGet? bnodes b with
            | some (.bv lw lhs), some (.bv rw rhs) =>
              match Nat.beq w (lw + rw) with
              | true => some (r, .bv (lw + rw) (fastAppendVec lw rw lhs rhs))
              | false => none
            | _, _ => none
        | false =>
          match Nat.beq op 18 with
          | true =>
            match fastGet? bnodes a with
            | some (.bv ew src) =>
              match Nat.beq w (ew * b) with
              | true => some (r, .bv (ew * b) (blastReplicateVec ew b src))
              | false => none
            | _ => none
          | false =>
            match fastGet? bnodes a, fastGet? bnodes b with
            | some (.bv lw lhs), some (.bv rw rhs) =>
              match Nat.beq lw w with
              | true =>
                (revVarShiftVec .shl r w rw lhs rhs).map fun (r1, o) => (r1, .bv w o)
              | false => none
            | _, _ => none
      | false =>
        match Nat.blt op 22 with
        | true =>
          match Nat.beq op 20 with
          | true =>
            match fastGet? bnodes a, fastGet? bnodes b with
            | some (.bv lw lhs), some (.bv rw rhs) =>
              match Nat.beq lw w with
              | true =>
                (revVarShiftVec .ushr r w rw lhs rhs).map fun (r1, o) => (r1, .bv w o)
              | false => none
            | _, _ => none
          | false =>
            match fastGet? bnodes a, fastGet? bnodes b with
            | some (.bv lw lhs), some (.bv rw rhs) =>
              match Nat.beq lw w with
              | true =>
                (revVarShiftVec .ashr r w rw lhs rhs).map fun (r1, o) => (r1, .bv w o)
              | false => none
            | _, _ => none
        | false =>
          match Nat.beq op 22 with
          | true =>
            match Nat.beq w 1 with
            | true =>
              match fastGet? bnodes a, fastGet? bnodes b with
              | some (.bv lw lhs), some (.bv rw rhs) =>
                match Nat.beq rw lw with
                | true =>
                  (revEqVec r lw lhs rhs).map fun (r1, eqLit) =>
                    (r1, .boolEq lw eqLit lhs rhs)
                | false => none
              | _, _ => none
            | false => none
          | false =>
            match Nat.beq w 1 with
            | true =>
              match fastGet? bnodes a, fastGet? bnodes b with
              | some (.bv lw lhs), some (.bv rw rhs) =>
                match Nat.beq rw lw with
                | true =>
                  (revUltVec r lw lhs rhs).map fun (r1, ultLit) => (r1, .bool ultLit)
                | false => none
              | _, _ => none
            | false => none
    | false =>
      match Nat.blt op 28 with
      | true =>
        match Nat.blt op 26 with
        | true =>
          match Nat.beq op 24 with
          | true =>
            match Nat.beq w 1 with
            | true =>
              match fastGet? bnodes a with
              | some (.bv ew src) =>
                let lit := Bool.rec 0 (listGetD b src.toList) (Nat.blt b ew)
                some (r, .bool lit)
              | _ => none
            | false => none
          | false =>
            match Nat.beq w 1 && Nat.blt a 2 with
            | true => some (r, .bool (if Nat.beq a 1 then 1 else 0))
            | false => none
        | false =>
          match Nat.beq op 26 with
          | true =>
            match Nat.beq w 1 with
            | true =>
              match fastGet? bnodes a with
              | some (.boolEq ew eqLit lhs rhs) =>
                some (r, .boolNeq ew (eqLit ^^^ 1) lhs rhs)
              | some bn =>
                match bn.boolLit? with
                | some lit => some (r, .bool (lit ^^^ 1))
                | none => none
              | none => none
            | false => none
          | false => revBlastGateNode r bnodes w a b .and
      | false =>
        match Nat.blt op 32 with
        | true =>
          match Nat.blt op 30 with
          | true =>
            match Nat.beq op 28 with
            | true => revBlastGateNode r bnodes w a b .xor
            | false => revBlastGateNode r bnodes w a b .beq
          | false =>
            match Nat.beq op 30 with
            | true => revBlastGateNode r bnodes w a b .or
            | false =>
              match Nat.beq w 1 with
              | true =>
                match (fastGet? bnodes a).bind BlastNode.boolLit?,
                      (fastGet? bnodes b).bind BlastNode.boolLit?,
                      (fastGet? bnodes c).bind BlastNode.boolLit? with
                | some ld, some ll, some lr =>
                  (revMkIteChecked r ld ll lr).map fun (r1, o) => (r1, .bool o)
                | _, _, _ => none
              | false => none
        | false => none

@[expose] noncomputable def revBlastVars (n : Nat) :
    Nat → Nat → BinTree VarAlloc → List VarAlloc → List Nat →
    Option (BinTree VarAlloc × List VarAlloc × Nat × List Nat) :=
  Nat.rec
    (fun _ curAtom tree acc ws =>
      match Nat.blt curAtom aigerMaxM with
      | true => some (tree, listRevAcc acc [], Nat.sub curAtom 1, ws)
      | false => none)
    (fun _ ih idx curAtom tree acc ws =>
      match ws with
      | bvIdx :: width :: rest =>
        match isU32 bvIdx && isU32 width && isU32 idx with
        | true =>
          let va : VarAlloc := ⟨bvIdx, width, curAtom⟩
          radixForce (fastInsert tree idx va) fun tree' =>
            ih (Nat.add idx 1) (Nat.add curAtom width) tree' (va :: acc) rest
        | false => none
      | _ => none)
    n

@[expose] noncomputable def revParseCwords (n : Nat) :
    Nat → BinTree Nat → List Nat → Option (BinTree Nat × List Nat) :=
  Nat.rec
    (fun _ acc ws => some (acc, ws))
    (fun _ ih idx acc ws =>
      match ws with
      | cw :: rest =>
        match isU32 cw with
        | true =>
          radixForce (fastInsert acc idx cw) fun acc' =>
            ih (Nat.add idx 1) acc' rest
        | false => none
      | _ => none)
    n

@[expose] noncomputable def revBlastNodes (bvars : BinTree VarAlloc) (cwords : BinTree Nat)
    (n : Nat) :
    Nat → RevAig → BinTree BlastNode → List Nat →
    Option (RevAig × BinTree BlastNode × List Nat) :=
  Nat.rec
    (fun _ r bnodes ws => some (r, bnodes, ws))
    (fun _ ih idx r bnodes ws =>
      match ws with
      | op :: w :: a :: b :: c :: rest =>
        match isU32 op && isU32 w && isU32 a && isU32 b && isU32 c && isU32 idx with
        | true =>
          match revBlastDecodeNode r bvars cwords bnodes op w a b c with
          | some (r1, bn) =>
            revAigForce r1 fun r1' =>
              blastNodeForce bn fun bn' =>
                radixForce (fastInsert bnodes idx bn') fun bnodes' =>
                  ih (Nat.add idx 1) r1' bnodes' rest
          | none => none
        | false => none
      | _ => none)
    n

structure RevCompiledMiter where
  r : RevAig
  lhsLits : List UInt32
  rhsLits : List UInt32

@[expose] def revFinishMiterRoot (r : RevAig) (bn : BlastNode) : Option RevCompiledMiter :=
  match bn with
  | .boolNeq w lit lhs rhs =>
    if Nat.blt 0 w && Nat.blt w (cecMaxOut + 1) then
      some { r := r, lhsLits := lhs.toList, rhsLits := rhs.toList }
    else
      some { r := r, lhsLits := [lit], rhsLits := [0] }
  | _ =>
    match bn.boolLit? with
    | some lit => some { r := r, lhsLits := [lit], rhsLits := [0] }
    | none => none

@[expose] noncomputable def revBlastWordsToMiter : List Nat → Option RevCompiledMiter
  | magic :: ver :: nVars :: nNodes :: nCwords :: root :: r0 :: r1 :: rest =>
    match isU32 magic && isU32 ver && isU32 nVars && isU32 nNodes &&
          isU32 nCwords && isU32 root && isU32 r0 && isU32 r1 &&
          Nat.beq magic BVProg.bvpMagic && Nat.beq ver BVProg.bvpVersion &&
          Nat.blt 0 nNodes && Nat.blt root nNodes with
    | true =>
      match revBlastVars nVars 0 1 .empty [] rest with
      | some (bvars, _vs, nPi, rest1) =>
        match revParseCwords nCwords 0 .empty rest1 with
        | some (cwords, rest2) =>
          match revBlastNodes bvars cwords nNodes 0 ⟨nPi, 0, []⟩ .empty rest2 with
          | some (r, bnodes, []) =>
            match fastGet? bnodes root with
            | some bn => revFinishMiterRoot r bn
            | none => none
          | _ => none
        | none => none
      | none => none
    | false => none
  | _ => none

/-! ## 5. Lockstep Equivalence Against `Cec.blastWordsToMiter` -/

private theorem nat_land_pow_sub_one_loc (x k : Nat) :
    Nat.land x (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem radixForce_eq_loc {α β : Type} (t : BinTree α) (k : BinTree α → β) :
    radixForce t k = k t := by
  cases t <;> rfl

private theorem boolRec_eq_ite_loc {α : Type} (f t : α) (b : Bool) :
    Bool.rec f t b = (match b with | true => t | false => f) := by
  cases b <;> rfl

private theorem fastGetAux_succ_node_loc {α : Type} (f : Nat) (v : Option α)
    (c0 c1 c2 c3 : BinTree α) (idx : Nat) :
    fastGetAux (f + 1) (.node v c0 c1 c2 c3) idx =
      Bool.rec
        (let r := Nat.land idx 3
         let q := Nat.shiftRight idx 2
         Bool.rec
           (Bool.rec (fastGetAux f c3 q) (fastGetAux f c2 q) (Nat.beq r 2))
           (Bool.rec (fastGetAux f c1 q) (fastGetAux f c0 q) (Nat.beq r 0))
           (Nat.blt r 2))
        v
        (Nat.beq idx 0) := rfl

private theorem fastGetAux_eq_loc {α : Type} (fuel : Nat) (t : BinTree α) (idx : Nat) :
    fastGetAux fuel t idx = BVProg.RadixTree.getAux fuel t idx := by
  induction fuel generalizing t idx with
  | zero => cases t <;> rfl
  | succ f ih =>
    cases t with
    | empty => rfl
    | node v c0 c1 c2 c3 =>
      rw [fastGetAux_succ_node_loc]
      unfold BVProg.RadixTree.getAux
      cases Nat.beq idx 0
      · have hr : Nat.land idx 3 = idx % 4 := by
          change Nat.land idx (2 ^ 2 - 1) = idx % 4
          rw [nat_land_pow_sub_one_loc]
        have hq : Nat.shiftRight idx 2 = idx / 4 := by
          rw [nat_shiftRight_eq_div_pow_loc]
        simp only [hr, hq, boolRec_eq_ite_loc, ih]
        rfl
      · rfl

private theorem fastGet?_eq_loc {α : Type} (t : BinTree α) (idx : Nat) :
    fastGet? t idx = t.get? idx :=
  fastGetAux_eq_loc 16 t idx

private theorem fastInsertAux_succ_empty_loc {α : Type} (f idx : Nat) (x : α) :
    fastInsertAux (f + 1) .empty idx x =
      Bool.rec
        (let r := Nat.land idx 3
         let q := Nat.shiftRight idx 2
         radixForce (fastInsertAux f .empty q x) fun sub =>
           Bool.rec
             (Bool.rec
               (.node none .empty .empty .empty sub)
               (.node none .empty .empty sub .empty)
               (Nat.beq r 2))
             (Bool.rec
               (.node none .empty sub .empty .empty)
               (.node none sub .empty .empty .empty)
               (Nat.beq r 0))
             (Nat.blt r 2))
        (.node (some x) .empty .empty .empty .empty)
        (Nat.beq idx 0) := rfl

private theorem fastInsertAux_succ_node_loc {α : Type} (f : Nat) (v : Option α)
    (c0 c1 c2 c3 : BinTree α) (idx : Nat) (x : α) :
    fastInsertAux (f + 1) (.node v c0 c1 c2 c3) idx x =
      Bool.rec
        (let r := Nat.land idx 3
         let q := Nat.shiftRight idx 2
         Bool.rec
           (Bool.rec
             (radixForce (fastInsertAux f c3 q x) fun sub => .node v c0 c1 c2 sub)
             (radixForce (fastInsertAux f c2 q x) fun sub => .node v c0 c1 sub c3)
             (Nat.beq r 2))
           (Bool.rec
             (radixForce (fastInsertAux f c1 q x) fun sub => .node v c0 sub c2 c3)
             (radixForce (fastInsertAux f c0 q x) fun sub => .node v sub c1 c2 c3)
             (Nat.beq r 0))
           (Nat.blt r 2))
        (.node (some x) c0 c1 c2 c3)
        (Nat.beq idx 0) := rfl

private theorem fastInsertAux_eq_loc {α : Type} (fuel : Nat) (t : BinTree α)
    (idx : Nat) (x : α) :
    fastInsertAux fuel t idx x = BVProg.RadixTree.insertAux fuel t idx x := by
  induction fuel generalizing t idx with
  | zero => cases t <;> rfl
  | succ f ih =>
    have hr : Nat.land idx 3 = idx % 4 := by
      change Nat.land idx (2 ^ 2 - 1) = idx % 4
      rw [nat_land_pow_sub_one_loc]
    have hq : Nat.shiftRight idx 2 = idx / 4 := by
      rw [nat_shiftRight_eq_div_pow_loc]
    cases t with
    | empty =>
      rw [fastInsertAux_succ_empty_loc]
      unfold BVProg.RadixTree.insertAux
      cases Nat.beq idx 0
      · simp only [radixForce_eq_loc, hr, hq, boolRec_eq_ite_loc, ih]
        rfl
      · rfl
    | node v c0 c1 c2 c3 =>
      rw [fastInsertAux_succ_node_loc]
      unfold BVProg.RadixTree.insertAux
      cases Nat.beq idx 0
      · simp only [radixForce_eq_loc, hr, hq, boolRec_eq_ite_loc, ih]
        rfl
      · rfl

private theorem fastInsert_eq_loc {α : Type} (t : BinTree α) (idx : Nat) (x : α) :
    fastInsert t idx x = t.insert idx x :=
  fastInsertAux_eq_loc 16 t idx x

private theorem fastReadConstAux_eq_loc (cwords : BinTree Nat) (base nw acc : Nat) :
    fastReadConstAux cwords base nw acc = BVProg.readConstNatAux cwords base nw acc := by
  induction nw generalizing acc with
  | zero => rfl
  | succ k ih =>
    change (match fastGet? cwords (base + k) with
      | some w => fastReadConstAux cwords base k (acc * BVProg.u32Bound + w)
      | none => none) = BVProg.readConstNatAux cwords base (k + 1) acc
    unfold BVProg.readConstNatAux
    rw [fastGet?_eq_loc]
    cases cwords.get? (base + k) with
    | none => rfl
    | some w => exact ih (acc * BVProg.u32Bound + w)

private theorem pure_sim {r : RevAig} (hr : RevInv r) (bn : BlastNode) :
    (some (r, bn)).map mapToAig = some (r.toAig, bn) ∧
    ∀ r' o, some (r, bn) = some (r', o) → RevInv r' :=
  pureVal_sim hr bn

private theorem none_sim :
    (none : Option (RevAig × BlastNode)).map mapToAig = none ∧
    ∀ r' o, (none : Option (RevAig × BlastNode)) = some (r', o) → RevInv r' :=
  ⟨rfl, fun _ _ h => nomatch h⟩

private theorem revBlastBvBin_sim {r : RevAig} (hr : RevInv r) (bnodes : BinTree BlastNode)
    (w a b : Nat) (bop : BVBinOp) :
    (revBlastBvBin r bnodes w a b bop).map mapToAig = blastBvBin r.toAig bnodes w a b bop ∧
    ∀ r' o, revBlastBvBin r bnodes w a b bop = some (r', o) → RevInv r' := by
  unfold revBlastBvBin blastBvBin
  rw [fastGet?_eq_loc, fastGet?_eq_loc]
  cases bnodes.get? a with
  | none => exact none_sim
  | some na =>
    cases na with
    | bool _ | boolEq _ _ _ _ | boolNeq _ _ _ _ => exact none_sim
    | bv lw lhs =>
      cases bnodes.get? b with
      | none => exact none_sim
      | some nb =>
        cases nb with
        | bool _ | boolEq _ _ _ _ | boolNeq _ _ _ _ => exact none_sim
        | bv rw_ rhs =>
          dsimp only
          cases Nat.beq lw w && Nat.beq rw_ w
          · exact none_sim
          · dsimp only
            cases bop
            · exact map_sim (BlastNode.bv w) (revAndVec_sim hr w lhs rhs)
            · exact map_sim (BlastNode.bv w) (revOrVec_sim hr w lhs rhs)
            · exact map_sim (BlastNode.bv w) (revXorVec_sim hr w lhs rhs)
            · exact map_sim (BlastNode.bv w) (revAddVec_sim hr w lhs rhs)
            · exact map_sim (BlastNode.bv w) (revMulVec_sim hr w lhs rhs)
            · exact map2_sim (fun q _ => BlastNode.bv w q) (revDivModVec_sim hr w lhs rhs)
            · exact map2_sim (fun _ rm => BlastNode.bv w rm) (revDivModVec_sim hr w lhs rhs)

private theorem revBlastBvUn_sim {r : RevAig} (hr : RevInv r) (bnodes : BinTree BlastNode)
    (w a : Nat) (uop : BVUnOp) :
    (revBlastBvUn r bnodes w a uop).map mapToAig = blastBvUn r.toAig bnodes w a uop ∧
    ∀ r' o, revBlastBvUn r bnodes w a uop = some (r', o) → RevInv r' := by
  unfold revBlastBvUn blastBvUn
  rw [fastGet?_eq_loc]
  cases bnodes.get? a with
  | none => exact none_sim
  | some na =>
    cases na with
    | bool _ | boolEq _ _ _ _ | boolNeq _ _ _ _ => exact none_sim
    | bv ew src =>
      dsimp only
      cases Nat.beq ew w
      · exact none_sim
      · dsimp only
        cases uop with
        | not => rw [fastNotVec_eq]; exact pure_sim hr (.bv w (blastNotVec w src))
        | rotateLeft n => exact pure_sim hr (.bv w (blastRotLVec w n src))
        | rotateRight n => exact pure_sim hr (.bv w (blastRotRVec w n src))
        | arithShiftRightConst n =>
          dsimp only; rw [fastBlastAshrCVec_eq]; exact pure_sim hr (.bv w (blastAshrCVec w n src))
        | reverse => rw [fastReverseVec_eq]; exact pure_sim hr (.bv w (blastReverseVec w src))
        | clz => exact map_sim (BlastNode.bv w) (revClzVec_sim hr w src)
        | cpop => exact map_sim (BlastNode.bv w) (revCpopVec_sim hr w src)

private theorem revBlastGateNode_sim {r : RevAig} (hr : RevInv r) (bnodes : BinTree BlastNode)
    (w a b : Nat) (gt : Gate) :
    (revBlastGateNode r bnodes w a b gt).map mapToAig = blastGateNode r.toAig bnodes w a b gt ∧
    ∀ r' o, revBlastGateNode r bnodes w a b gt = some (r', o) → RevInv r' := by
  unfold revBlastGateNode blastGateNode
  rw [fastGet?_eq_loc, fastGet?_eq_loc]
  cases Nat.beq w 1
  · exact none_sim
  · dsimp only
    cases (bnodes.get? a).bind BlastNode.boolLit? with
    | none => exact none_sim
    | some la =>
      cases (bnodes.get? b).bind BlastNode.boolLit? with
      | none => exact none_sim
      | some lb =>
        dsimp only
        cases gt
        · exact map_sim BlastNode.bool (fastMkAndChecked_sim hr la lb)
        · exact map_sim BlastNode.bool (revMkXorChecked_sim hr la lb)
        · exact map_sim BlastNode.bool (revMkBeqChecked_sim hr la lb)
        · exact map_sim BlastNode.bool (revMkOrChecked_sim hr la lb)

private theorem revBlastDecodeNode_sim {r : RevAig} (hr : RevInv r) (bvars : BinTree VarAlloc)
    (cwords : BinTree Nat) (bnodes : BinTree BlastNode) (op w a b c : Nat) :
    (revBlastDecodeNode r bvars cwords bnodes op w a b c).map mapToAig =
      blastDecodeNode r.toAig bvars cwords bnodes op w a b c ∧
    ∀ r' o, revBlastDecodeNode r bvars cwords bnodes op w a b c = some (r', o) → RevInv r' := by
  unfold revBlastDecodeNode blastDecodeNode
  simp only [fastGet?_eq_loc, fastReadConstAux_eq_loc]
  cases Nat.blt op 16
  · cases Nat.blt op 24
    · cases Nat.blt op 28
      · cases Nat.blt op 32
        · exact none_sim
        · cases Nat.blt op 30
          · cases Nat.beq op 30
            · cases Nat.beq w 1
              · exact none_sim
              · dsimp only
                cases (bnodes.get? a).bind BlastNode.boolLit?
                · exact none_sim
                · next la =>
                  cases (bnodes.get? b).bind BlastNode.boolLit?
                  · exact none_sim
                  · next lb =>
                    cases (bnodes.get? c).bind BlastNode.boolLit?
                    · exact none_sim
                    · next lc =>
                      dsimp only
                      exact map_sim BlastNode.bool (revMkIteChecked_sim hr la lb lc)
            · exact revBlastGateNode_sim hr bnodes w a b .or
          · cases Nat.beq op 28
            · exact revBlastGateNode_sim hr bnodes w a b .beq
            · exact revBlastGateNode_sim hr bnodes w a b .xor
      · cases Nat.blt op 26
        · cases Nat.beq op 26
          · exact revBlastGateNode_sim hr bnodes w a b .and
          · cases Nat.beq w 1
            · exact none_sim
            · dsimp only
              cases bnodes.get? a with
              | none => exact none_sim
              | some bn =>
                cases bn with
                | bv _ _ => exact none_sim
                | bool lit => exact pure_sim hr (.bool (lit ^^^ 1))
                | boolEq ew eqLit lhs rhs => exact pure_sim hr (.boolNeq ew (eqLit ^^^ 1) lhs rhs)
                | boolNeq _ lit _ _ => exact pure_sim hr (.bool (lit ^^^ 1))
        · cases Nat.beq op 24
          · cases Nat.beq w 1 && Nat.blt a 2
            · exact none_sim
            · exact pure_sim hr (.bool (if Nat.beq a 1 then 1 else 0))
          · cases Nat.beq w 1
            · exact none_sim
            · dsimp only
              cases bnodes.get? a with
              | none => exact none_sim
              | some bn =>
                cases bn with
                | bv ew src =>
                  dsimp only
                  rw [listGetD_eq]
                  have hlt_eq :
                      Bool.rec 0 (src.getD b 0) (Nat.blt b ew) =
                        (if b < ew then src.getD b 0 else 0) := by
                    by_cases hlt : b < ew
                    · simp [hlt, Nat.blt_eq.mpr hlt]
                    · have hblt : Nat.blt b ew = false :=
                        Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
                      simp [hlt, hblt]
                  rw [hlt_eq]
                  exact pure_sim hr (.bool (if b < ew then src.getD b 0 else 0))
                | _ => exact none_sim
    · cases Nat.blt op 20
      · cases Nat.blt op 22
        · cases Nat.beq op 22
          · cases Nat.beq w 1
            · exact none_sim
            · dsimp only
              cases bnodes.get? a with
              | none => exact none_sim
              | some na =>
                cases na with
                | bv lw lhs =>
                  cases bnodes.get? b with
                  | none => exact none_sim
                  | some nb =>
                    cases nb with
                    | bv rw_ rhs =>
                      dsimp only
                      cases Nat.beq rw_ lw
                      · exact none_sim
                      · exact map_sim BlastNode.bool (revUltVec_sim hr lw lhs rhs)
                    | _ => exact none_sim
                | _ => exact none_sim
          · cases Nat.beq w 1
            · exact none_sim
            · dsimp only
              cases bnodes.get? a with
              | none => exact none_sim
              | some na =>
                cases na with
                | bv lw lhs =>
                  cases bnodes.get? b with
                  | none => exact none_sim
                  | some nb =>
                    cases nb with
                    | bv rw_ rhs =>
                      dsimp only
                      cases Nat.beq rw_ lw
                      · exact none_sim
                      · exact map_sim (fun l => BlastNode.boolEq lw l lhs rhs)
                          (revEqVec_sim hr lw lhs rhs)
                    | _ => exact none_sim
                | _ => exact none_sim
        · cases Nat.beq op 20
          · dsimp only
            cases bnodes.get? a with
            | none => exact none_sim
            | some na =>
              cases na with
              | bv lw lhs =>
                cases bnodes.get? b with
                | none => exact none_sim
                | some nb =>
                  cases nb with
                  | bv rw_ rhs =>
                    dsimp only
                    cases Nat.beq lw w
                    · exact none_sim
                    · exact map_sim (BlastNode.bv w) (revVarShiftVec_sim .ashr hr w rw_ lhs rhs)
                  | _ => exact none_sim
              | _ => exact none_sim
          · dsimp only
            cases bnodes.get? a with
            | none => exact none_sim
            | some na =>
              cases na with
              | bv lw lhs =>
                cases bnodes.get? b with
                | none => exact none_sim
                | some nb =>
                  cases nb with
                  | bv rw_ rhs =>
                    dsimp only
                    cases Nat.beq lw w
                    · exact none_sim
                    · exact map_sim (BlastNode.bv w) (revVarShiftVec_sim .ushr hr w rw_ lhs rhs)
                  | _ => exact none_sim
              | _ => exact none_sim
      · cases Nat.blt op 18
        · cases Nat.beq op 18
          · dsimp only
            cases bnodes.get? a with
            | none => exact none_sim
            | some na =>
              cases na with
              | bv lw lhs =>
                cases bnodes.get? b with
                | none => exact none_sim
                | some nb =>
                  cases nb with
                  | bv rw_ rhs =>
                    dsimp only
                    cases Nat.beq lw w
                    · exact none_sim
                    · exact map_sim (BlastNode.bv w) (revVarShiftVec_sim .shl hr w rw_ lhs rhs)
                  | _ => exact none_sim
              | _ => exact none_sim
          · dsimp only
            cases bnodes.get? a with
            | none => exact none_sim
            | some na =>
              cases na with
              | bv ew src =>
                dsimp only
                cases Nat.beq w (ew * b)
                · exact none_sim
                · exact pure_sim hr (.bv (ew * b) (blastReplicateVec ew b src))
              | _ => exact none_sim
        · cases Nat.beq op 16
          · dsimp only
            cases bnodes.get? a with
            | none => exact none_sim
            | some na =>
              cases na with
              | bv lw lhs =>
                cases bnodes.get? b with
                | none => exact none_sim
                | some nb =>
                  cases nb with
                  | bv rw_ rhs =>
                    dsimp only
                    cases Nat.beq w (lw + rw_)
                    · exact none_sim
                    · rw [fastAppendVec_eq]
                      exact pure_sim hr (.bv (lw + rw_) (blastAppendVec lw rw_ lhs rhs))
                  | _ => exact none_sim
              | _ => exact none_sim
          · exact revBlastBvUn_sim hr bnodes w a .cpop
  · cases Nat.blt op 8
    · cases Nat.blt op 12
      · cases Nat.blt op 14
        · cases Nat.beq op 14
          · exact revBlastBvUn_sim hr bnodes w a .clz
          · exact revBlastBvUn_sim hr bnodes w a .reverse
        · cases Nat.beq op 12
          · exact revBlastBvUn_sim hr bnodes w a (.arithShiftRightConst b)
          · exact revBlastBvUn_sim hr bnodes w a (.rotateRight b)
      · cases Nat.blt op 10
        · cases Nat.beq op 10
          · exact revBlastBvUn_sim hr bnodes w a (.rotateLeft b)
          · exact revBlastBvUn_sim hr bnodes w a .not
        · cases Nat.beq op 8
          · exact revBlastBvBin_sim hr bnodes w a b .umod
          · exact revBlastBvBin_sim hr bnodes w a b .udiv
    · cases Nat.blt op 4
      · cases Nat.blt op 6
        · cases Nat.beq op 6
          · exact revBlastBvBin_sim hr bnodes w a b .mul
          · exact revBlastBvBin_sim hr bnodes w a b .add
        · cases Nat.beq op 4
          · exact revBlastBvBin_sim hr bnodes w a b .xor
          · exact revBlastBvBin_sim hr bnodes w a b .or
      · cases Nat.blt op 2
        · cases Nat.beq op 2
          · exact revBlastBvBin_sim hr bnodes w a b .and
          · dsimp only
            cases bnodes.get? b with
            | none => exact none_sim
            | some nb =>
              cases nb with
              | bv _ src =>
                dsimp only
                rw [fastExtractVec_eq]
                exact pure_sim hr (.bv w (blastExtractVec a w src))
              | _ => exact none_sim
        · cases Nat.beq op 0
          · dsimp only
            cases BVProg.readConstNatAux cwords a ((w + 31) / 32) 0 with
            | none => exact none_sim
            | some val =>
              dsimp only
              rw [fastConstVec_eq]
              exact pure_sim hr (.bv w (blastConstVec w (BitVec.ofNat w val)))
          · dsimp only
            cases bvars.get? a with
            | none => exact none_sim
            | some va =>
              dsimp only
              cases Nat.beq va.width w
              · exact none_sim
              · rw [fastVarVec_eq]
                exact pure_sim hr (.bv w (blastVarVec va))

private theorem listRevAcc_nil_eq {α : Type} (xs : List α) :
    listRevAcc xs [] = xs.reverse := by
  have go : ∀ (ys acc : List α), listRevAcc ys acc = ys.reverse ++ acc := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y tl ih =>
      intro acc
      have hc : listRevAcc (y :: tl) acc = listRevAcc tl (y :: acc) := rfl
      rw [hc, List.reverse_cons, List.append_assoc, ih]
      rfl
  rw [go, List.append_nil]

private theorem revBlastVars_eq :
    ∀ (n idx curAtom : Nat) (tree : BinTree VarAlloc) (acc : List VarAlloc) (ws : List Nat),
      revBlastVars n idx curAtom tree acc ws = blastVars n idx curAtom tree acc ws
  | 0, idx, curAtom, tree, acc, ws => by
    change (match Nat.blt curAtom aigerMaxM with
      | true => some (tree, listRevAcc acc [], curAtom - 1, ws)
      | false => none) = blastVars 0 idx curAtom tree acc ws
    unfold blastVars
    rw [listRevAcc_nil_eq]
    rfl
  | n + 1, idx, curAtom, tree, acc, ws => by
    cases ws with
    | nil => rfl
    | cons bvIdx r1 =>
      cases r1 with
      | nil => rfl
      | cons width rest =>
        change (match isU32 bvIdx && isU32 width && isU32 idx with
          | true =>
            let va : VarAlloc := ⟨bvIdx, width, curAtom⟩
            radixForce (fastInsert tree idx va) fun tree' =>
              revBlastVars n (idx + 1) (curAtom + width) tree' (va :: acc) rest
          | false => none) = blastVars (n + 1) idx curAtom tree acc (bvIdx :: width :: rest)
        unfold blastVars
        cases isU32 bvIdx && isU32 width && isU32 idx
        · rfl
        · dsimp only
          rw [radixForce_eq_loc, fastInsert_eq_loc]
          exact revBlastVars_eq n (idx + 1) (curAtom + width) _ _ rest

private theorem revParseCwords_eq :
    ∀ (n idx : Nat) (acc : BinTree Nat) (ws : List Nat),
      revParseCwords n idx acc ws = BVProg.parseCwords n idx acc ws
  | 0, _, _, _ => rfl
  | n + 1, idx, acc, ws => by
    cases ws with
    | nil => rfl
    | cons cw rest =>
      change (match isU32 cw with
        | true =>
          radixForce (fastInsert acc idx cw) fun acc' =>
            revParseCwords n (idx + 1) acc' rest
        | false => none) = BVProg.parseCwords (n + 1) idx acc (cw :: rest)
      unfold BVProg.parseCwords
      cases isU32 cw
      · rfl
      · dsimp only
        rw [radixForce_eq_loc, fastInsert_eq_loc]
        exact revParseCwords_eq n (idx + 1) _ rest

private theorem revBlastNodes_succ (bvars : BinTree VarAlloc) (cwords : BinTree Nat)
    (n idx : Nat) (r : RevAig) (bnodes : BinTree BlastNode)
    (op w a b c : Nat) (rest : List Nat) :
    revBlastNodes bvars cwords (n + 1) idx r bnodes (op :: w :: a :: b :: c :: rest) =
      match isU32 op && isU32 w && isU32 a && isU32 b && isU32 c && isU32 idx with
      | true =>
        match revBlastDecodeNode r bvars cwords bnodes op w a b c with
        | some (r1, bn) =>
          revAigForce r1 fun r1' =>
            blastNodeForce bn fun bn' =>
              radixForce (fastInsert bnodes idx bn') fun bnodes' =>
                revBlastNodes bvars cwords n (idx + 1) r1' bnodes' rest
        | none => none
      | false => none := rfl

private theorem revBlastNodes_sim (bvars : BinTree VarAlloc) (cwords : BinTree Nat) :
    ∀ (n idx : Nat) {r : RevAig}, RevInv r → ∀ (bnodes : BinTree BlastNode) (ws : List Nat),
      (revBlastNodes bvars cwords n idx r bnodes ws).map mapToAig =
        blastNodes bvars cwords n idx r.toAig bnodes ws ∧
      ∀ r' bn' ws', revBlastNodes bvars cwords n idx r bnodes ws = some (r', bn', ws') →
        RevInv r'
  | 0, _, _, hr, _, _ => ⟨rfl, fun _ _ _ h => by injection h with h; cases h; exact hr⟩
  | n + 1, idx, _, hr, bnodes, ws => by
    rcases ws with _ | ⟨op, _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩⟩⟩
    · exact ⟨rfl, fun _ _ _ h => nomatch h⟩
    · exact ⟨rfl, fun _ _ _ h => nomatch h⟩
    · exact ⟨rfl, fun _ _ _ h => nomatch h⟩
    · exact ⟨rfl, fun _ _ _ h => nomatch h⟩
    · exact ⟨rfl, fun _ _ _ h => nomatch h⟩
    · rw [revBlastNodes_succ]
      unfold blastNodes
      cases isU32 op && isU32 w && isU32 a && isU32 b && isU32 c && isU32 idx
      · exact ⟨rfl, fun _ _ _ h => nomatch h⟩
      · dsimp only
        have hdec := revBlastDecodeNode_sim hr bvars cwords bnodes op w a b c
        cases hd : revBlastDecodeNode _ bvars cwords bnodes op w a b c with
        | none =>
          rw [hd] at hdec
          dsimp only [Option.map] at hdec
          rw [← hdec.1]
          exact ⟨rfl, fun _ _ _ h => nomatch h⟩
        | some p =>
          rcases p with ⟨r1, bn⟩
          rw [hd] at hdec
          dsimp only [Option.map, mapToAig] at hdec
          rw [← hdec.1]
          dsimp only
          rw [revAigForce_eq, blastNodeForce_eq, radixForce_eq_loc, fastInsert_eq_loc]
          exact revBlastNodes_sim bvars cwords n (idx + 1) (hdec.2 r1 bn rfl)
            (bnodes.insert idx bn) rest

private theorem revFinishMiterRoot_sim {r : RevAig} (hr : RevInv r) (bn : BlastNode) :
    (revFinishMiterRoot r bn).map (fun m => (⟨m.r.toAig, m.lhsLits, m.rhsLits⟩ : CompiledMiter)) =
      finishMiterRoot r.toAig bn ∧
    ∀ m, revFinishMiterRoot r bn = some m → RevInv m.r := by
  unfold revFinishMiterRoot finishMiterRoot
  cases bn with
  | boolNeq w lit lhs rhs =>
    dsimp only
    cases Nat.blt 0 w && Nat.blt w (cecMaxOut + 1) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨rfl, fun _ h => by injection h with h; cases h; exact hr⟩
  | bv _ _ => exact ⟨rfl, fun _ h => nomatch h⟩
  | bool _ | boolEq _ _ _ _ =>
    exact ⟨rfl, fun _ h => by dsimp only at h; injection h with h; cases h; exact hr⟩

private theorem revBlastWordsToMiter_sim (ws : List Nat) :
    (revBlastWordsToMiter ws).map (fun m => (⟨m.r.toAig, m.lhsLits, m.rhsLits⟩ : CompiledMiter)) =
      blastWordsToMiter ws ∧
    ∀ m, revBlastWordsToMiter ws = some m → RevInv m.r := by
  rcases ws with _ | ⟨magic, _ | ⟨ver, _ | ⟨nVars, _ | ⟨nNodes, _ | ⟨nCwords,
      _ | ⟨root, _ | ⟨r0, _ | ⟨r1, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact ⟨rfl, fun _ h => nomatch h⟩
  unfold revBlastWordsToMiter blastWordsToMiter
  dsimp only
  cases isU32 magic && isU32 ver && isU32 nVars && isU32 nNodes &&
        isU32 nCwords && isU32 root && isU32 r0 && isU32 r1 &&
        Nat.beq magic BVProg.bvpMagic && Nat.beq ver BVProg.bvpVersion &&
        Nat.blt 0 nNodes && Nat.blt root nNodes
  · exact ⟨rfl, fun _ h => nomatch h⟩
  · dsimp only
    rw [revBlastVars_eq]
    cases blastVars nVars 0 1 .empty [] rest with
    | none => exact ⟨rfl, fun _ h => nomatch h⟩
    | some vRes =>
      rcases vRes with ⟨bvars, _vs, nPi, rest1⟩
      dsimp only
      rw [revParseCwords_eq]
      cases BVProg.parseCwords nCwords 0 .empty rest1 with
      | none => exact ⟨rfl, fun _ h => nomatch h⟩
      | some cRes =>
        rcases cRes with ⟨cwords, rest2⟩
        dsimp only
        have hr0 : RevInv ⟨nPi, 0, []⟩ := rfl
        have hto0 : (⟨nPi, 0, []⟩ : RevAig).toAig = { A := nPi, nodes := #[] } := rfl
        have hbn := revBlastNodes_sim bvars cwords nNodes 0 hr0 .empty rest2
        rw [hto0] at hbn
        cases hrb : revBlastNodes bvars cwords nNodes 0 ⟨nPi, 0, []⟩ .empty rest2 with
        | none =>
          rw [hrb] at hbn
          dsimp only [Option.map] at hbn
          rw [← hbn.1]
          exact ⟨rfl, fun _ h => nomatch h⟩
        | some bRes =>
          rcases bRes with ⟨rFin, bnodes, rest3⟩
          rw [hrb] at hbn
          dsimp only [Option.map, mapToAig] at hbn
          rw [← hbn.1]
          cases rest3 with
          | cons _ _ => exact ⟨rfl, fun _ h => nomatch h⟩
          | nil =>
            dsimp only
            rw [fastGet?_eq_loc]
            cases bnodes.get? root with
            | none => exact ⟨rfl, fun _ h => nomatch h⟩
            | some bn => exact revFinishMiterRoot_sim (hbn.2 rFin bnodes [] rfl) bn

/-! ## 6. Direct `O(G log G)` Tree `SizedBytes` Encoders & Top-Level Packed Bridges -/

@[expose] noncomputable def fastZipPairs :
    List UInt32 → List UInt32 → List (UInt32 × UInt32) :=
  @List.rec UInt32 (fun _ => List UInt32 → List (UInt32 × UInt32))
    (fun _ => [])
    (fun a _ ih ys =>
      @List.casesOn UInt32 (fun _ => List (UInt32 × UInt32)) ys
        []
        (fun b ys' => (a, b) :: ih ys'))

private theorem fastZipPairs_eq (xs : List UInt32) :
    ∀ (ys : List UInt32), fastZipPairs xs ys = List.zip xs ys := by
  induction xs with
  | nil => intro _; rfl
  | cons a xs' ih =>
    intro ys
    cases ys with
    | nil => rfl
    | cons b ys' =>
      change (a, b) :: fastZipPairs xs' ys' = (a, b) :: List.zip xs' ys'
      rw [ih]

@[expose] noncomputable def fastListLen {α : Type} (xs : List α) : Nat → Nat :=
  @List.rec α (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun _ _ ih acc => ih (Nat.add acc 1))
    xs

private theorem fastListLen_eq {α : Type} (xs : List α) :
    ∀ (acc : Nat), fastListLen xs acc = xs.length + acc := by
  induction xs with
  | nil => intro acc; simp [fastListLen]
  | cons x tl ih =>
    intro acc
    have hc : fastListLen (x :: tl) acc = fastListLen tl (acc + 1) := rfl
    rw [hc, ih, List.length_cons]
    omega

private theorem pushPairWordsRev_append_acc (tail : List Nat) :
    ∀ (ps : List (UInt32 × UInt32)) (acc : List Nat),
      pushPairWordsRev (acc ++ tail) ps = pushPairWordsRev acc ps ++ tail
  | [], _ => rfl
  | (a, b) :: rest, acc => by
    change pushPairWordsRev ((b.toNat :: a.toNat :: acc) ++ tail) rest =
      pushPairWordsRev (b.toNat :: a.toNat :: acc) rest ++ tail
    exact pushPairWordsRev_append_acc tail rest (b.toNat :: a.toNat :: acc)

private theorem pushPairWordsRev_length :
    ∀ (ps : List (UInt32 × UInt32)) (acc : List Nat),
      (pushPairWordsRev acc ps).length = acc.length + 2 * ps.length
  | [], acc => by simp [pushPairWordsRev]
  | (a, b) :: rest, acc => by
    dsimp only [pushPairWordsRev, List.length_cons]
    rw [pushPairWordsRev_length rest (b.toNat :: a.toNat :: acc)]
    simp only [List.length_cons]
    omega

@[expose] noncomputable def revEncodeCecSized (m : RevCompiledMiter) : SizedBytes :=
  let outs := fastZipPairs m.lhsLits m.rhsLits
  let outsLen := fastListLen outs 0
  let hdrTail := [outsLen, m.r.nGates, m.r.nPi, cec2Version.toNat, cec2Magic.toNat]
  let revTail := mapRevGateWordsTail m.r.gatesRev hdrTail
  let revAll := pushPairWordsRevFast revTail outs
  let totalWords := Nat.add 5 (Nat.add (Nat.mul 2 m.r.nGates) (Nat.mul 2 outsLen))
  ⟨Nat.mul 4 totalWords, packWordsTree totalWords revAll⟩

private theorem revEncodeCecSized_eq {m : RevCompiledMiter} (hr : RevInv m.r) :
    revEncodeCecSized m =
      encodeCecProbSized { orig := m.r.toAig, outs := List.zip m.lhsLits m.rhsLits } := by
  unfold revEncodeCecSized encodeCecProbSized RevInv at *
  dsimp only
  have houts : fastZipPairs m.lhsLits m.rhsLits = List.zip m.lhsLits m.rhsLits :=
    fastZipPairs_eq m.lhsLits m.rhsLits
  have houtsLen : fastListLen (List.zip m.lhsLits m.rhsLits) 0 =
      (List.zip m.lhsLits m.rhsLits).length := by
    rw [fastListLen_eq, Nat.add_zero]
  rw [houts, houtsLen, pushPairWordsRevFast_eq, mapRevGateWordsTail_eq,
    pushPairWordsRev_append_acc]
  have hnodes : m.r.toAig.nodes.toList = m.r.gatesRev.reverse := by
    simp [RevAig.toAig]
  have hsz : m.r.toAig.nodes.size = m.r.nGates := by
    simp [RevAig.toAig, hr]
  have hA : m.r.toAig.A = m.r.nPi := rfl
  rw [hnodes, hsz, hA]
  let outs := List.zip m.lhsLits m.rhsLits
  let revAll := pushPairWordsRev (pushPairWordsRev [] m.r.gatesRev.reverse) outs ++
    [outs.length, m.r.nGates, m.r.nPi, cec2Version.toNat, cec2Magic.toNat]
  have hlen : revAll.length = 5 + (2 * m.r.nGates + 2 * outs.length) := by
    dsimp only [revAll]
    rw [List.length_append, pushPairWordsRev_length, pushPairWordsRev_length]
    simp only [List.length_nil, List.length_reverse, hr, List.length_cons]
    omega
  have htot : Nat.add 5 (Nat.add (Nat.mul 2 m.r.nGates) (Nat.mul 2 outs.length)) =
      5 + 2 * m.r.nGates + 2 * outs.length := by
    change 5 + (2 * m.r.nGates + 2 * outs.length) = _; omega
  change (⟨4 * (5 + (2 * m.r.nGates + 2 * outs.length)),
      packWordsTree (5 + (2 * m.r.nGates + 2 * outs.length)) revAll⟩ : SizedBytes) =
    ⟨4 * (5 + 2 * m.r.nGates + 2 * outs.length), packWordsRev 1 revAll⟩
  rw [packWordsTree_eq _ revAll hlen, show 5 + (2 * m.r.nGates + 2 * outs.length) =
    5 + 2 * m.r.nGates + 2 * outs.length by omega]

@[expose] def revEncodeAigerSized (m : RevCompiledMiter) : Option SizedBytes :=
  let w := m.lhsLits.length
  match Nat.blt 0 w && Nat.blt w 129 with
  | true =>
    let outs := m.lhsLits ++ m.rhsLits
    let hdrSb := SizedBytes.ofList
      (encodeAigerHdr (m.r.nPi + 0 + m.r.nGates) m.r.nPi 0 (2 * w) m.r.nGates)
    let outSb := SizedBytes.ofList (encodeLitLines outs)
    let andSb := encodeAndsSized m.r.nPi 0 0 m.r.gatesRev.reverse
    some (sbConcat (sbConcat (sbConcat hdrSb sbEmpty) outSb) andSb)
  | false => none

private theorem revEncodeAigerSized_eq {m : RevCompiledMiter} (hr : RevInv m.r) :
    revEncodeAigerSized m =
      (if Nat.blt 0 m.lhsLits.length && Nat.blt m.lhsLits.length 129 then
        some (encodeAigerSeqSized {
          I := m.r.toAig.A
          L := 0
          O := 2 * m.lhsLits.length
          A := m.r.toAig.nodes.size
          latchNext := #[]
          latchReset := #[]
          outs := (m.lhsLits ++ m.rhsLits).toArray
          ands := m.r.toAig.nodes
        })
      else none) := by
  unfold revEncodeAigerSized RevInv at *
  dsimp only
  cases Nat.blt 0 m.lhsLits.length && Nat.blt m.lhsLits.length 129
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    apply congrArg Option.some
    unfold encodeAigerSeqSized AigerSeq.M
    have hnodes : m.r.toAig.nodes.toList = m.r.gatesRev.reverse := by simp [RevAig.toAig]
    have hsz : m.r.toAig.nodes.size = m.r.nGates := by simp [RevAig.toAig, hr]
    have hA : m.r.toAig.A = m.r.nPi := rfl
    have houts : (m.lhsLits ++ m.rhsLits).toArray.toList = m.lhsLits ++ m.rhsLits := by simp
    have hlat : SizedBytes.ofList (encodeLatchesGo m.r.nPi #[] #[] 0 0) = sbEmpty := rfl
    rw [hnodes, hsz, hA, houts, hlat]

/-- Kernel-fast packed-`Nat` → `CEC2` `SizedBytes` encoder (`O(M log M + G)`). -/
@[expose] noncomputable def fastBlastPackedCecSized (wordCount packed : Nat) :
    Option SizedBytes :=
  (revBlastWordsToMiter (unpackWordsFast wordCount packed)).map revEncodeCecSized

/-- Kernel-fast packed-`Nat` → binary `AIGER` `SizedBytes` encoder (`O(M log M + G)`). -/
@[expose] noncomputable def fastBlastPackedAigerSized (wordCount packed : Nat) :
    Option SizedBytes :=
  (revBlastWordsToMiter (unpackWordsFast wordCount packed)).bind revEncodeAigerSized

theorem fastBlastPackedCecSized_eq (wordCount packed : Nat) :
    fastBlastPackedCecSized wordCount packed =
      (blastWordsToCecProb (unpackWordsLinear wordCount packed)).map encodeCecProbSized := by
  unfold fastBlastPackedCecSized blastWordsToCecProb
  rw [unpackWordsFast_eq]
  have hsim := revBlastWordsToMiter_sim (unpackWordsLinear wordCount packed)
  cases hm : revBlastWordsToMiter (unpackWordsLinear wordCount packed) with
  | none =>
    rw [hm] at hsim
    dsimp only [Option.map] at hsim
    rw [← hsim.1]
    rfl
  | some m =>
    rw [hm] at hsim
    dsimp only [Option.map] at hsim
    rw [← hsim.1]
    dsimp only [Option.map]
    exact congrArg Option.some (revEncodeCecSized_eq (hsim.2 m rfl))

theorem fastBlastPackedAigerSized_eq (wordCount packed : Nat) :
    fastBlastPackedAigerSized wordCount packed =
      (blastWordsToAigerMiter (unpackWordsLinear wordCount packed)).map encodeAigerSeqSized := by
  unfold fastBlastPackedAigerSized blastWordsToAigerMiter
  rw [unpackWordsFast_eq]
  have hsim := revBlastWordsToMiter_sim (unpackWordsLinear wordCount packed)
  cases hm : revBlastWordsToMiter (unpackWordsLinear wordCount packed) with
  | none =>
    rw [hm] at hsim
    dsimp only [Option.map] at hsim
    rw [← hsim.1]
    rfl
  | some m =>
    rw [hm] at hsim
    dsimp only [Option.map] at hsim
    rw [← hsim.1]
    dsimp only [Option.bind]
    rw [revEncodeAigerSized_eq (hsim.2 m rfl)]
    cases Nat.blt 0 m.lhsLits.length && Nat.blt m.lhsLits.length 129 <;>
      simp

end BvDecideQbe.FastCecBlast
