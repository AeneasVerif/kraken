/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatInterp
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.BitVec
public import LeanQbe.T.Logic.FrameCalc.FcFields
public import LeanQbe.T.Logic.PeelTactics
public meta import Lean

/-!
# Proof Automation Kit for `LeanQbe.T.Det` & Relocation/FastInterp Proofs (`DetTactics`)

Re-exports `LeanQbe.T.Logic.PeelTactics` (`peel_det`, `peel1`) alongside `LeanQbe.T.DetGrind`
scoped `grind` packs, shared `BitVec` / `Mem 64` / `UInt64` lemmas, and `flat_step_mono` for
operational determinism (`FlatInterpDet`) and relocation (`Reloc*`) proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.DetGrind

public section

/-! ## 1. Shared `BitVec` / `UInt64` / `List` / `Mem 64` Helpers -/

theorem ui64_beq_eq_toBitVec (a b : UInt64) : (a == b) = (a.toBitVec == b.toBitVec) := by
  grind

@[scoped grind =] theorem bv_add_right_comm {w : Nat} (a b c : BitVec w) :
    a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

@[scoped grind =] theorem bv_add_ofNat_assoc {w : Nat} (b : BitVec w) (m n : Nat) :
    (b + BitVec.ofNat w m) + BitVec.ofNat w n = b + BitVec.ofNat w (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_add_ofNat_assoc (b : BitVec 64) (m n : Nat) :
    (b + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = b + BitVec.ofNat 64 (m + n) :=
  bv_add_ofNat_assoc b m n

@[scoped grind =] theorem bv64_mul8_eq_ofNat {i : BitVec 64} :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_comm]

@[scoped grind =] theorem bv64_shift_add (b1 b2 off : BitVec 64) :
    (b1 + off) + (b2 - b1) = b2 + off := by
  bv_omega

@[scoped grind =] theorem bv64_add_delta_sub_delta (x d : BitVec 64) : (x + d) - d = x := by
  bv_omega

@[scoped grind =] theorem bv64_sub_cancel_delta {a₁ b₁ δ : BitVec 64} :
    (a₁ + δ) - (b₁ + δ) = a₁ - b₁ := by
  bv_omega

@[scoped grind =] theorem bv64_sub16_ofNat {n : Nat} :
    BitVec.ofNat 64 (n + 16) - 16#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv64_sub16_ofNat_lt {n : Nat} (h16 : 16 ≤ n) (_hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 16#64 = BitVec.ofNat 64 (n - 16) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 16 := ⟨n - 16, by omega⟩
  simpa [Nat.add_sub_cancel] using bv64_sub16_ofNat (n := k)

theorem replicate_get?_set {α : Type _} (xs : List α) {i j : Nat} (v : α)
    (hj : j < i) (_hi : i < xs.length) :
    (xs.set i v)[j]? = xs[j]? := by
  grind

theorem bytesAt_get?_of_sep {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) {i : Nat} (hi : i < bs.length) :
    m.get? (p + BitVec.ofNat 64 i) = some bs[i] := by
  rw [sep_iff] at hm
  rcases hm with ⟨_, rf, hu, hdj, rfl, _⟩
  have hnot : p + BitVec.ofNat 64 i ∉ rf := by
    intro hmr
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj (p + BitVec.ofNat 64 i)
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨(mem_At_iff bs p _).mpr ⟨i, hi, rfl⟩, hmr⟩
  rw [← hu]
  change ((bs.At p).union rf)[p + BitVec.ofNat 64 i]? = _
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
    ← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs p i (by omega) hlen,
    List.getElem?_eq_getElem hi]

/-! ## 2. Scoped `grind` Pack (`LeanQbe.T.DetGrind`) -/

attribute [scoped grind hom]
  BitVec.ult_eq_decide
  BitVec.ule_eq_decide
  BitVec.toNat_not
  BitVec.zeroExtend_eq_setWidth
  BitVec.truncate_eq_setWidth
  BitVec.toNat_allOnes
  BitVec.toInt_ofInt
  BitVec.ofInt_toInt
  UInt64.toBitVec_ofBitVec
  UInt64.ofBitVec_toBitVec

attribute [scoped grind =]
  BitVec.toNat_ofNat
  BitVec.toNat_setWidth
  BitVec.setWidth_setWidth_of_le
  Std.ExtHashMap.union_eq
  Std.ExtHashMap.getElem?_union
  Std.ExtHashMap.get?_eq_getElem?
  Std.ExtHashMap.inter_eq
  Std.ExtHashMap.mem_inter_iff
  Std.ExtHashMap.mem_union_iff
  Int.toBytes_length
  UInt8.toBytes_length
  UInt16.toBytes_length
  UInt32.toBytes_length
  UInt64.toBytes_length

end

end LeanQbe.T.DetGrind

namespace LeanQbe.T

/-! ## 3. Fuel-Monotonicity Tactic (`flat_step_mono`) -/

public section

syntax (name := flatStepMonoSyntax) "flat_step_mono" ident term : tactic

end

public meta section

namespace DetTacticImpl

open Lean Meta Elab Tactic PeelTacticImpl

def monoLoop (hneIdent : TSyntax `ident) (recTerm : Term) : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
    if (← getGoals).isEmpty then return ()
    let g ← getMainGoal
    let some decl ← g.withContext do return (← getLCtx).findFromUserName? hneIdent.getId
      | return ()
    let hTy ← g.withContext do instantiateMVars decl.type
    let gTy ← g.withContext do instantiateMVars (← g.getType)
    let mut found? ← g.withContext do findStuckScrut? hTy
    if found?.isNone then
      found? ← g.withContext do findStuckScrut? gTy
    match found? with
    | none =>
      try
        evalTactic (← `(tactic| first | rfl | exact $recTerm $hneIdent:ident))
      catch _ => pure ()
    | some (scrut, isIte) =>
      if isIte then
        let gs0 ← getGoals
        evalTactic (← `(tactic| split))
        let gs1 ← getGoals
        let newCount := gs1.length - (gs0.length - 1)
        let mut survivors : List MVarId := []
        for i in [:newCount] do
          setGoals [gs1[i]!]
          monoLoop hneIdent recTerm fuel
          survivors := survivors ++ (← getGoals)
        setGoals (survivors ++ gs1.drop newCount)
        return ()
      let scrutTy ← g.withContext do whnfCore (← inferType scrut)
      let scrutStx ← g.withContext do PrettyPrinter.delab scrut
      let eqName ← withMainContext do mkFreshUserName `hm
      let eqIdent := mkIdent eqName
      let gs0 ← getGoals
      evalTactic (← `(tactic| cases $eqIdent:ident : $scrutStx:term))
      let gs1 ← getGoals
      let newCount := gs1.length - (gs0.length - 1)
      let isInterp := scrutTy.isAppOfArity ``LeanQbe.T.InterpResult 1
      let mut survivors : List MVarId := []
      for i in [:newCount] do
        setGoals [gs1[i]!]
        if isInterp then
          try
            evalTactic (← `(tactic|
              first
              | (rw [$eqIdent:ident] at $hneIdent:ident; exact False.elim ($hneIdent:ident rfl))
              | (have hc2 := $recTerm (by rw [$eqIdent:ident]; intro hc'; cases hc');
                 rw [hc2]; dsimp only; rw [$eqIdent:ident]; done)
              | (rw [$eqIdent:ident] at $hneIdent:ident;
                 have hc2 := $recTerm (by rw [$eqIdent:ident]; intro hc'; cases hc');
                 rw [hc2, $eqIdent:ident]; dsimp only at $hneIdent:ident ⊢;
                 exact $recTerm $hneIdent:ident)))
          catch _ => pure ()
          survivors := survivors ++ (← getGoals)
        else
          try
            evalTactic (← `(tactic|
              (try rw [$eqIdent:ident] at $hneIdent:ident) <;>
              (try rw [$eqIdent:ident]) <;>
              (try dsimp only at $hneIdent:ident ⊢) <;>
              (try simp only [Option.bind_eq_bind, Option.bind_some,
                Option.none_bind] at $hneIdent:ident ⊢)))
          catch _ => pure ()
          try
            evalTactic (← `(tactic| first | rfl | exact False.elim ($hneIdent:ident rfl)))
          catch _ => pure ()
          let rem ← getGoals
          if !rem.isEmpty then
            for rg in rem do
              setGoals [rg]
              monoLoop hneIdent recTerm fuel
              survivors := survivors ++ (← getGoals)
      setGoals (survivors ++ gs1.drop newCount)

elab_rules : tactic
  | `(tactic| flat_step_mono $hne:ident $recCall:term) => do
    evalTactic (← `(tactic| try dsimp only [LeanQbe.T.interpFlat] at $hne:ident ⊢))
    monoLoop hne recCall 8

end DetTacticImpl

end

end LeanQbe.T
