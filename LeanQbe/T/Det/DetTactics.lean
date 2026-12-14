/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatInterp
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.BitVec
public import LeanQbe.T.Logic.PeelTactics
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
import LeanQbe.T.Logic.FrameCalc.WnfTactics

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
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := LeanQbe.T.bv64_mul8_eq_ofNat i

@[scoped grind =] theorem bv64_shift_add (b1 b2 off : BitVec 64) :
    (b1 + off) + (b2 - b1) = b2 + off := by
  wnf_omega

@[scoped grind =] theorem bv64_add_delta_sub_delta (x d : BitVec 64) : (x + d) - d = x :=
  BitVec.add_sub_cancel x d

@[scoped grind =] theorem bv64_sub_cancel_delta {a₁ b₁ δ : BitVec 64} :
    (a₁ + δ) - (b₁ + δ) = a₁ - b₁ := by
  wnf_omega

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

fc_recipe! flatStepMonoInitR (hne) := "try dsimp only [LeanQbe.T.interpFlat] at $hne ⊢"
fc_recipe! flatStepMonoLeafR (hne rec) := "try (first | rfl | exact ($rec) $hne)"
fc_recipe! flatStepMonoInterpR (eq hne rec) := "
  try (first
  | (rw [$eq] at $hne; exact False.elim ($hne rfl))
  | (have hc2 := ($rec) (by rw [$eq]; intro hc'; cases hc');
     rw [hc2]; dsimp only; rw [$eq]; done)
  | (rw [$eq] at $hne;
     have hc2 := ($rec) (by rw [$eq]; intro hc'; cases hc');
     rw [hc2, $eq]; dsimp only at $hne ⊢;
     exact ($rec) $hne))"
fc_recipe! flatStepMonoOtherR (eq hne) := "
  try ((try rw [$eq] at $hne) <;> (try rw [$eq]) <;> (try dsimp only at $hne ⊢) <;>
    (try simp only [Option.bind_eq_bind, Option.bind_some, Option.none_bind] at $hne ⊢))
  try (first | rfl | exact False.elim ($hne rfl))"

syntax (name := flatStepMonoSyntax) "flat_step_mono" ident term : tactic

end

meta section

namespace DetTacticImpl

open Lean Meta Elab Tactic PeelTacticImpl

private def runDetRecipe (nm : Name) (args : Array Syntax := #[]) : TacticM Unit :=
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl (mkIdent nm) args

private partial def monoLoop (hneStx recStx : Syntax) : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
    let g :: tail ← getGoals | return ()
    let some decl ← g.withContext do return (← getLCtx).findFromUserName? hneStx.getId | return ()
    let (hTy, gTy) ← g.withContext do
      return (← instantiateMVars decl.type, ← instantiateMVars (← g.getType))
    let mut found? ← g.withContext do findStuckScrut? hTy
    if found?.isNone then found? ← g.withContext do findStuckScrut? gTy
    match found? with
    | none => runDetRecipe `LeanQbe.T.flatStepMonoLeafR #[hneStx, recStx]
    | some (_, true) =>
      let some newGs ← splitTarget? g | return ()
      let mut out : List MVarId := []
      for ng in newGs do setGoals [ng]; monoLoop hneStx recStx fuel; out := out ++ (← getGoals)
      setGoals (out ++ tail)
    | some (scrut, false) =>
      let scrutTy ← g.withContext do whnfCore (← inferType scrut)
      let eqName := Name.mkSimple s!"_hm_{fuel}"
      let eqStx := mkIdent eqName
      let (fvs, g1) ← g.generalize #[{ expr := scrut, hName? := some eqName }]
      let sgs : List MVarId ←
        if scrutTy.isAppOfArity ``Decidable 1 then
          pure ((← g1.induction fvs[0]! ``Decidable.falseTrueCases).toList.map (·.mvarId))
        else
          pure ((← g1.cases fvs[0]!).toList.map (·.mvarId))
      let isInterp := scrutTy.isAppOfArity ``LeanQbe.T.InterpResult 1
      let mut out : List MVarId := []
      for sg in sgs do
        setGoals [sg]
        if isInterp then
          runDetRecipe `LeanQbe.T.flatStepMonoInterpR #[eqStx, hneStx, recStx]
          out := out ++ (← getGoals)
        else
          runDetRecipe `LeanQbe.T.flatStepMonoOtherR #[eqStx, hneStx]
          for rg in ← getGoals do
            setGoals [rg]; monoLoop hneStx recStx fuel; out := out ++ (← getGoals)
      setGoals (out ++ tail)

@[tactic flatStepMonoSyntax] public def evalFlatStepMono : Tactic := fun stx => do
  runDetRecipe `LeanQbe.T.flatStepMonoInitR #[stx[1]]
  monoLoop stx[1] stx[2] 8

end DetTacticImpl

end

end LeanQbe.T
