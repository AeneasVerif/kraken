/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateMulDiv
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateMulDivSpec
public import
  LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S.AgateMulDivRefinement
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Link: Declarative Quartz `qAgateMulDiv` ⊑ Pure Architectural `stepMulDivSpec`

Links our upgraded declarative `qAgateMulDiv` (`accHi + n4 * aMag`, `natAbs`, `-(accHi ++ accLo)`,
`-rawWord`, `geDiv`) directly to `mulDivStep` (`AgateMulDivRefinement`) and therefore to the
`12`-line pure architectural `stepMulDivSpec` (`AgateMulDivSpec`):

- `qAgateMulDiv_eq_mulDivStep` (`#assert_std3`): exact 1-step equality for all `(st, inp)`.
- `qAgateMulDiv_refines_spec` (`#assert_std3`): **end-to-end multi-cycle sequential refinement**
  directly from compiled Quartz `qAgateMulDiv.interp` to `stepMulDivSpec` across all `2^64`
  operand pairs `(opA, opB)` and all 10 `RV32M + Zbc` operations!
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
open LeanQbe.T.Examples.Quartz.Agate LeanQbe.T.Examples.Quartz

public section

/-- Iterate the compiled Quartz `qAgateMulDiv` for `k` active cycles (`rstN = 1, start = 0`). -/
def runQuartzMulDiv (stQ : AgateMulDivState.qtype.interp) : Nat → AgateMulDivState.qtype.interp
  | 0     => stQ
  | k + 1 =>
    let inp : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    ((qAgateMulDiv (var := QType.interp) (fn := QType.interpFn)).interp
      (runQuartzMulDiv stQ k, inp.toQ)).1

private theorem bv1_cases' (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h := b.isLt
  cases hn : b.toNat with
  | zero => left; exact BitVec.eq_of_toNat_eq (by simpa using hn)
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    right; exact BitVec.eq_of_toNat_eq (by simpa using hn)

private theorem bv1_ne0_eq_eq1 (b : BitVec 1) : (b != 0#1) = (b == 1#1) := by
  rcases bv1_cases' b with rfl | rfl <;> rfl

private theorem bv1_not_eq_ofBool (b : BitVec 1) :
    (~~~b) = BitVec.ofBool (!(b == 1#1)) := by
  rcases bv1_cases' b with rfl | rfl <;> rfl

private theorem bv1_and_eq_ofBool (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a == 1#1) && (b == 1#1)) := by
  rcases bv1_cases' a with rfl | rfl <;> rcases bv1_cases' b with rfl | rfl <;> rfl

private theorem bv1_or_eq_ofBool (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a == 1#1) || (b == 1#1)) := by
  rcases bv1_cases' a with rfl | rfl <;> rcases bv1_cases' b with rfl | rfl <;> rfl

private theorem bv1_xor_eq_ofBool (a b : BitVec 1) :
    (a ^^^ b) = BitVec.ofBool ((a == 1#1) ^^ (b == 1#1)) := by
  rcases bv1_cases' a with rfl | rfl <;> rcases bv1_cases' b with rfl | rfl <;> rfl

private theorem bv1_ofBool_eq1 (c : Bool) : (BitVec.ofBool c == 1#1) = c := by
  cases c <;> rfl

private theorem bv1_ofBool_ne0 (c : Bool) : (BitVec.ofBool c != 0#1) = c := by
  cases c <;> rfl

private theorem bv1_eq_ofBool_eq1 (b : BitVec 1) : BitVec.ofBool (b == 1#1) = b := by
  rcases bv1_cases' b with rfl | rfl <;> rfl

private theorem default_muldiv_eq :
    (AgateMulDivState.ofQ (QType.default AgateMulDivState.qtype)).toQ =
    QType.default AgateMulDivState.qtype := rfl

private theorem peel_letE {t u : AType} (h : String) (a : AExpr t) (b : AEExpr u)
    (envV : AVarEnv) (v : t.interp) (hv : a.interp envV [] = v) :
    (AEExpr.letE h a b).interp envV [] = b.interp (⟨t, v⟩ :: envV) [] := by
  simp only [AEExpr.interp, hv]

private theorem peel_bind {t u : AType} (h : String) (a : AEExpr t) (b : AEExpr u)
    (envV : AVarEnv) (v : t.interp) (hv : a.interp envV [] = v) :
    (AEExpr.bind h a b).interp envV [] = b.interp (⟨t, v⟩ :: envV) [] := by
  simp only [AEExpr.interp, hv]

private theorem bv1_ofBool_true' : BitVec.ofBool true = 1#1 := rfl
private theorem bv1_ofBool_ite (c a b : Bool) :
    (if c = true then BitVec.ofBool a else BitVec.ofBool b) =
    BitVec.ofBool (if c = true then a else b) := by cases c <;> rfl
private theorem bv1_ite_to_bool {α : Type} (c : Bool) (t f : α) :
    (if (BitVec.ofBool c == 1#1) = true then t else f) = if c = true then t else f := by
  cases c <;> rfl

/-! ### Declarative-to-Microarchitectural Arithmetic Equivalence Identities (`<= std3`) -/

private theorem bv32_toInt_lt0_eq_bit31 (x : BitVec 32) :
    decide (x.toInt < Int.ofNat 0) = (x.extractLsb' 31 1 == 1#1) := by
  have hbit : (x.extractLsb' 31 1 == 1#1) = x.msb := by
    have h0 : (x.extractLsb' 31 1).getLsbD 0 = x.msb := by
      simp [BitVec.msb_eq_getLsbD_last]
    rcases bv1_cases' (x.extractLsb' 31 1) with he | he
    · rw [he] at h0 ⊢; simp at h0; simp [h0]
    · rw [he] at h0 ⊢; simp at h0; simp [h0]
  rw [hbit, BitVec.toInt_eq_msb_cond]
  have hlt := x.isLt
  cases x.msb <;> simp <;> omega

private theorem bv32_natAbs_eq_abs (sgn : Bool) (x : BitVec 32) :
    (if sgn = true then BitVec.ofNat 32 x.toInt.natAbs else x) =
    (if (sgn && (x.extractLsb' 31 1 == 1#1)) = true then BitVec.ofInt 32 (-x.toInt) else x) := by
  cases sgn
  · simp
  · simp only [Bool.true_and, ↓reduceIte]
    have h0' : decide (x.toInt < Int.ofNat 0) = (x.extractLsb' 31 1 == 1#1) :=
      bv32_toInt_lt0_eq_bit31 x
    rw [← h0']
    apply BitVec.eq_of_toNat_eq
    have hlt := x.isLt
    rw [BitVec.toInt_eq_msb_cond]
    cases x.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
      have hge : ¬((x.toNat : Int) < Int.ofNat 0) := by change ¬((x.toNat : Int) < 0); omega
      simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    · simp only [↓reduceIte]
      have hlt0 : (x.toNat : Int) - (2 ^ 32 : Nat) < Int.ofNat 0 := by
        change (x.toNat : Int) - (2 ^ 32 : Nat) < 0; omega
      simp only [decide_eq_true hlt0, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      have hna : ((x.toNat : Int) - (2 ^ 32 : Nat)).natAbs = 2 ^ 32 - x.toNat := by omega
      rw [hna]
      have hmod : ((-( (x.toNat : Int) - (2 ^ 32 : Nat) )) % (2 ^ 32 : Nat)).toNat =
                  (2 ^ 32 - x.toNat) % 2 ^ 32 := by omega
      exact hmod.symm

private theorem bv4_decomp' (n4 : BitVec 4) :
    n4.toNat =
      (if (n4.extractLsb' 0 1 == 1#1) = true then 1 else 0) +
      (if (n4.extractLsb' 1 1 == 1#1) = true then 2 else 0) +
      (if (n4.extractLsb' 2 1 == 1#1) = true then 4 else 0) +
      (if (n4.extractLsb' 3 1 == 1#1) = true then 8 else 0) := by
  revert n4; decide

private theorem bv36_mul_nat_eq_pp (h m : BitVec 32) (n4 : BitVec 4) :
    BitVec.ofNat 36 (h.toNat + n4.toNat * m.toNat) =
    BitVec.ofNat 36 (h.toNat
      + (if (n4.extractLsb' 0 1 == 1#1) = true then m.toNat else 0)
      + (if (n4.extractLsb' 1 1 == 1#1) = true then 2 * m.toNat else 0)
      + (if (n4.extractLsb' 2 1 == 1#1) = true then 4 * m.toNat else 0)
      + (if (n4.extractLsb' 3 1 == 1#1) = true then 8 * m.toNat else 0)) := by
  congr 1
  rw [bv4_decomp' n4]
  split <;> split <;> split <;> split <;> omega

private theorem geDiv_range_eq_not_sub33_bit32 (trialN aMagN : Nat)
    (ht : trialN < 2 ^ 33) (hm : aMagN < 2 ^ 32) :
    (decide (aMagN ≤ trialN) && decide (trialN < aMagN + 0x100000000)) =
    !((BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))).extractLsb' 32 1 == 1#1) := by
  have hbit : ((BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))).extractLsb' 32 1 == 1#1) =
              decide (((BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))).toNat) ≥ 2 ^ 32) := by
    have hto := BitVec.extractLsb'_toNat (x :=
      BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))) 32 1
    have hlt := (BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))).isLt
    rcases bv1_cases' ((BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))).extractLsb' 32 1) with he
      | he
    · rw [he] at hto ⊢; simp [Nat.shiftRight_eq_div_pow] at hto ⊢; omega
    · rw [he] at hto ⊢; simp [Nat.shiftRight_eq_div_pow] at hto ⊢; omega
  rw [hbit]
  simp only [BitVec.toNat_ofInt]
  have hpow : (0x100000000 : Nat) = 2 ^ 32 := rfl
  rw [hpow]
  by_cases h1 : aMagN ≤ trialN
  · by_cases h2 : trialN < aMagN + 2 ^ 32
    · simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self]
      have hmod : (((trialN : Int) - (aMagN : Int)) % ((2 ^ 33 : Nat) : Int)).toNat =
        trialN - aMagN := by
        omega
      rw [hmod]; simp; omega
    · simp only [decide_eq_true h1, decide_eq_false h2, Bool.and_false]
      have hmod : (((trialN : Int) - (aMagN : Int)) % ((2 ^ 33 : Nat) : Int)).toNat =
        trialN - aMagN := by
        omega
      rw [hmod]; simp; omega
  · simp only [decide_eq_false h1, Bool.false_and]
    have hmod : (((trialN : Int) - (aMagN : Int)) % ((2 ^ 33 : Nat) : Int)).toNat =
                2 ^ 33 + trialN - aMagN := by omega
    rw [hmod]; simp; omega

private theorem divHi_nat_eq_sub33 (trialN aMagN : Nat) (ge : Bool)
    (hge : ge = true → aMagN ≤ trialN) :
    BitVec.ofNat 32 (if ge = true then trialN - aMagN else trialN) =
    if ge = true then (BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))).extractLsb' 0 32
    else BitVec.ofNat 32 trialN := by
  cases ge
  · rfl
  · simp only [↓reduceIte]
    have hle := hge rfl
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt,
      Nat.shiftRight_zero]
    omega

private theorem bv_append32_toNat (a b : BitVec 32) :
    ((a ++ b).cast (Nat.add_comm 32 32) : BitVec 64).toNat = a.toNat * 2 ^ 32 + b.toNat := by
  rw [BitVec.toNat_cast, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
      Nat.shiftLeft_eq]

set_option linter.unusedSimpArgs false in
private theorem done33_eq_carry (isDiv divByZ wantHi f3Hi doNeg : Bool)
    (accHi accLo : BitVec 32) (hdivz_hi : divByZ = true → isDiv = true → f3Hi = true → wantHi =
      true) :
    let rawWord := if wantHi then accHi else accLo
    let isDivZ  := isDiv && divByZ
    let prod64 : BitVec 64 :=
      if doNeg then -((accHi ++ accLo).cast (Nat.add_comm 32 32))
      else (accHi ++ accLo).cast (Nat.add_comm 32 32)
    let mulWord := if wantHi then prod64.extractLsb' 32 32 else prod64.extractLsb' 0 32
    let divWord := if divByZ then (if f3Hi then accHi else 0xFFFFFFFF#32)
                   else if doNeg then -rawWord else rawWord
    let res32   := if isDiv then divWord else mulWord
    let doneCarry := (!isDivZ) && doNeg &&
      (if (!isDiv) && wantHi then (accHi == 0#32) && (accLo == 0#32) else rawWord == 0#32)
    let negCin  := if (!isDiv) && wantHi then accLo == 0#32 else true
    ((BitVec.ofBool doneCarry ++ res32).cast (Nat.add_comm 1 32) : BitVec 33) =
    (if isDivZ && (!f3Hi) then 0x0FFFFFFFF#33
     else if (!isDivZ) && doNeg then BitVec.ofNat 33 ((~~~rawWord).toNat +
       (BitVec.ofBool negCin).toNat)
     else rawWord.setWidth 33) := by
  dsimp only
  have hhi := accHi.isLt; have hlo := accLo.isLt
  have hnot (w : BitVec 32) : (~~~w).toNat = 2 ^ 32 - 1 - w.toNat := @BitVec.toNat_not 32 w
  have hneg32 (w : BitVec 32) : (-w).toNat = (2 ^ 32 - w.toNat) % 2 ^ 32 := BitVec.toNat_neg w
  have happ := bv_append32_toNat accHi accLo
  have hneg64_lo : ((-(accHi ++
    accLo).cast (Nat.add_comm 32 32) : BitVec 64).extractLsb' 0 32).toNat =
      (2 ^ 32 - accLo.toNat) % 2 ^ 32 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_neg, happ]
    by_cases h0 : accLo.toNat = 0
    · rw [h0]; by_cases h1 : accHi.toNat = 0 <;> simp [h1] <;> omega
    · omega
  have hneg64_hi : ((-(accHi ++
    accLo).cast (Nat.add_comm 32 32) : BitVec 64).extractLsb' 32 32).toNat =
      ((2 ^ 32 - 1 - accHi.toNat) + if accLo.toNat = 0 then 1 else 0) % 2 ^ 32 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_neg, happ]
    by_cases h0 : accLo.toNat = 0
    · rw [h0]; by_cases h1 : accHi.toNat = 0 <;> simp [h1] <;> omega
    · simp only [h0, ↓reduceIte]; omega
  have hpos64_lo : (((accHi ++
    accLo).cast (Nat.add_comm 32 32) : BitVec 64).extractLsb' 0 32).toNat =
      accLo.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, happ]; omega
  have hpos64_hi : (((accHi ++
    accLo).cast (Nat.add_comm 32 32) : BitVec 64).extractLsb' 32 32).toNat =
      accHi.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, happ]; omega
  have hcarry33 (c : Bool) (r : BitVec 32) :
      ((BitVec.ofBool c ++ r).cast (Nat.add_comm 1 32) : BitVec 33).toNat =
      (if c = true then 2 ^ 32 else 0) + r.toNat := by
    rw [BitVec.toNat_cast, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt r.isLt,
        Nat.shiftLeft_eq]
    cases c <;> simp
  have hbeq (w : BitVec 32) : (w == 0#32) = decide (w.toNat = 0) := by
    by_cases hz : w.toNat = 0
    · have hw : w = 0#32 := BitVec.eq_of_toNat_eq hz; subst hw; rfl
    · have hne : w ≠ 0#32 := fun h => hz (by subst h; rfl)
      simp [beq_eq_false_iff_ne.mpr hne, hz]
  apply BitVec.eq_of_toNat_eq
  cases isDiv <;> cases divByZ <;> cases f3Hi <;> cases wantHi <;> cases doNeg <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hcarry33, BitVec.toNat_ofBool, Bool.toNat_true,
      Bool.toNat_false, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hnot, hneg32,
      hneg64_lo, hneg64_hi, hpos64_lo, hpos64_hi, hbeq]
  all_goals
    first
    | omega
    | (have := hdivz_hi rfl rfl rfl; cases this)
    | (by_cases h1 : accHi.toNat = 0 <;> by_cases h2 : accLo.toNat = 0 <;>
       simp [h1, h2] <;> omega)

local macro "step_let_interp" : tactic =>
  `(tactic| simp only [AExpr.interp, QBinop.interp, QUnop.interp, AShiftKind.eval,
    QPath.get, QPath.plug, List.cons_append, List.nil_append, QType.structGetAt,
    lookupAVar, ↓reduceDIte, AgateMulDivState.toQ, AgateMulDivIn.toQ,
    AgateMulDivState.qtype, AgateMulDivIn.qtype])

local macro "step_let" v:term : tactic =>
  `(tactic| rw [peel_letE _ _ _ _ $v (by
    step_let_interp
    all_goals try simp only [bv1_ne0_eq_eq1, bv1_not_eq_ofBool, bv1_and_eq_ofBool,
      bv1_or_eq_ofBool, bv1_xor_eq_ofBool, bv1_ofBool_eq1, bv1_ofBool_ne0, bv1_eq_ofBool_eq1,
      bv1_ofBool_true', bv1_ofBool_ite, bv1_ite_to_bool, default_muldiv_eq]
    all_goals try rfl)])

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4096 in set_option maxHeartbeats 750000 in
/-- Exact 1-step equivalence between compiled declarative `qAgateMulDiv` and `mulDivStep`. -/
theorem qAgateMulDiv_eq_mulDivStep (st : AgateMulDivState) (inp : AgateMulDivIn) :
    (qAgateMulDiv (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ) =
    ((mulDivStep st inp).1.toQ, (mulDivStep st inp).2) := by
  rw [qAgateMulDiv_sound]
  let stIsClm := inp.isClmul == 1#1
  let stIsDiv := (!stIsClm) && (inp.f3.extractLsb' 2 1 == 1#1)
  let f3LoIn  := inp.f3.extractLsb' 0 2
  let sgnA    := (!stIsClm) && (if stIsDiv then !(inp.f3.extractLsb' 0 1 == 1#1)
                                else (f3LoIn == 1#2) || (f3LoIn == 2#2))
  let sgnB    := (!stIsClm) && (if stIsDiv then !(inp.f3.extractLsb' 0 1 == 1#1)
                                else f3LoIn == 1#2)
  let aNeg    := sgnA && (inp.opA.extractLsb' 31 1 == 1#1)
  let bNeg    := sgnB && (inp.opB.extractLsb' 31 1 == 1#1)
  let aAbs    := if aNeg then BitVec.ofInt 32 (-inp.opA.toInt) else inp.opA
  let bAbs    := if bNeg then BitVec.ofInt 32 (-inp.opB.toInt) else inp.opB
  let divZ    := stIsDiv && (inp.opB == 0#32)
  let n4      := st.accLo.extractLsb' 0 4
  let aMagN   := st.aMag.toNat
  let aMag36  := st.aMag.setWidth 36
  let clmSum36 := st.accHi.setWidth 36
    ^^^ (if n4.extractLsb' 0 1 == 1#1 then aMag36 else 0#36)
    ^^^ (if n4.extractLsb' 1 1 == 1#1 then aMag36 <<< 1 else 0#36)
    ^^^ (if n4.extractLsb' 2 1 == 1#1 then aMag36 <<< 2 else 0#36)
    ^^^ (if n4.extractLsb' 3 1 == 1#1 then aMag36 <<< 3 else 0#36)
  let mulSum36Plain := BitVec.ofNat 36 (st.accHi.toNat
    + (if n4.extractLsb' 0 1 == 1#1 then aMagN else 0)
    + (if n4.extractLsb' 1 1 == 1#1 then 2 * aMagN else 0)
    + (if n4.extractLsb' 2 1 == 1#1 then 4 * aMagN else 0)
    + (if n4.extractLsb' 3 1 == 1#1 then 8 * aMagN else 0))
  let mulSum36 := if st.isClmul == 1#1 then clmSum36 else mulSum36Plain
  let mulHi'   := mulSum36.extractLsb' 4 32
  let mulLo'   := ((mulSum36.extractLsb' 0 4 ++
    st.accLo.extractLsb' 4 28).cast (by omega) : BitVec 32)
  let trialN   := 2 * st.accHi.toNat + (st.accLo.extractLsb' 31 1).toNat
  let sub33    := BitVec.ofInt 33 ((trialN : Int) - (aMagN : Int))
  let geDiv    := !(sub33.extractLsb' 32 1 == 1#1)
  let divHi'   := if geDiv then sub33.extractLsb' 0 32 else BitVec.ofNat 32 trialN
  let divLo'   := ((st.accLo.extractLsb' 0 31 ++ BitVec.ofBool geDiv).cast (by omega) : BitVec 32)
  let cntN     := st.cnt.toNat
  let cntZero  := cntN == 0
  let wantHi   := if (st.isClmul == 1#1) || (st.isDiv == 1#1)
                  then st.f3Lo.extractLsb' 1 1 == 1#1 else st.f3Lo != 0#2
  let rawWord  := if wantHi then st.accHi else st.accLo
  let doNeg    := (!(st.isClmul == 1#1)) &&
                  (if (st.isDiv == 1#1) && (st.f3Lo.extractLsb' 1 1 == 1#1)
                   then st.remNeg == 1#1 else st.negOut == 1#1)
  let negCin   := if (!(st.isDiv == 1#1)) && wantHi then st.accLo == 0#32 else true
  let isDivZ   := (st.isDiv == 1#1) && (st.divByZero == 1#1)
  let done33   := if isDivZ && (!(st.f3Lo.extractLsb' 1 1 == 1#1)) then 0x0FFFFFFFF#33
                  else if (!isDivZ) && doNeg
                    then BitVec.ofNat 33 ((~~~rawWord).toNat + (BitVec.ofBool negCin).toNat)
                  else rawWord.setWidth 33
  let stNext : AgateMulDivState :=
    if !(inp.rstN == 1#1) then AgateMulDivState.ofQ (QType.default _)
    else if st.busy == 1#1 then
      { st with
        busy  := BitVec.ofBool (!cntZero)
      , cnt   := if cntN == 0 then st.cnt else BitVec.ofNat 6 (cntN - 1)
      , accHi := if cntZero || isDivZ then st.accHi else if st.isDiv == 1#1 then divHi' else mulHi'
      , accLo := if cntZero then st.accLo else if st.isDiv == 1#1 then divLo' else mulLo' }
    else if inp.start == 1#1 then
      { busy := 1#1, cnt := if stIsDiv then 32#6 else 8#6, f3Lo := f3LoIn
      , negOut := BitVec.ofBool (aNeg ^^ bNeg), remNeg := BitVec.ofBool aNeg
      , divByZero := BitVec.ofBool divZ, isDiv := BitVec.ofBool stIsDiv
      , isClmul := BitVec.ofBool stIsClm, aMag := bAbs
      , accHi := if divZ then inp.opA else 0#32, accLo := aAbs }
    else st
  let out33 := if cntZero then done33 else if st.isDiv == 1#1 then sub33
    else mulSum36.extractLsb' 0 33
  change aMulDiv.interp [] (st.toQ, inp.toQ) = (stNext.toQ, out33)
  unfold aMulDiv AFns.interp
  step_let st.toQ
  step_let inp.toQ
  step_let inp.isClmul
  step_let (BitVec.ofBool stIsDiv)
  step_let f3LoIn
  step_let (BitVec.ofBool sgnA)
  step_let (BitVec.ofBool sgnB)
  rw [peel_letE _ _ _ _ (BitVec.ofBool aNeg) (by
    simp only [AExpr.interp, QBinop.interp, QPath.get, QPath.plug, List.cons_append,
      List.nil_append, QType.structGetAt, lookupAVar, ↓reduceDIte, AgateMulDivIn.toQ,
      AgateMulDivIn.qtype, bv1_and_eq_ofBool, bv1_ofBool_eq1, bv32_toInt_lt0_eq_bit31]; rfl)]
  rw [peel_letE _ _ _ _ (BitVec.ofBool bNeg) (by
    simp only [AExpr.interp, QBinop.interp, QPath.get, QPath.plug, List.cons_append,
      List.nil_append, QType.structGetAt, lookupAVar, ↓reduceDIte, AgateMulDivIn.toQ,
      AgateMulDivIn.qtype, bv1_and_eq_ofBool, bv1_ofBool_eq1, bv32_toInt_lt0_eq_bit31]; rfl)]
  rw [peel_letE _ _ _ _ aAbs (by
    simp only [AExpr.interp, QPath.get, QPath.plug, List.cons_append, List.nil_append,
      QType.structGetAt, lookupAVar, ↓reduceDIte, AgateMulDivIn.toQ, AgateMulDivIn.qtype,
      bv1_ofBool_ne0]
    exact bv32_natAbs_eq_abs sgnA inp.opA)]
  rw [peel_letE _ _ _ _ bAbs (by
    simp only [AExpr.interp, QPath.get, QPath.plug, List.cons_append, List.nil_append,
      QType.structGetAt, lookupAVar, ↓reduceDIte, AgateMulDivIn.toQ, AgateMulDivIn.qtype,
      bv1_ofBool_ne0]
    exact bv32_natAbs_eq_abs sgnB inp.opB)]
  step_let (BitVec.ofBool divZ)
  step_let n4
  step_let aMagN
  step_let aMag36
  step_let clmSum36
  rw [peel_letE _ _ _ _ mulSum36 (by
    simp only [AExpr.interp, QPath.get, QPath.plug, List.cons_append, List.nil_append,
      QType.structGetAt, lookupAVar, ↓reduceDIte, AgateMulDivState.toQ, AgateMulDivState.qtype,
      bv1_ne0_eq_eq1]
    rw [bv36_mul_nat_eq_pp st.accHi st.aMag n4])]
  step_let mulHi'
  step_let mulLo'
  step_let trialN
  rw [peel_letE _ _ _ _ (BitVec.ofBool geDiv) (by
    simp only [AExpr.interp, QBinop.interp, lookupAVar, ↓reduceDIte, bv1_and_eq_ofBool,
      bv1_ofBool_eq1]
    have ht : trialN < 2 ^ 33 := by
      have := st.accHi.isLt; have := (st.accLo.extractLsb' 31 1).isLt; omega
    rw [geDiv_range_eq_not_sub33_bit32 trialN aMagN ht st.aMag.isLt])]
  rw [peel_letE _ _ _ _ divHi' (by
    simp only [AExpr.interp, lookupAVar, ↓reduceDIte, bv1_ofBool_ne0]
    apply divHi_nat_eq_sub33 trialN aMagN geDiv
    intro hge
    have ht : trialN < 2 ^ 33 := by
      have := st.accHi.isLt; have := (st.accLo.extractLsb' 31 1).isLt; omega
    have h1 := geDiv_range_eq_not_sub33_bit32 trialN aMagN ht st.aMag.isLt
    change (decide (aMagN ≤ trialN) && decide (trialN < aMagN + 0x100000000)) = geDiv at h1
    rw [hge] at h1
    have h2 := (Bool.and_eq_true _ _).mp h1
    exact of_decide_eq_true h2.1)]
  step_let divLo'
  step_let cntN
  step_let (BitVec.ofBool cntZero)
  rw [peel_letE _ _ _ _ (BitVec.ofBool wantHi) (by
    simp only [AExpr.interp, QBinop.interp, QUnop.interp, QPath.get, QPath.plug,
      List.cons_append, List.nil_append, QType.structGetAt, lookupAVar, ↓reduceDIte,
      AgateMulDivState.toQ, AgateMulDivState.qtype,
      bv1_ne0_eq_eq1, bv1_not_eq_ofBool, bv1_or_eq_ofBool, bv1_ofBool_eq1, bv1_ofBool_ne0]
    cases hc : (st.isClmul == 1#1 || st.isDiv == 1#1) <;>
      simp only [wantHi, hc, ↓reduceIte, Bool.false_eq_true, bne, bv1_eq_ofBool_eq1])]
  step_let rawWord
  rw [peel_letE _ _ _ _ (BitVec.ofBool doNeg) (by
    simp only [AExpr.interp, QBinop.interp, QUnop.interp, QPath.get, QPath.plug,
      List.cons_append, List.nil_append, QType.structGetAt, lookupAVar, ↓reduceDIte,
      AgateMulDivState.toQ, AgateMulDivState.qtype,
      bv1_ne0_eq_eq1, bv1_not_eq_ofBool, bv1_and_eq_ofBool, bv1_ofBool_eq1, bv1_ofBool_ne0]
    cases hc : (st.isDiv == 1#1 && st.f3Lo.extractLsb' 1 1 == 1#1) <;>
      simp only [doNeg, hc, ↓reduceIte, Bool.false_eq_true, bv1_eq_ofBool_eq1])]
  step_let (BitVec.ofBool isDivZ)
  let prod64 : BitVec 64 :=
    if doNeg then -((st.accHi ++ st.accLo).cast (Nat.add_comm 32 32))
    else (st.accHi ++ st.accLo).cast (Nat.add_comm 32 32)
  step_let prod64
  let mulWord := if wantHi then prod64.extractLsb' 32 32 else prod64.extractLsb' 0 32
  step_let mulWord
  let divWord := if st.divByZero == 1#1 then (if st.f3Lo.extractLsb' 1 1 == 1#1 then st.accHi
    else 0xFFFFFFFF#32)
                 else if doNeg then -rawWord else rawWord
  step_let divWord
  let res32 := if st.isDiv == 1#1 then divWord else mulWord
  step_let res32
  let doneCarry := (!isDivZ) && doNeg &&
    (if (!(st.isDiv == 1#1)) && wantHi then (st.accHi == 0#32) && (st.accLo == 0#32)
     else rawWord == 0#32)
  rw [peel_letE _ _ _ _ (BitVec.ofBool doneCarry) (by
    simp only [AExpr.interp, QBinop.interp, QUnop.interp, QPath.get, QPath.plug,
      List.cons_append, List.nil_append, QType.structGetAt, lookupAVar, ↓reduceDIte,
      AgateMulDivState.toQ, AgateMulDivState.qtype,
      bv1_ne0_eq_eq1, bv1_not_eq_ofBool, bv1_and_eq_ofBool, bv1_ofBool_eq1, bv1_ofBool_ne0,
      bv1_ofBool_ite, doneCarry, Bool.and_assoc])]
  rw [peel_letE _ _ _ _ done33 (by
    simp only [AExpr.interp, QBinop.interp, lookupAVar, ↓reduceDIte]
    exact done33_eq_carry (st.isDiv == 1#1) (st.divByZero == 1#1)
      wantHi (st.f3Lo.extractLsb' 1 1 == 1#1) doNeg st.accHi st.accLo
      (by intro _ hd hf; simp only [wantHi, hd, Bool.or_true, ↓reduceIte, hf]))]
  rw [peel_bind _ _ _ _ stNext.toQ (by
    simp only [AEExpr.interp, AExpr.interp, AExpr.shift, QBinop.interp, QUnop.interp,
      QPath.get, QPath.upd, QPath.plug, List.cons_append, List.nil_append,
      QType.structGetAt, QType.structUpdAt, lookupAVar, ↓reduceDIte,
      AgateMulDivState.toQ, AgateMulDivIn.toQ, AgateMulDivState.qtype, AgateMulDivIn.qtype,
      bv1_ne0_eq_eq1, bv1_not_eq_ofBool, bv1_and_eq_ofBool, bv1_or_eq_ofBool, bv1_xor_eq_ofBool,
      bv1_ofBool_eq1, bv1_ofBool_ne0, bv1_eq_ofBool_eq1, bv1_ofBool_true', bv1_ofBool_ite,
      bv1_ite_to_bool, default_muldiv_eq, stNext]
    cases (inp.rstN == 1#1) <;> cases (st.busy == 1#1) <;> cases (inp.start == 1#1) <;>
      simp [AgateMulDivState.ofQ, bv1_eq_ofBool_eq1, stIsClm])]
  step_let out33
  simp only [AEExpr.interp, AExpr.interp, QBinop.interp, lookupAVar, ↓reduceDIte]

/-- Active-cycle correspondence between compiled Quartz `qAgateMulDiv` and `runMulDivActive`. -/
theorem runQuartzMulDiv_eq (st : AgateMulDivState) (k : Nat) :
    runQuartzMulDiv st.toQ k = (runMulDivActive st k).toQ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runQuartzMulDiv, runMulDivActive, ih, qAgateMulDiv_eq_mulDivStep]

/-- **End-to-End Compiled-Quartz Refinement Theorem (`<= std3`, zero gaps):**
Directly links our compiled declarative Quartz `qAgateMulDiv` (`accHi + n4 * aMag`, `natAbs`,
`-(accHi ++ accLo)`, `-rawWord`) to the `12`-line pure architectural `stepMulDivSpec` across
all `2^64` operand pairs `(opA, opB)` and all 10 `RV32M + Zbc` operations! -/
theorem qAgateMulDiv_refines_spec (st0 : AgateMulDivState) (hIdle : st0.busy = 0#1)
    (isClmul : Bool) (f3 : BitVec 3) (opA opB : BitVec 32) :
    let lat := (rvMulDivLatency isClmul f3).toNat
    let startIn : AgateMulDivIn :=
      { rstN := 1#1, start := 1#1, isClmul := BitVec.ofBool isClmul
      , f3 := f3, opA := opA, opB := opB }
    let idleIn : AgateMulDivIn :=
      { rstN := 1#1, start := 0#1, isClmul := 0#1, f3 := 0#3, opA := 0#32, opB := 0#32 }
    let qStart := ((qAgateMulDiv (var := QType.interp) (fn := QType.interpFn)).interp
      (st0.toQ, startIn.toQ)).1
    let stSpec0 := (stepMulDivSpec {} true true isClmul f3 opA opB).1
    (∀ k ≤ lat,
      let qk := AgateMulDivState.ofQ (runQuartzMulDiv qStart k)
      qk.busy = BitVec.ofBool (runSpecActive stSpec0 k).busy ∧
      qk.cnt  = (runSpecActive stSpec0 k).cnt) ∧
    let (qDone, outDone) := (qAgateMulDiv (var := QType.interp) (fn := QType.interpFn)).interp
      (runQuartzMulDiv qStart lat, idleIn.toQ)
    let (spDone, spOut) :=
      stepMulDivSpec (runSpecActive stSpec0 lat) true false false 0#3 0#32 0#32
    (AgateMulDivState.ofQ qDone).busy = BitVec.ofBool spDone.busy ∧
    outDone.extractLsb' 0 32 = spOut := by
  have href := mulDiv_refines_spec st0 hIdle isClmul f3 opA opB
  have hofTo : ∀ s : AgateMulDivState, AgateMulDivState.ofQ s.toQ = s := fun s => by cases s; rfl
  simp only [qAgateMulDiv_eq_mulDivStep, runQuartzMulDiv_eq, hofTo]
  exact href

#assert_std3 qAgateMulDiv_eq_mulDivStep
#assert_std3 runQuartzMulDiv_eq
#assert_std3 qAgateMulDiv_refines_spec
end
end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.Configurations.S
