module

public import LeanQbe.T.Examples.GrindCheckers.Field.Program
public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64Proofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64EvalProofs
import LeanQbe.T.Ops
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Loop

/-!
# Top-level verification of `frat_i64_eval_expr` and `frat_eval_i64`

Completes the remaining RPN tags (`11, 0/1, 2/3, 6/7`), proves the loop invariant theorem
`frat_i64_eval_expr_wp`, and verifies the fast `i64` two-sided checker `frat_eval_i64_wp`.
-/

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 1. `runRpnRat` Modulo Helper & Call Combinator -/

private theorem nat_mod_land_mask64 {s rem : Nat} (hrem : 1 ≤ rem) :
    (s % 2 ^ (64 * rem)) &&& mask64 = s &&& mask64 := by
  have hdvd : 2 ^ 64 ∣ 2 ^ (64 * rem) := Nat.pow_dvd_pow 2 (by omega)
  rw [show mask64 = 2 ^ 64 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd s hdvd

private theorem nat_mod_shift_sub {s rem k : Nat} (hk : k ≤ rem) :
    (s % 2 ^ (64 * rem)) >>> (64 * k) = (s >>> (64 * k)) % 2 ^ (64 * (rem - k)) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 64 * rem = 64 * k + 64 * (rem - k) by omega, Nat.pow_add]
  let A := 2 ^ (64 * k)
  let B := 2 ^ (64 * (rem - k))
  have hA : 0 < A := Nat.two_pow_pos _
  have hB : 0 < B := Nat.two_pow_pos _
  have hq : s / A = B * (s / (A * B)) + (s / A) % B := by
    have h := (Nat.div_add_mod (s / A) B).symm
    rwa [Nat.div_div_eq_div_mul, Nat.mul_comm _ B, Nat.mul_comm B A] at h
  have hs : s = A * B * (s / (A * B)) + (A * ((s / A) % B) + s % A) := by
    calc
      s = A * (s / A) + s % A := (Nat.div_add_mod s A).symm
      _ = A * (B * (s / (A * B)) + (s / A) % B) + s % A := congrArg (fun x => A * x + s % A) hq
      _ = A * B * (s / (A * B)) + (A * ((s / A) % B) + s % A) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hr : A * ((s / A) % B) + s % A < A * B := by
    have h1 : (s / A) % B + 1 ≤ B := Nat.mod_lt _ hB
    have h2 : s % A < A := Nat.mod_lt _ hA
    calc
      A * ((s / A) % B) + s % A < A * ((s / A) % B) + A := Nat.add_lt_add_left h2 _
      _ = A * ((s / A) % B + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ A * B := Nat.mul_le_mul_left A h1
  have h1 : (A * B * (s / (A * B)) + (A * ((s / A) % B) + s % A)) % (A * B) =
      A * ((s / A) % B) + s % A := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hmod : s % (A * B) = A * ((s / A) % B) + s % A :=
    (congrArg (· % (A * B)) hs).trans h1
  change s % (A * B) / A = (s / A) % B
  rw [hmod, Nat.add_comm, Nat.mul_comm A, Nat.add_mul_div_right _ _ hA,
    Nat.div_eq_of_lt (Nat.mod_lt _ hA), Nat.zero_add]

private theorem nat_mod_low_le {s rem k : Nat} (hk : k ≤ rem) :
    (s % 2 ^ (64 * rem)) % 2 ^ (64 * k) = s % 2 ^ (64 * k) :=
  Nat.mod_mod_of_dvd s (Nat.pow_dvd_pow 2 (by omega))

private theorem stepRpnRat_tag_default {rem s : Nat} {stk : List Rat}
    (h1 : 1 ≤ rem) (htag : 12 ≤ (s &&& mask64) &&& 255) :
    stepRpnRat rem s stk = none := by
  unfold stepRpnRat
  rw [ite_eq_right (by omega)]
  dsimp only
  match (s &&& mask64) &&& 255, htag with
  | n + 12, _ => rfl

private theorem stepRpnRat_mod_eq_of_lt12 {rem s : Nat} {stk : List Rat}
    (hrem : 1 ≤ rem) (hlt : (s &&& mask64) &&& 255 < 12) :
    (stepRpnRat rem s stk = none → stepRpnRat rem (s % 2 ^ (64 * rem)) stk = none) ∧
    (∀ rem' s' stk', stepRpnRat rem s stk = some (rem', s', stk') →
      stepRpnRat rem (s % 2 ^ (64 * rem)) stk =
        some (rem', s' % 2 ^ (64 * rem'), stk')) := by
  have hw := nat_mod_land_mask64 (s := s) hrem
  have hs1 : (s % 2 ^ (64 * rem)) >>> 64 = (s >>> 64) % 2 ^ (64 * (rem - 1)) := by
    simpa using nat_mod_shift_sub (s := s) (rem := rem) (k := 1) hrem
  unfold stepRpnRat
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [hw]
  generalize htg : (s &&& mask64) &&& 255 = tg at hlt ⊢
  have hcases : tg = 0 ∨ tg = 1 ∨ tg = 2 ∨ tg = 3 ∨ tg = 4 ∨ tg = 5 ∨ tg = 6 ∨ tg = 7 ∨
      tg = 8 ∨ tg = 9 ∨ tg = 10 ∨ tg = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases stk with
    | nil => constructor <;> intro <;> simp_all
    | cons b bs =>
      cases bs with
      | nil => constructor <;> intro <;> simp_all
      | cons a rest =>
        constructor
        · intro hh; simp at hh
        · intro _ _ _ hh; simp at hh; rcases hh with ⟨rfl, rfl, rfl⟩; simp [hs1]
  · cases stk with
    | nil => constructor <;> intro <;> simp_all
    | cons b bs =>
      cases bs with
      | nil => constructor <;> intro <;> simp_all
      | cons a rest =>
        constructor
        · intro hh; simp at hh
        · intro _ _ _ hh; simp at hh; rcases hh with ⟨rfl, rfl, rfl⟩; simp [hs1]
  · cases stk with
    | nil => constructor <;> intro <;> simp_all
    | cons b bs =>
      cases bs with
      | nil => constructor <;> intro <;> simp_all
      | cons a rest =>
        constructor
        · intro hh; simp at hh
        · intro _ _ _ hh; simp at hh; rcases hh with ⟨rfl, rfl, rfl⟩; simp [hs1]
  · cases stk with
    | nil => constructor <;> intro <;> simp_all
    | cons b bs =>
      cases bs with
      | nil => constructor <;> intro <;> simp_all
      | cons a rest =>
        by_cases hb : (b == 0) = true <;> constructor <;> simp [hb, hs1]
  · cases stk with
    | nil => constructor <;> intro <;> simp_all
    | cons a rest =>
      by_cases ha : (a == 0) = true <;> constructor <;> simp [ha, hs1]
  · cases stk with
    | nil => constructor <;> intro <;> simp_all
    | cons a rest =>
      constructor
      · intro hh; simp at hh
      · intro _ _ _ hh; simp at hh; rcases hh with ⟨rfl, rfl, rfl⟩; simp [hs1]
  · by_cases hr1 : rem - 1 < 1
    · simp [hr1]
    · have hs2 := nat_mod_shift_sub (s := s >>> 64) (rem := rem - 1) (k := 1) (by omega)
      have hmw := nat_mod_land_mask64 (s := s >>> 64) (rem := rem - 1) (by omega)
      simp only [hr1, ↓reduceIte, hs1, hmw]
      cases stk with
      | nil => constructor <;> intro <;> simp_all
      | cons a rest =>
        constructor
        · intro hh; simp at hh
        · intro _ _ _ hh; simp at hh; rcases hh with ⟨rfl, rfl, rfl⟩; simpa using hs2
  · by_cases hr1 : rem - 1 < 1
    · simp [hr1]
    · have hs2 : (s >>> 64 % 2 ^ (64 * (rem - 1))) >>> 64 =
          (s >>> 64 >>> 64) % 2 ^ (64 * (rem - 1 - 1)) := by
        simpa using nat_mod_shift_sub (s := s >>> 64) (rem := rem - 1) (k := 1) (by omega)
      have hmw := nat_mod_land_mask64 (s := s >>> 64) (rem := rem - 1) (by omega)
      simp only [hr1, ↓reduceIte, hs1, hmw]
      cases stk with
      | nil => constructor <;> intro <;> simp_all
      | cons a rest =>
        by_cases hc : (decide ((BitVec.ofNat 64 ((s >>> 64) &&& mask64)).toInt < 0) &&
            (a == 0)) = true
        · simp only [hc, ↓reduceIte]
          constructor <;> intro <;> simp_all
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hh; cases hh
          · intro _ _ _ hh; cases hh; simp [hs2]
  · constructor
    · intro hh; simp at hh
    · intro _ _ _ hh; simp at hh; rcases hh with ⟨rfl, rfl, rfl⟩; simp [hs1]
  · by_cases hhi : (s &&& mask64) >>> 24 ≠ 0
    · simp [hhi]
    · simp only [hhi, ↓reduceIte]
      by_cases hnl : rem - 1 < (s &&& mask64) >>> 8 &&& 65535
      · simp [hnl]
      · simp only [hnl, ↓reduceIte]
        constructor
        · intro hh; simp at hh
        · intro _ _ _ hh
          simp at hh; rcases hh with ⟨rfl, rfl, rfl⟩
          rw [hs1, nat_mod_low_le (by omega), nat_mod_shift_sub (by omega)]
  · constructor
    · intro hh; simp at hh
    · intro _ _ _ hh; simp at hh; rcases hh with ⟨rfl, rfl, rfl⟩; simp [hs1]
  · by_cases hhi : (s &&& mask64) >>> 48 ≠ 0
    · simp [hhi]
    · simp only [hhi, ↓reduceIte]
      by_cases hdl : ((s &&& mask64) >>> 32 &&& 65535 == 0 ||
          decide (rem - 1 < ((s &&& mask64) >>> 16 &&& 65535) +
            ((s &&& mask64) >>> 32 &&& 65535))) = true
      · simp [hdl]
      · have hle : ((s &&& mask64) >>> 16 &&& 65535) +
            ((s &&& mask64) >>> 32 &&& 65535) ≤ rem - 1 := by
          exact Classical.byContradiction fun hgt => by
            simp [show rem - 1 < ((s &&& mask64) >>> 16 &&& 65535) +
                ((s &&& mask64) >>> 32 &&& 65535) by omega] at hdl
        simp only [hdl, Bool.false_eq_true, ↓reduceIte, hs1]
        rw [nat_mod_low_le (by omega), nat_mod_shift_sub (by omega),
          nat_mod_low_le (by omega),
          nat_mod_shift_sub (s := s >>> 64 >>> (64 * ((s &&& mask64) >>> 16 &&& 65535)))
            (rem := rem - 1 - ((s &&& mask64) >>> 16 &&& 65535)) (by omega),
          show rem - 1 - ((s &&& mask64) >>> 16 &&& 65535) -
              ((s &&& mask64) >>> 32 &&& 65535) =
            rem - 1 - (((s &&& mask64) >>> 16 &&& 65535) +
              ((s &&& mask64) >>> 32 &&& 65535)) by omega]
        by_cases hd0 : (s >>> 64 >>> (64 * ((s &&& mask64) >>> 16 &&& 65535)) %
            2 ^ (64 * ((s &&& mask64) >>> 32 &&& 65535)) == 0) = true <;>
          simp [hd0]

public theorem runRpnRat_mod (ops rem s : Nat) (stk : List Rat) :
    runRpnRat ops rem (s % 2 ^ (64 * rem)) stk = runRpnRat ops rem s stk := by
  induction ops generalizing rem s stk with
  | zero => rfl
  | succ o ih =>
    unfold runRpnRat
    by_cases hrem : rem < 1
    · have ha : stepRpnRat rem s stk = none := by simp [stepRpnRat, hrem]
      have hb : stepRpnRat rem (s % 2 ^ (64 * rem)) stk = none := by simp [stepRpnRat, hrem]
      rw [ha, hb]
    have h1 : 1 ≤ rem := by omega
    by_cases hlt : (s &&& mask64) &&& 255 < 12
    · have hm := stepRpnRat_mod_eq_of_lt12 (stk := stk) h1 hlt
      cases hs : stepRpnRat rem s stk with
      | none => rw [hm.1 hs]
      | some st =>
        rcases st with ⟨rem', s', stk'⟩
        rw [hm.2 rem' s' stk' hs]
        dsimp only
        exact ih rem' s' stk'
    · have ha := @stepRpnRat_tag_default rem s stk h1 (by omega)
      have hb := @stepRpnRat_tag_default rem (s % 2 ^ (64 * rem)) stk h1
        (by rw [nat_mod_land_mask64 h1]; omega)
      rw [ha, hb]

theorem wp_step_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {as bs : List Ty} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {spec : Spec as bs} (hHas : Γ.Has f spec)
    (hspec : spec (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hHas _ m _ _ hspec, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. Tag 11, 0/1, 2/3, 6/7 Proofs for `frat_i64_eval_expr` -/

private theorem rat_int_natCast (n : Nat) : ((n : Int) : Rat) = (n : Rat) :=
  Rat.ext (by simp) (by simp)

private theorem rat_add_neg_eq_sub (a b : Rat) : a + -b = a - b := by
  simp only [Rat.add_def, Rat.sub_def, Rat.neg_num, Rat.neg_den, Int.neg_mul, Int.sub_eq_add_neg]

private theorem signed_tag11_eq (isNeg : Bool) (nNat dNat : Nat) :
    ratOfSigned isNeg nNat dNat =
      (((if isNeg = true then -(nNat : Int) else (nNat : Int) : Int) : Rat) /
        (dNat : Rat)) := by
  rw [ratOfSigned_eq_divInt]
  cases isNeg <;> simp [Rat.div_def, Rat.divInt_eq_div, rat_int_natCast]

private theorem eval_tag11_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)}
    {wordsPtr stkPtr maxStk pos pos1 sp ld isNegB nl dl : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {rstk : List Rat} {Js : Cont [i64, i64]}
    (hU64 : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1N : pos1.toNat = pos.toNat + 1)
    (hmaxStk : 3 * maxStk.toNat ≤ stk.length) (hspLt : sp.toNat < maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!) (htag11 : (ld &&& 255#64) = 11#64)
    (hhi : ld >>> 48 = 0#64) (hisNegEq : isNegB = ld >>> 8 &&& 1#64)
    (hnlEq : nl = ld >>> 16 &&& 65535#64) (hdlEq : dl = ld >>> 32 &&& 65535#64)
    (hnlLt2 : nl.toNat < 2) (hdl1N : dl.toNat = 1)
    (hnldlLe : nl.toNat + dl.toNat ≤ wXs.length - pos1.toNat)
    (hdenPos : 0 < wXs[pos1.toNat + nl.toNat]!.toNat)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ (array64 wordsPtr wXs ⋆ R)) ml)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js) :
    wp Γ Q X
      (Expr.group (fun (_Js_1 : Tup Cont [[i64]]) => Blocks.cons (fun (p36 : Tup Val [i64]) =>
        Expr.let_ (op2 (.add i64) (Arg.var pos1) (Arg.var nl)) fun (p37 : Tup Val [i64]) =>
        Expr.let_ (op2 (.add i64) (Arg.var p37.fst) (Arg.var dl)) fun (p38 : Tup Val [i64]) =>
        Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var sp)) fun (p39 : Tup Val [i64]) =>
        Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p39.fst)) fun (p : Tup Val [i64]) =>
        Expr.group (fun (_Js_2 : Tup Cont [[]]) => Blocks.cons (fun (_p : Tup Val []) =>
          Expr.let_ (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64)) fun (p'' : Tup Val [i64]) =>
          Expr.jump Js (Arg.var p38.fst, Arg.var p''.fst, ())) Blocks.nil)
        fun (Js_done : Tup Cont [[]]) =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var p36.fst) (Arg.imm 0#64))
          fun (p40 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p40.fst)
          (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun (p41 : Tup Val [i64]) =>
           Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p41.fst)) fun (p42 : Tup Val [i64]) =>
           Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p42.fst)
             (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun (p43 : Tup Val [i64]) =>
              Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p43.fst))
                fun (p44 : Tup Val [i64]) =>
              Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p44.fst)
                (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                  fun (p45 : Tup Val [i64]) =>
                 Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p45.fst))
                   fun (p' : Tup Val [i64]) =>
                 Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p'.fst) (Expr.jump Js_done.fst ()))))
          (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
            (Arg.var p36.fst, Arg.var wXs[pos1.toNat + nl.toNat]!, ()) fun (p41 : Tup Val [i64]) =>
            Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun (p42 : Tup Val [i64]) =>
            Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p42.fst))
              fun (p43 : Tup Val [i64]) =>
            Expr.store (Arg.var isNegB) (Arg.var p43.fst)
              (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun (p44 : Tup Val [i64]) =>
               Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p44.fst))
                 fun (p45 : Tup Val [i64]) =>
               Expr.let_ (op2 (.udiv 64) (Arg.var p36.fst) (Arg.var p41.fst))
                 fun (p46 : Tup Val [i64]) =>
               Expr.store (Arg.var p46.fst) (Arg.var p45.fst)
                 (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                   fun (p47 : Tup Val [i64]) =>
                  Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p47.fst))
                    fun (p' : Tup Val [i64]) =>
                  Expr.let_ (op2 (.udiv 64) (Arg.var wXs[pos1.toNat + nl.toNat]!)
                    (Arg.var p41.fst)) fun (p48 : Tup Val [i64]) =>
                  Expr.store (Arg.var p48.fst) (Arg.var p'.fst) (Expr.jump Js_done.fst ())))))
        Blocks.nil)
      (fun (Js_in : Tup Cont [[i64]]) =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var nl) (Arg.imm 0#64))
          fun (p36 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p36.fst) (Expr.jump Js_in.fst (Arg.imm 0#64, ()))
          (Expr.let_ (op2 (.mul i64) (Arg.var pos1) (Arg.imm 8#64)) fun (p37 : Tup Val [i64]) =>
           Expr.let_ (op2 (.add i64) (Arg.var wordsPtr) (Arg.var p37.fst))
             fun (p : Tup Val [i64]) =>
           Expr.load i64 (Arg.var p.fst) fun ld_num => Expr.jump Js_in.fst (Arg.var ld_num, ()))))
      ml := by
  intro ⟨Jin, ⟨⟩⟩ ⟨hJin, _⟩
  have hJoin : ∀ (num : BitVec 64) (ml0 : Mem 64), ml0 = ml →
      (nl = 0#64 ∧ num = 0#64 ∨
        nl = 1#64 ∧ pos1.toNat < wXs.length ∧ num = wXs[pos1.toNat]!) →
      Jin (num, ()) ml0 := by
    rintro num ml0 rfl hcases
    apply hJin (num, ()) ml0
    refine wp_step_add_i64 ?_
    refine wp_step_add_i64 ?_
    refine wp_step_mul_i64 ?_
    refine wp_step_add_i64 ?_
    dsimp only [Arg.val]
    have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
      rw [limbsVal_drop_mask64 hposLt, hld]
    have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 11 := by
      rw [hw]
      have := congrArg BitVec.toNat htag11
      simpa [BitVec.toNat_and] using this
    have hhiW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 48 = 0 := by
      rw [hw]
      have := congrArg BitVec.toNat hhi
      simpa [BitVec.toNat_ushiftRight] using this
    have hnlW : nl.toNat =
        (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 16 &&& 65535 := by
      rw [hw, hnlEq, BitVec.toNat_and, BitVec.toNat_ushiftRight]
      rfl
    have hdlW : dl.toNat =
        (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 32 &&& 65535 := by
      rw [hw, hdlEq, BitVec.toNat_and, BitVec.toNat_ushiftRight]
      rfl
    have hpos1nlN : (pos1 + nl).toNat = pos1.toNat + nl.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hdenNat : ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) >>>
        (64 * nl.toNat)) % 2 ^ (64 * dl.toNat) =
        wXs[pos1.toNat + nl.toNat]!.toNat := by
      rw [hdl1N, Nat.mul_one, nat_shift_drop_one, ← hpos1N, ← Nat.shiftRight_add,
        show 64 * pos1.toNat + 64 * nl.toNat = 64 * (pos1.toNat + nl.toNat) by omega,
        nat_mod_two_pow_64, limbsVal_drop_mask64 (by omega)]
    have hdenW0 : ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) >>>
        (64 * nl.toNat)) % 2 ^ (64 * dl.toNat) ≠ 0 := by
      rw [hdenNat]; omega
    have hnumNat : (limbsVal wXs >>> (64 * pos.toNat) >>> 64) %
        2 ^ (64 * nl.toNat) = num.toNat := by
      rw [nat_shift_drop_one, ← hpos1N]
      rcases hcases with ⟨h0, rfl⟩ | ⟨h1, hlt, rfl⟩
      · have h0n : nl.toNat = 0 := by rw [h0]; rfl
        rw [h0n, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, BitVec.toNat_ofNat]
      · have h1n : nl.toNat = 1 := by rw [h1]; rfl
        rw [h1n, Nat.mul_one, nat_mod_two_pow_64, limbsVal_drop_mask64 hlt]
    have hisNegW : ((isNegB == 1#64) : Bool) =
        ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1) := by
      rw [hw, hisNegEq]
      by_cases h1 : (ld >>> 8 &&& 1#64) = 1#64
      · have h1t := congrArg BitVec.toNat h1
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight] at h1t
        change (ld >>> 8 &&& 1#64 == 1#64) = _
        simp [h1, show ld.toNat >>> 8 &&& 1 = 1 by simpa using h1t]
      · have hne : (ld.toNat >>> 8 &&& 1) ≠ 1 := by
          intro heq
          exact h1 (BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]; simpa using heq))
        change (ld >>> 8 &&& 1#64 == 1#64) = _
        rw [beq_false_of_ne h1, beq_false_of_ne hne]
    let qPush : Rat :=
      (((if ((limbsVal wXs >>> (64 * pos.toNat) &&& mask64) >>> 8 &&& 1 == 1) = true
          then -(num.toNat : Int) else (num.toNat : Int) : Int) : Rat) /
        (wXs[pos1.toNat + nl.toNat]!.toNat : Rat))
    intro ⟨Jdone, ⟨⟩⟩ ⟨hJdone, _⟩
    have hDone : ∀ (xs' : List (BitVec 64)) (m' : Mem 64),
        xs'.length = stk.length →
        (∀ j, j < 3 * sp.toNat → xs'[j]! = stk[j]!) →
        I64SlotInv xs'[3 * sp.toNat]! xs'[3 * sp.toNat + 1]!
          xs'[3 * sp.toNat + 2]! qPush →
        (array64 stkPtr xs' ⋆ (array64 wordsPtr wXs ⋆ R)) m' →
        Jdone () m' := by
      intro xs' m' hlen hpres hslot hm'
      apply hJdone () m'
      refine wp_step_add_i64 ?_
      rw [wp_jump]
      dsimp only [Arg.val]
      have hpos3N : ((pos1 + nl) + dl).toNat = pos1.toNat + nl.toNat + dl.toNat := by
        rw [BitVec.toNat_add, hpos1nlN, Nat.mod_eq_of_lt (by omega)]
      have hsp1N : (sp + 1#64).toNat = sp.toNat + 1 := by
        have := maxStk.isLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      have hinv' := i64StackInv_push (by omega) hinv hpres hslot
      rw [← hsp1N] at hinv'
      have hstep : stepRpnRat (wXs.length - pos.toNat)
          (limbsVal wXs >>> (64 * pos.toNat)) rstk =
          some (wXs.length - ((pos1 + nl) + dl).toNat,
            limbsVal wXs >>> (64 * ((pos1 + nl) + dl).toNat), qPush :: rstk) := by
        rw [stepRpnRat_tag11 (by omega) htagW hhiW hnlW hdlW (by omega) (by omega) hdenW0]
        dsimp only [qPush]
        rw [hnumNat, hdenNat, hpos3N, nat_shift_drop_one, ← hpos1N,
          ← Nat.shiftRight_add, ← Nat.shiftRight_add]
        congr 2; omega
        rw [show 64 * pos1.toNat + (64 * nl.toNat + 64 * dl.toNat) =
          64 * (pos1.toNat + nl.toNat + dl.toNat) by omega]
      exact hJs ((pos1 + nl) + dl) (sp + 1#64) xs' _
        (wXs.length - ((pos1 + nl) + dl).toNat)
        (limbsVal wXs >>> (64 * ((pos1 + nl) + dl).toNat))
        m' (by omega) (by omega) hlen hinv' hstep rfl rfl hm'
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro hnum0B
      dsimp only [Arg.val, CmpOp.evalBits] at hnum0B
      have hnum0 : num = 0#64 := of_decide_eq_true hnum0B
      refine wp_store_slot3 (idx := sp) rfl (by omega) hm ?_
      intro xs' m' hlen hx0 hx1 hx2 hpres _ hm'
      rw [wp_jump]
      dsimp only [Arg.val] at hx0 hx1 hx2
      have hslot : I64SlotInv xs'[3 * sp.toNat]! xs'[3 * sp.toNat + 1]!
          xs'[3 * sp.toNat + 2]! qPush := by
        rw [hx0, hx1, hx2]
        refine ⟨by decide, Or.inl rfl, ?_⟩
        dsimp only [qPush]
        rw [hnum0]
        simp [ratOfSigned_zero_inv, Rat.div_def, Rat.zero_mul]
      exact hDone xs' m' hlen hpres hslot hm'
    · intro hnumNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hnumNzB
      have hnumNz : num ≠ 0#64 := of_decide_eq_false hnumNzB
      have hnumPos : 0 < num.toNat := by
        by_cases hz : num.toNat = 0
        · exfalso; exact hnumNz (BitVec.eq_of_toNat_eq (by simpa using hz))
        · omega
      refine wp_step_call hU64 ?_
      dsimp only [fratU64GcdSpec, vals, Arg.val]
      let g := BitVec.ofNat 64 (Nat.gcd num.toNat wXs[pos1.toNat + nl.toNat]!.toNat)
      have hgPos : 0 < Nat.gcd num.toNat wXs[pos1.toNat + nl.toNat]!.toNat :=
        Nat.gcd_pos_of_pos_right _ hdenPos
      have hgLt : Nat.gcd num.toNat wXs[pos1.toNat + nl.toNat]!.toNat < 2 ^ 64 := by
        have hle := Nat.gcd_le_right num.toNat hdenPos
        have := wXs[pos1.toNat + nl.toNat]!.isLt
        omega
      have hgEq : g.toNat = Nat.gcd num.toNat wXs[pos1.toNat + nl.toNat]!.toNat := by
        dsimp only [g]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgLt]
      have hgNz : g ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h
        rw [hgEq] at this; exact absurd this (Nat.ne_of_gt hgPos)
      have ha0 : (Arg.var (t := i64) ((stkPtr + 24#64 * sp) + 0#64 * 8#64)).val =
          stkPtr + BitVec.ofNat 64 (8 * (3 * sp.toNat + 0)) := by
        dsimp only [Arg.val]
        rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 by rfl, bv64_slot_addr]
      have ha1 : (Arg.var (t := i64) ((stkPtr + 24#64 * sp) + 1#64 * 8#64)).val =
          stkPtr + BitVec.ofNat 64 (8 * (3 * sp.toNat + 1)) := by
        dsimp only [Arg.val]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 by rfl, bv64_slot_addr]
      have ha2 : (Arg.var (t := i64) ((stkPtr + 24#64 * sp) + 2#64 * 8#64)).val =
          stkPtr + BitVec.ofNat 64 (8 * (3 * sp.toNat + 2)) := by
        dsimp only [Arg.val]
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 by rfl, bv64_slot_addr]
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      refine wp_store_array64 ha0 (by omega) hm ?_
      intro m1 hm1
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      refine wp_step_udiv64 (hb := hgNz) ?_
      refine wp_store_array64 ha1 (by simp [List.length_set]; omega) hm1 ?_
      intro m2 hm2
      refine wp_step_mul_i64 ?_
      refine wp_step_add_i64 ?_
      refine wp_step_udiv64 (hb := hgNz) ?_
      refine wp_store_array64 ha2 (by simp [List.length_set]; omega) hm2 ?_
      intro m3 hm3
      rw [wp_jump]
      dsimp only [Arg.val] at hm3 ⊢
      let stk3 := ((stk.set (3 * sp.toNat) isNegB).set (3 * sp.toNat + 1) (num / g)).set
        (3 * sp.toNat + 2) (wXs[pos1.toNat + nl.toNat]! / g)
      have hlen3 : stk3.length = stk.length := by simp [stk3, List.length_set]
      have hpres3 : ∀ j, j < 3 * sp.toNat → stk3[j]! = stk[j]! := by
        intro j hj
        simp only [stk3]
        rw [getElem!_pos _ j (by simp [List.length_set]; omega), getElem!_pos stk j (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega)]
      have hx0 : stk3[3 * sp.toNat]! = isNegB := by
        simp only [stk3]
        rw [getElem!_pos _ _ (by simp [List.length_set]; omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
      have hx1 : stk3[3 * sp.toNat + 1]! = num / g := by
        simp only [stk3]
        rw [getElem!_pos _ _ (by simp [List.length_set]; omega),
          List.getElem_set_ne (by omega), List.getElem_set_self]
      have hx2 : stk3[3 * sp.toNat + 2]! = wXs[pos1.toNat + nl.toNat]! / g := by
        simp only [stk3]
        rw [getElem!_pos _ _ (by simp [List.length_set]; omega), List.getElem_set_self]
      have hdvdN : g.toNat ∣ num.toNat := by rw [hgEq]; exact Nat.gcd_dvd_left _ _
      have hdvdD : g.toNat ∣ wXs[pos1.toNat + nl.toNat]!.toNat := by
        rw [hgEq]; exact Nat.gcd_dvd_right _ _
      have hdgPos : 0 < wXs[pos1.toNat + nl.toNat]!.toNat / g.toNat := by
        have hle := Nat.gcd_le_right num.toNat hdenPos
        rw [← hgEq] at hle
        exact Nat.div_pos hle (by rw [hgEq]; exact hgPos)
      have hslot : I64SlotInv stk3[3 * sp.toNat]! stk3[3 * sp.toNat + 1]!
          stk3[3 * sp.toNat + 2]! qPush := by
        rw [hx0, hx1, hx2]
        refine ⟨fun h0 => ?_, ?_, ?_⟩
        · have ht := congrArg BitVec.toNat h0
          rw [BitVec.toNat_udiv] at ht
          exact absurd ht (Nat.ne_of_gt hdgPos)
        · by_cases hb : (ld >>> 8 &&& 1#64) = 0#64
          · exact Or.inl (by rw [hisNegEq, hb])
          · right
            rw [hisNegEq]
            constructor
            · apply BitVec.eq_of_toNat_eq
              have hlt2 : (ld >>> 8 &&& 1#64).toNat < 2 := by
                rw [BitVec.toNat_and]
                exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
              have hnz : (ld >>> 8 &&& 1#64).toNat ≠ 0 := fun hz =>
                hb (BitVec.eq_of_toNat_eq (by simpa using hz))
              rw [show (1#64 : BitVec 64).toNat = 1 by rfl]; omega
            · intro h0
              have ht := congrArg BitVec.toNat h0
              rw [BitVec.toNat_udiv, show (0#64 : BitVec 64).toNat = 0 by rfl] at ht
              have hqPos : 0 < num.toNat / g.toNat :=
                Nat.div_pos (Nat.le_of_dvd hnumPos hdvdN) (by rw [hgEq]; exact hgPos)
              omega
        · rw [BitVec.toNat_udiv, BitVec.toNat_udiv, hisNegW]
          dsimp only [qPush]
          rw [ratOfSigned_div_gcd _ hdenPos (by rw [hgEq]; exact hgPos) hdvdN hdvdD]
          exact (signed_tag11_eq _ num.toNat wXs[pos1.toNat + nl.toNat]!.toNat).symm
      exact hDone stk3 m3 hlen3 hpres3 hslot hm3
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro hnl0B
    dsimp only [Arg.val, CmpOp.evalBits] at hnl0B
    rw [wp_jump]
    exact hJoin 0#64 ml rfl (Or.inl ⟨of_decide_eq_true hnl0B, rfl⟩)
  · intro hnlNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hnlNzB
    have hnlNz := of_decide_eq_false hnlNzB
    have hnl1 : nl = 1#64 := by
      have hnz : nl.toNat ≠ 0 := fun h => hnlNz (BitVec.eq_of_toNat_eq (by simpa using h))
      exact BitVec.eq_of_toNat_eq (by change nl.toNat = 1; omega)
    refine wp_step_mul_i64 ?_
    refine wp_step_add_i64 ?_
    refine wp_load_words (idx := pos1.toNat)
      (by dsimp only [Arg.val]; exact bv64_words_addr wordsPtr pos1) (by omega) hm ?_
    rw [wp_jump]
    exact hJoin wXs[pos1.toNat]! ml rfl (Or.inr ⟨hnl1, by omega, rfl⟩)

private theorem eval_tag11_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)}
    {wordsPtr nWords stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {rstk : List Rat} {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hU64 : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hnWords : nWords.toNat = wXs.length) (hpos1 : pos1 = pos + 1#64)
    (hmaxStk : 3 * maxStk.toNat ≤ stk.length) (_hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ (array64 wordsPtr wXs ⋆ R)) ml)
    (hExit : ExitOk Q stkPtr (array64 wordsPtr wXs ⋆ R) stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 11#64 →
      ∀ (J' : Cont [i64, i64]),
        StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 11#64))
        fun (p12 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p12.fst)
        (Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 48#32)) fun (p13 : Tup Val [i64]) =>
         Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p13.fst)) fun (p14 : Tup Val [i64]) =>
         Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p14.fst) (Arg.imm 0#64))
           fun (p15 : Tup Val [Ty.bool]) => Expr.jnz (Arg.var p15.fst) (Expr.ret (Arg.imm 0#64, ()))
         (Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 8#32)) fun (p16 : Tup Val [i64]) =>
          Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p16.fst)) fun (p17 : Tup Val [i64]) =>
          Expr.let_ (op2 (.and i64) (Arg.var p17.fst) (Arg.imm 1#64)) fun (p18 : Tup Val [i64]) =>
          Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 16#32))
            fun (p19 : Tup Val [i64]) =>
          Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p19.fst)) fun (p20 : Tup Val [i64]) =>
          Expr.let_ (op2 (.and i64) (Arg.var p20.fst) (Arg.imm 65535#64))
            fun (p21 : Tup Val [i64]) =>
          Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 32#32))
            fun (p22 : Tup Val [i64]) =>
          Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.var p22.fst)) fun (p23 : Tup Val [i64]) =>
          Expr.let_ (op2 (.and i64) (Arg.var p23.fst) (Arg.imm 65535#64))
            fun (p24 : Tup Val [i64]) =>
          Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var p24.fst) (Arg.imm 0#64))
            fun (p25 : Tup Val [Ty.bool]) =>
           Expr.jnz (Arg.var p25.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.let_ (op2 (.add i64) (Arg.var p21.fst) (Arg.var p24.fst))
            fun (p26 : Tup Val [i64]) =>
           Expr.let_ (op2 (.sub i64) (Arg.var nWords) (Arg.var pos1)) fun (p27 : Tup Val [i64]) =>
           Expr.let_ (op2 (.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p26.fst) (Arg.var p27.fst))
             fun (p28 : Tup Val [Ty.bool]) =>
           Expr.jnz (Arg.var p28.fst) (Expr.ret (Arg.imm 0#64, ()))
           (Expr.let_ (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var p21.fst) (Arg.imm 2#64))
             fun (p29 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p29.fst) (Expr.ret (Arg.imm 2#64, ()))
            (Expr.let_ (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var p24.fst) (Arg.imm 2#64))
              fun (p30 : Tup Val [Ty.bool]) =>
             Expr.jnz (Arg.var p30.fst) (Expr.ret (Arg.imm 2#64, ()))
             (Expr.let_ (op2 (.add i64) (Arg.var pos1) (Arg.var p21.fst))
               fun (p31 : Tup Val [i64]) =>
              Expr.let_ (op2 (.mul i64) (Arg.var p31.fst) (Arg.imm 8#64))
                fun (p32 : Tup Val [i64]) =>
              Expr.let_ (op2 (.add i64) (Arg.var wordsPtr) (Arg.var p32.fst))
                fun (p33 : Tup Val [i64]) =>
              Expr.load i64 (Arg.var p33.fst) fun ld_den =>
              Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var ld_den) (Arg.imm 0#64))
                fun (p34 : Tup Val [Ty.bool]) =>
              Expr.jnz (Arg.var p34.fst) (Expr.ret (Arg.imm 0#64, ()))
              (Expr.let_ (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var sp) (Arg.var maxStk))
                fun (p35 : Tup Val [Ty.bool]) =>
               Expr.jnz (Arg.var p35.fst) (Expr.ret (Arg.imm 2#64, ()))
               (Expr.group (fun (_Js_1 : Tup Cont [[i64]]) => Blocks.cons
                 (fun (p36 : Tup Val [i64]) =>
                  Expr.let_ (op2 (.add i64) (Arg.var pos1) (Arg.var p21.fst))
                    fun (p37 : Tup Val [i64]) =>
                  Expr.let_ (op2 (.add i64) (Arg.var p37.fst) (Arg.var p24.fst))
                    fun (p38 : Tup Val [i64]) =>
                  Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var sp))
                    fun (p39 : Tup Val [i64]) =>
                  Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p39.fst))
                    fun (p : Tup Val [i64]) =>
                  Expr.group (fun (_Js_2 : Tup Cont [[]]) => Blocks.cons (fun (_p : Tup Val []) =>
                    Expr.let_ (op2 (.add i64) (Arg.var sp) (Arg.imm 1#64))
                      fun (p'' : Tup Val [i64]) =>
                    Expr.jump Js (Arg.var p38.fst, Arg.var p''.fst, ())) Blocks.nil)
                  fun (Js_done : Tup Cont [[]]) =>
                  Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var p36.fst) (Arg.imm 0#64))
                    fun (p40 : Tup Val [Ty.bool]) =>
                  Expr.jnz (Arg.var p40.fst)
                    (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                      fun (p41 : Tup Val [i64]) =>
                     Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p41.fst))
                       fun (p42 : Tup Val [i64]) =>
                     Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p42.fst)
                       (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                         fun (p43 : Tup Val [i64]) =>
                        Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p43.fst))
                          fun (p44 : Tup Val [i64]) =>
                        Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p44.fst)
                          (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                            fun (p45 : Tup Val [i64]) =>
                           Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p45.fst))
                             fun (p' : Tup Val [i64]) =>
                           Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p'.fst)
                             (Expr.jump Js_done.fst ()))))
                    (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                      (Arg.var p36.fst, Arg.var ld_den, ()) fun (p41 : Tup Val [i64]) =>
                     Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                       fun (p42 : Tup Val [i64]) =>
                     Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p42.fst))
                       fun (p43 : Tup Val [i64]) =>
                     Expr.store (Arg.var p18.fst) (Arg.var p43.fst)
                       (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                         fun (p44 : Tup Val [i64]) =>
                        Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p44.fst))
                          fun (p45 : Tup Val [i64]) =>
                        Expr.let_ (op2 (.udiv 64) (Arg.var p36.fst) (Arg.var p41.fst))
                          fun (p46 : Tup Val [i64]) =>
                        Expr.store (Arg.var p46.fst) (Arg.var p45.fst)
                          (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                            fun (p47 : Tup Val [i64]) =>
                           Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p47.fst))
                             fun (p' : Tup Val [i64]) =>
                           Expr.let_ (op2 (.udiv 64) (Arg.var ld_den) (Arg.var p41.fst))
                             fun (p48 : Tup Val [i64]) =>
                           Expr.store (Arg.var p48.fst) (Arg.var p'.fst)
                             (Expr.jump Js_done.fst ())))))
                 Blocks.nil)
                (fun (Js_in : Tup Cont [[i64]]) =>
                 Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var p21.fst) (Arg.imm 0#64))
                   fun (p36 : Tup Val [Ty.bool]) =>
                 Expr.jnz (Arg.var p36.fst) (Expr.jump Js_in.fst (Arg.imm 0#64, ()))
                   (Expr.let_ (op2 (.mul i64) (Arg.var pos1) (Arg.imm 8#64))
                     fun (p37 : Tup Val [i64]) =>
                    Expr.let_ (op2 (.add i64) (Arg.var wordsPtr) (Arg.var p37.fst))
                      fun (p : Tup Val [i64]) =>
                    Expr.load i64 (Arg.var p.fst) fun ld_num =>
                    Expr.jump Js_in.fst (Arg.var ld_num, ())))))))))))
        (Expr.group (fun (_Js_1 : Tup Cont [[i64, i64]]) => Blocks.cons
          (fun (p : Tup Val [i64, i64]) => Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ()))
          Blocks.nil) rest))
      ml := by
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro heq11B
    dsimp only [Arg.val, CmpOp.evalBits] at heq11B
    have heq11 : tag = 11#64 := of_decide_eq_true heq11B
    rw [htag] at heq11
    refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_cmp_i64 .ne ?_
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
    · intro hhiNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hhiNzB
      have hhi : ld >>> 48 = 0#64 := by
        have h := Classical.not_not.mp (of_decide_eq_false hhiNzB)
        rw [show (BitVec.signExtend 64 48#32).toNat % 64 = 48 by decide] at h
        exact h
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_and_i64 ?_
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_and_i64 ?_
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; refine wp_step_and_i64 ?_
      dsimp only [Arg.val]
      let isNegB : BitVec 64 := ld >>> ((BitVec.signExtend 64 8#32).toNat % 64) &&& 1#64
      let nl : BitVec 64 := ld >>> ((BitVec.signExtend 64 16#32).toNat % 64) &&& 65535#64
      let dl : BitVec 64 := ld >>> ((BitVec.signExtend 64 32#32).toNat % 64) &&& 65535#64
      have hisNegEq : isNegB = ld >>> 8 &&& 1#64 := by
        dsimp only [isNegB]; rw [show (BitVec.signExtend 64 8#32).toNat % 64 = 8 by decide]
      have hnlEq : nl = ld >>> 16 &&& 65535#64 := by
        dsimp only [nl]; rw [show (BitVec.signExtend 64 16#32).toNat % 64 = 16 by decide]
      have hdlEq : dl = ld >>> 32 &&& 65535#64 := by
        dsimp only [dl]; rw [show (BitVec.signExtend 64 32#32).toNat % 64 = 32 by decide]
      change wp Γ Q X (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var dl) (Arg.imm 0#64)) _) ml
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
      · intro hdl0B
        dsimp only [Arg.val, CmpOp.evalBits] at hdl0B
        have hdlNz : dl ≠ 0#64 := of_decide_eq_false hdl0B
        have hnlLt64k : nl.toNat < 65536 := by
          rw [hnlEq, BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hdlLt64k : dl.toNat < 65536 := by
          rw [hdlEq, BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have hpos1N : pos1.toNat = pos.toNat + 1 := by
          rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have hnldlSumN : (nl + dl).toNat = nl.toNat + dl.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have hsubRemN : (nWords - pos1).toNat = wXs.length - pos1.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hnWords]
        refine wp_step_add_i64 ?_; refine wp_step_sub_i64 ?_; refine wp_step_cmp_i64 .ugt ?_
        rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
        · intro hremB
          dsimp only [Arg.val, CmpOp.evalBits] at hremB
          have hnldlLe : nl.toNat + dl.toNat ≤ wXs.length - pos1.toNat := by
            have h := of_decide_eq_false hremB; rw [hnldlSumN, hsubRemN] at h; omega
          refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hExit 2#64 stk ml (Or.inr rfl) rfl hm
          · intro hnl2B
            dsimp only [Arg.val, CmpOp.evalBits] at hnl2B
            have hnlLt2 : nl.toNat < 2 := by
              have h := of_decide_eq_false hnl2B
              rw [show (2#64 : BitVec 64).toNat = 2 by rfl] at h
              change ¬ 2 ≤ nl.toNat at h; omega
            refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hExit 2#64 stk ml (Or.inr rfl) rfl hm
            · intro hdl2B
              dsimp only [Arg.val, CmpOp.evalBits] at hdl2B
              have hdlLt2 : dl.toNat < 2 := by
                have h := of_decide_eq_false hdl2B
                rw [show (2#64 : BitVec 64).toNat = 2 by rfl] at h
                change ¬ 2 ≤ dl.toNat at h; omega
              have hdl1N : dl.toNat = 1 := by
                have hnz : dl.toNat ≠ 0 := fun h => hdlNz (BitVec.eq_of_toNat_eq (by simpa using h))
                omega
              have hpos1nlN : (pos1 + nl).toNat = pos1.toNat + nl.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              refine wp_step_add_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_load_words (idx := pos1.toNat + nl.toNat)
                (by dsimp only [Arg.val]; rw [← hpos1nlN]
                    exact bv64_words_addr wordsPtr (pos1 + nl))
                (by omega) hm ?_
              refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
              · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
              · intro hdenNzB
                dsimp only [Arg.val, CmpOp.evalBits] at hdenNzB
                have hdenNz : wXs[pos1.toNat + nl.toNat]! ≠ 0#64 := of_decide_eq_false hdenNzB
                have hdenPos : 0 < wXs[pos1.toNat + nl.toNat]!.toNat := by
                  by_cases hz : wXs[pos1.toNat + nl.toNat]!.toNat = 0
                  · exfalso; exact hdenNz (BitVec.eq_of_toNat_eq (by simpa using hz))
                  · omega
                refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
                · intro _; rw [wp_ret]; exact hExit 2#64 stk ml (Or.inr rfl) rfl hm
                · intro hspB
                  dsimp only [Arg.val, CmpOp.evalBits] at hspB
                  have hspLt : sp.toNat < maxStk.toNat :=
                    Nat.lt_of_not_ge (of_decide_eq_false hspB)
                  exact eval_tag11_body_wp hU64 hposLt hwLen hpos1N hmaxStk hspLt hld heq11
                    hhi hisNegEq hnlEq hdlEq hnlLt2 hdl1N hnldlLe hdenPos hinv hm hJs
  · intro hne11B
    dsimp only [Arg.val, CmpOp.evalBits] at hne11B
    exact wp_forward_join2 hJs (hRest (of_decide_eq_false hne11B))

private theorem eval_tag01_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)}
    {wordsPtr stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {rstk : List Rat} {Js : Cont [i64, i64]}
    {rest : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hAdd : Γ.Has "frat_i64_add" fratI64AddSpec)
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64)
    (_hmaxStk : 3 * maxStk.toNat ≤ stk.length) (hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ (array64 wordsPtr wXs ⋆ R)) ml)
    (hExit : ExitOk Q stkPtr (array64 wordsPtr wXs ⋆ R) stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 0#64 → tag ≠ 1#64 →
      ∀ (J' : Cont [i64, i64]),
        StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
          (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk J' →
        wp Γ Q X (rest (J', ())) ml) :
    wp Γ Q X
      (Expr.group (fun (_Js_1 : Tup Cont [[]]) => Blocks.cons (fun (_p15 : Tup Val []) =>
        Expr.let_ (op2 (.cmp CmpOp.ult i64 Ty.bool) (Arg.var sp) (Arg.imm 2#64))
          fun (p16 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p16.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.group (fun (_Js_2 : Tup Cont [[]]) => Blocks.cons (fun (_p17 : Tup Val []) =>
            Expr.call (as := [i64, i64]) (bs := [i64]) "frat_i64_add"
              (Arg.var stkPtr, Arg.var sp, ()) fun (p : Tup Val [i64]) =>
            Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 1#64))
              fun (p18 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p18.fst) (Expr.ret (Arg.var p.fst, ()))
              (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun (p' : Tup Val [i64]) =>
               Expr.jump Js (Arg.var pos1, Arg.var p'.fst, ()))) Blocks.nil)
          fun (Js_add : Tup Cont [[]]) =>
          Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 1#64))
            fun (p17 : Tup Val [Ty.bool]) =>
          Expr.jnz (Arg.var p17.fst)
            (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun (p18 : Tup Val [i64]) =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var p18.fst))
               fun (p19 : Tup Val [i64]) =>
             Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p19.fst))
               fun (p : Tup Val [i64]) =>
             Expr.group (fun (_Js_2 : Tup Cont [[]]) => Blocks.cons (fun (_p : Tup Val []) =>
               Expr.jump Js_add.fst ()) Blocks.nil)
             fun (Js_neg : Tup Cont [[]]) =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun (p20 : Tup Val [i64]) =>
             Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p20.fst))
               fun (p21 : Tup Val [i64]) =>
             Expr.load i64 (Arg.var p21.fst) fun ld_num =>
             Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var ld_num) (Arg.imm 0#64))
               fun (p22 : Tup Val [Ty.bool]) =>
             Expr.jnz (Arg.var p22.fst)
               (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                  fun (p23 : Tup Val [i64]) =>
                Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p23.fst))
                  fun (p24 : Tup Val [i64]) =>
                Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64))
                  fun (p25 : Tup Val [i64]) =>
                Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p25.fst))
                  fun (p' : Tup Val [i64]) =>
                Expr.load i64 (Arg.var p'.fst) fun ld_s =>
                Expr.let_ (op2 (.sub i64) (Arg.imm 1#64) (Arg.var ld_s))
                  fun (p'' : Tup Val [i64]) =>
                Expr.store (Arg.var p''.fst) (Arg.var p24.fst) (Expr.jump Js_neg.fst ()))
               (Expr.jump Js_neg.fst ()))
            (Expr.jump Js_add.fst ()))) Blocks.nil)
      (fun (Js_1 : Tup Cont [[]]) =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 0#64))
          fun (p15 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p15.fst) (Expr.jump Js_1.fst ())
          (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 1#64))
            fun (p16 : Tup Val [Ty.bool]) =>
           Expr.jnz (Arg.var p16.fst) (Expr.jump Js_1.fst ())
             (Expr.group (fun (_Js_2 : Tup Cont [[i64, i64]]) => Blocks.cons
               (fun (p : Tup Val [i64, i64]) =>
                 Expr.jump Js (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) rest)))) ml := by
  intro ⟨J01, ⟨⟩⟩ ⟨hJ01, _⟩
  have hRun : (tag = 0#64 ∨ tag = 1#64) → J01 () ml := by
    intro htag01
    apply hJ01 () ml
    refine wp_step_cmp_i64 .ult ?_
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits] at hspB
      have hsp2 : 2 ≤ sp.toNat := by
        have h := of_decide_eq_false hspB
        rw [show (2#64 : BitVec 64).toNat = 2 by rfl] at h
        omega
      rcases h0 : rstk with _ | ⟨b, _ | ⟨a, restR⟩⟩
      · exfalso; have := hinv.2.1; rw [h0] at this; simp at this; omega
      · exfalso; have := hinv.2.1; rw [h0] at this; simp at this; omega
      have hinvBA : I64StackInv stk sp.toNat (b :: a :: restR) := by simpa [h0] using hinv
      have hstkLt : 3 * (sp.toNat - 1) + 2 < stk.length := by have := hinv.1; omega
      have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (1#64 : BitVec 64).toNat = 1 by rfl]; omega)),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      intro ⟨Jadd, ⟨⟩⟩ ⟨hJadd, _⟩
      let target : Rat := if tag = 1#64 then -b else b
      have hDoAdd : ∀ (stk' : List (BitVec 64)) (ml' : Mem 64),
          stk'.length = stk.length →
          I64StackInv stk' sp.toNat (target :: a :: restR) →
          (array64 stkPtr stk' ⋆ (array64 wordsPtr wXs ⋆ R)) ml' →
          Jadd () ml' := by
        intro stk' ml' hlen' hinv' hm'
        apply hJadd () ml'
        refine wp_step_call hAdd ?_
        dsimp only [fratI64AddSpec, vals, Arg.val]
        refine ⟨stk', target :: a :: restR, target, a, restR, array64 wordsPtr wXs ⋆ R,
          hsp2, rfl, hinv', hm', fun rc xs'' m'' hlen'' hrc hinv'' hm'' => ?_⟩
        refine wp_step_cmp_i64 .ne ?_
        rw [wp_jnz]
        constructor
        · intro hrcNe1B
          dsimp only [Arg.val, CmpOp.evalBits] at hrcNe1B
          have hrcNe1 : rc ≠ 1#64 := of_decide_eq_true hrcNe1B
          have hrc2 : rc = 2#64 := hrc.elim (fun h => absurd h hrcNe1) id
          rw [wp_ret]
          exact hExit rc xs'' m'' (Or.inr hrc2) (by omega) hm''
        · intro hrc1B
          dsimp only [Arg.val, CmpOp.evalBits] at hrc1B
          have hrc1 : rc = 1#64 := Classical.not_not.mp (of_decide_eq_false hrc1B)
          have hinv2 := hinv'' hrc1
          rw [← hsub1] at hinv2
          refine wp_step_sub_i64 ?_
          rw [wp_jump]
          dsimp only [Arg.val]
          have hpos1N : pos1.toNat = pos.toNat + 1 := by
            rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
            rw [limbsVal_drop_mask64 hposLt, hld]
          have hres : a + target = if tag = 1#64 then a - b else a + b := by
            dsimp only [target]
            by_cases h1 : tag = 1#64
            · simp [h1, rat_add_neg_eq_sub]
            · simp [h1]
          have hstep : stepRpnRat (wXs.length - pos.toNat)
              (limbsVal wXs >>> (64 * pos.toNat)) rstk =
              some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
                (a + target) :: restR) := by
            rw [h0, hres]
            rcases htag01 with heq0 | heq1
            · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 0 := by
                rw [hw]; have := congrArg BitVec.toNat heq0; rw [htag] at this
                simpa [BitVec.toNat_and] using this
              have hne1 : tag ≠ 1#64 := by rw [heq0]; decide
              rw [ite_eq_right hne1, stepRpnRat_tag0 (by omega) htagW, hpos1N, nat_shift_drop_one,
                show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
            · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 1 := by
                rw [hw]; have := congrArg BitVec.toNat heq1; rw [htag] at this
                simpa [BitVec.toNat_and] using this
              rw [ite_eq_left heq1, stepRpnRat_tag1 (by omega) htagW, hpos1N, nat_shift_drop_one,
                show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
          exact hJs pos1 (sp - 1#64) xs'' _ (wXs.length - pos1.toNat)
            (limbsVal wXs >>> (64 * pos1.toNat)) m'' (by omega) (by omega) (by omega) hinv2
            hstep rfl rfl hm''
      refine wp_step_cmp_i64 .eq ?_
      rw [wp_jnz]
      constructor
      · intro heq1B
        dsimp only [Arg.val, CmpOp.evalBits] at heq1B
        have heq1 : tag = 1#64 := of_decide_eq_true heq1B
        refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        dsimp only [Arg.val]
        intro ⟨Jneg, ⟨⟩⟩ ⟨hJneg, _⟩
        have hNegDone : ∀ (stk' : List (BitVec 64)) (ml' : Mem 64),
            stk'.length = stk.length →
            I64StackInv stk' sp.toNat ((-b) :: a :: restR) →
            (array64 stkPtr stk' ⋆ (array64 wordsPtr wXs ⋆ R)) ml' →
            Jneg () ml' := by
          intro stk' ml' hlen' hinv' hm'
          apply hJneg () ml'
          rw [wp_jump]
          have htgt : target = -b := by dsimp only [target]; rw [ite_eq_left heq1]
          exact hDoAdd stk' ml' hlen' (by rwa [htgt]) hm'
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        have ha1 : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 1#64 * 8#64)).val =
            stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 1)) := by
          dsimp only [Arg.val]
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 by rfl,
            bv64_slot_addr stkPtr (sp - 1#64) 1, hsub1]
        refine wp_load_array64 ha1 (by omega) hm ?_
        refine wp_step_cmp_i64 .ne ?_
        rw [wp_jnz]
        constructor
        · intro hn1B
          dsimp only [Arg.val, CmpOp.evalBits] at hn1B
          have hn1 : stk[3 * (sp.toNat - 1) + 1]! ≠ 0#64 := by
            rw [getElem!_pos stk _ (by omega)]; exact of_decide_eq_true hn1B
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          have ha0 : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 0#64 * 8#64)).val =
              stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 0)) := by
            dsimp only [Arg.val]
            rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 by rfl,
              bv64_slot_addr stkPtr (sp - 1#64) 0, hsub1]
          refine wp_load_array64 ha0 (by omega) hm ?_
          refine wp_step_sub_i64 ?_
          refine wp_store_array64 ha0 (by omega) hm ?_
          intro m1 hm1
          rw [wp_jump]
          dsimp only [Arg.val] at hm1 ⊢
          have hinvS := i64StackInv_set0_neg (by omega) hinvBA
          have hbF : (stk[3 * (sp.toNat - 1) + 1]! == 0#64) = false := beq_false_of_ne hn1
          simp only [hbF, Bool.false_eq_true, ↓reduceIte] at hinvS
          rw [getElem!_pos stk (3 * (sp.toNat - 1)) (by omega)] at hinvS
          exact hNegDone _ m1 (by simp [List.length_set]) hinvS hm1
        · intro hn0B
          dsimp only [Arg.val, CmpOp.evalBits] at hn0B
          have hn0 : stk[3 * (sp.toNat - 1) + 1]! = 0#64 := by
            rw [getElem!_pos stk _ (by omega)]
            exact Classical.not_not.mp (of_decide_eq_false hn0B)
          rw [wp_jump]
          have hinvS := i64StackInv_set0_neg (by omega) hinvBA
          have hbT : (stk[3 * (sp.toNat - 1) + 1]! == 0#64) = true := beq_iff_eq.mpr hn0
          simp only [hbT, ↓reduceIte] at hinvS
          have hsetSelf : stk.set (3 * (sp.toNat - 1)) stk[3 * (sp.toNat - 1)]! = stk := by
            rw [getElem!_pos stk (3 * (sp.toNat - 1)) (by omega)]
            exact List.set_getElem_self (by omega)
          rw [hsetSelf] at hinvS
          exact hNegDone stk ml rfl hinvS hm
      · intro hne1B
        dsimp only [Arg.val, CmpOp.evalBits] at hne1B
        have hne1 : tag ≠ 1#64 := of_decide_eq_false hne1B
        rw [wp_jump]
        have htgt : target = b := by dsimp only [target]; rw [ite_eq_right hne1]
        exact hDoAdd stk ml rfl (by rwa [htgt]) hm
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro heq0B
    dsimp only [Arg.val, CmpOp.evalBits] at heq0B
    rw [wp_jump]
    exact hRun (Or.inl (of_decide_eq_true heq0B))
  · intro hne0B
    dsimp only [Arg.val, CmpOp.evalBits] at hne0B
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro heq1B
      dsimp only [Arg.val, CmpOp.evalBits] at heq1B
      rw [wp_jump]
      exact hRun (Or.inr (of_decide_eq_true heq1B))
    · intro hne1B
      dsimp only [Arg.val, CmpOp.evalBits] at hne1B
      exact wp_forward_join2 hJs
        (hRest (of_decide_eq_false hne0B) (of_decide_eq_false hne1B))

private theorem i64Slot_top_ne_zero {xs : List (BitVec 64)} {sp : Nat} {a : Rat}
    {rest : List Rat} (hsp : 1 ≤ sp) (hinv : I64StackInv xs sp (a :: rest))
    (hnNz : xs[3 * (sp - 1) + 1]! ≠ 0#64) : a ≠ 0 := by
  intro h0
  have htop := i64StackInv_top hsp hinv
  have hnPos : 0 < xs[3 * (sp - 1) + 1]!.toNat := by
    by_cases hz : xs[3 * (sp - 1) + 1]!.toNat = 0
    · exfalso; exact hnNz (BitVec.eq_of_toNat_eq (by simpa using hz))
    · omega
  have hdPos : 0 < xs[3 * (sp - 1) + 2]!.toNat := by
    by_cases hz : xs[3 * (sp - 1) + 2]!.toNat = 0
    · exfalso; exact htop.1 (BitVec.eq_of_toNat_eq (by simpa using hz))
    · omega
  rw [h0] at htop
  have hq := htop.2.2
  rw [ratOfSigned] at hq
  simp only [Nat.ne_of_gt hdPos, ↓reduceIte] at hq
  have hnm := congrArg (· * (xs[3 * (sp - 1) + 2]!.toNat : Rat)) hq.symm
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (natCast_rat_ne_zero hdPos),
    Rat.mul_one, Rat.zero_mul] at hnm
  have hxn : (xs[3 * (sp - 1) + 1]!.toNat : Rat) ≠ 0 := natCast_rat_ne_zero hnPos
  by_cases hsg : (xs[3 * (sp - 1)]! == 1#64) = true
  · simp only [hsg, ↓reduceIte] at hnm
    exact hxn (by simpa [Rat.neg_neg, Rat.neg_zero] using congrArg (-·) hnm)
  · simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hnm
    exact hxn hnm

private theorem bv64_toInt_nonneg_of_msb0 (ew : BitVec 64) (h : ew >>> 63#64 = 0#64) :
    0 ≤ ew.toInt := by
  have ht := congrArg BitVec.toNat h
  change (ew >>> (63#64 : BitVec 64).toNat).toNat = 0 at ht
  rw [BitVec.toNat_ushiftRight, show (63#64 : BitVec 64).toNat = 63 by rfl,
    Nat.shiftRight_eq_div_pow] at ht
  have hlt : ew.toNat < 2 ^ 63 := (Nat.div_eq_zero_iff.mp ht).resolve_left (by decide)
  rw [BitVec.toInt_eq_toNat_cond]
  simp [show 2 * ew.toNat < 2 ^ 64 by omega]

private theorem eval_tag23_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)}
    {wordsPtr stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {rstk : List Rat} {Js : Cont [i64, i64]}
    {rest : Expr Val Cont [i64]}
    (hMul : Γ.Has "frat_i64_mul" fratI64MulSpec)
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64)
    (_hmaxStk : 3 * maxStk.toNat ≤ stk.length) (hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ (array64 wordsPtr wXs ⋆ R)) ml)
    (hExit : ExitOk Q stkPtr (array64 wordsPtr wXs ⋆ R) stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js)
    (hRest : tag ≠ 2#64 → tag ≠ 3#64 → wp Γ Q X rest ml) :
    wp Γ Q X
      (Expr.group (fun (_Js_2 : Tup Cont [[]]) => Blocks.cons (fun (_p17 : Tup Val []) =>
        Expr.let_ (op2 (.cmp CmpOp.ult i64 Ty.bool) (Arg.var sp) (Arg.imm 2#64))
          fun (p18 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p18.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.group (fun (_Js_3 : Tup Cont [[]]) => Blocks.cons (fun (_p19 : Tup Val []) =>
            Expr.call (as := [i64, i64]) (bs := [i64]) "frat_i64_mul"
              (Arg.var stkPtr, Arg.var sp, ()) fun (p : Tup Val [i64]) =>
            Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 1#64))
              fun (p20 : Tup Val [Ty.bool]) =>
            Expr.jnz (Arg.var p20.fst) (Expr.ret (Arg.var p.fst, ()))
              (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun (p' : Tup Val [i64]) =>
               Expr.jump Js (Arg.var pos1, Arg.var p'.fst, ()))) Blocks.nil)
          fun (Js_mul : Tup Cont [[]]) =>
          Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 3#64))
            fun (p19 : Tup Val [Ty.bool]) =>
          Expr.jnz (Arg.var p19.fst)
            (Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun (p20 : Tup Val [i64]) =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var p20.fst))
               fun (p21 : Tup Val [i64]) =>
             Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p21.fst))
               fun (p : Tup Val [i64]) =>
             Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun (p22 : Tup Val [i64]) =>
             Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p22.fst))
               fun (p23 : Tup Val [i64]) =>
             Expr.load i64 (Arg.var p23.fst) fun ld =>
             Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var ld) (Arg.imm 0#64))
               fun (p24 : Tup Val [Ty.bool]) =>
             Expr.jnz (Arg.var p24.fst) (Expr.ret (Arg.imm 0#64, ()))
               (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                  fun (p25 : Tup Val [i64]) =>
                Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p25.fst))
                  fun (p26 : Tup Val [i64]) =>
                Expr.load i64 (Arg.var p26.fst) fun ld_1 =>
                Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                  fun (p27 : Tup Val [i64]) =>
                Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p27.fst))
                  fun (p28 : Tup Val [i64]) =>
                Expr.store (Arg.var ld_1) (Arg.var p28.fst)
                  (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                    fun (p29 : Tup Val [i64]) =>
                   Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p29.fst))
                     fun (p' : Tup Val [i64]) =>
                   Expr.store (Arg.var ld) (Arg.var p'.fst) (Expr.jump Js_mul.fst ()))))
            (Expr.jump Js_mul.fst ()))) Blocks.nil)
      (fun (Js_2 : Tup Cont [[]]) =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 2#64))
          fun (p17 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p17.fst) (Expr.jump Js_2.fst ())
          (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 3#64))
            fun (p18 : Tup Val [Ty.bool]) =>
           Expr.jnz (Arg.var p18.fst) (Expr.jump Js_2.fst ()) rest))) ml := by
  intro ⟨J23, ⟨⟩⟩ ⟨hJ23, _⟩
  have hRun : (tag = 2#64 ∨ tag = 3#64) → J23 () ml := by
    intro htag23
    apply hJ23 () ml
    refine wp_step_cmp_i64 .ult ?_
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits] at hspB
      have hsp2 : 2 ≤ sp.toNat := by
        have h := of_decide_eq_false hspB
        rw [show (2#64 : BitVec 64).toNat = 2 by rfl] at h
        omega
      rcases h0 : rstk with _ | ⟨b, _ | ⟨a, restR⟩⟩
      · exfalso; have := hinv.2.1; rw [h0] at this; simp at this; omega
      · exfalso; have := hinv.2.1; rw [h0] at this; simp at this; omega
      have hinvBA : I64StackInv stk sp.toNat (b :: a :: restR) := by simpa [h0] using hinv
      have hstkLt : 3 * (sp.toNat - 1) + 2 < stk.length := by have := hinv.1; omega
      have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (1#64 : BitVec 64).toNat = 1 by rfl]; omega)),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      intro ⟨Jmul, ⟨⟩⟩ ⟨hJmul, _⟩
      let target : Rat := if tag = 3#64 then b⁻¹ else b
      have hDoMul : ∀ (stk' : List (BitVec 64)) (ml' : Mem 64),
          stk'.length = stk.length →
          (tag = 3#64 → b ≠ 0) →
          I64StackInv stk' sp.toNat (target :: a :: restR) →
          (array64 stkPtr stk' ⋆ (array64 wordsPtr wXs ⋆ R)) ml' →
          Jmul () ml' := by
        intro stk' ml' hlen' hbnz hinv' hm'
        apply hJmul () ml'
        refine wp_step_call hMul ?_
        dsimp only [fratI64MulSpec, vals, Arg.val]
        refine ⟨stk', target :: a :: restR, target, a, restR, array64 wordsPtr wXs ⋆ R,
          hsp2, rfl, hinv', hm', fun rc xs'' m'' hlen'' hrc hinv'' hm'' => ?_⟩
        refine wp_step_cmp_i64 .ne ?_
        rw [wp_jnz]
        constructor
        · intro hrcNe1B
          dsimp only [Arg.val, CmpOp.evalBits] at hrcNe1B
          have hrcNe1 : rc ≠ 1#64 := of_decide_eq_true hrcNe1B
          have hrc2 : rc = 2#64 := hrc.elim (fun h => absurd h hrcNe1) id
          rw [wp_ret]
          exact hExit rc xs'' m'' (Or.inr hrc2) (by omega) hm''
        · intro hrc1B
          dsimp only [Arg.val, CmpOp.evalBits] at hrc1B
          have hrc1 : rc = 1#64 := Classical.not_not.mp (of_decide_eq_false hrc1B)
          have hinv2 := hinv'' hrc1
          rw [← hsub1] at hinv2
          refine wp_step_sub_i64 ?_
          rw [wp_jump]
          dsimp only [Arg.val]
          have hpos1N : pos1.toNat = pos.toNat + 1 := by
            rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
            rw [limbsVal_drop_mask64 hposLt, hld]
          have hres : a * target = if tag = 3#64 then a / b else a * b := by
            dsimp only [target]
            by_cases h3 : tag = 3#64
            · simp [h3, Rat.div_def]
            · simp [h3]
          have hstep : stepRpnRat (wXs.length - pos.toNat)
              (limbsVal wXs >>> (64 * pos.toNat)) rstk =
              some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
                (a * target) :: restR) := by
            rw [h0, hres]
            rcases htag23 with heq2 | heq3
            · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 2 := by
                rw [hw]; have := congrArg BitVec.toNat heq2; rw [htag] at this
                simpa [BitVec.toNat_and] using this
              have hne3 : tag ≠ 3#64 := by rw [heq2]; decide
              rw [ite_eq_right hne3, stepRpnRat_tag2 (by omega) htagW, hpos1N, nat_shift_drop_one,
                show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
            · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 3 := by
                rw [hw]; have := congrArg BitVec.toNat heq3; rw [htag] at this
                simpa [BitVec.toNat_and] using this
              rw [ite_eq_left heq3, stepRpnRat_tag3 (by omega) htagW (hbnz heq3), hpos1N,
                nat_shift_drop_one,
                show wXs.length - (pos.toNat + 1) = wXs.length - pos.toNat - 1 by omega]
          exact hJs pos1 (sp - 1#64) xs'' _ (wXs.length - pos1.toNat)
            (limbsVal wXs >>> (64 * pos1.toNat)) m'' (by omega) (by omega) (by omega) hinv2
            hstep rfl rfl hm''
      refine wp_step_cmp_i64 .eq ?_
      rw [wp_jnz]
      constructor
      · intro heq3B
        dsimp only [Arg.val, CmpOp.evalBits] at heq3B
        have heq3 : tag = 3#64 := of_decide_eq_true heq3B
        refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        have ha1 : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 1#64 * 8#64)).val =
            stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 1)) := by
          dsimp only [Arg.val]
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 by rfl,
            bv64_slot_addr stkPtr (sp - 1#64) 1, hsub1]
        refine wp_load_array64 ha1 (by omega) hm ?_
        refine wp_step_cmp_i64 .eq ?_
        rw [wp_jnz]
        constructor
        · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
        · intro hnNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hnNzB
          have hnNz : stk[3 * (sp.toNat - 1) + 1]! ≠ 0#64 := by
            rw [getElem!_pos stk _ (by omega)]; exact of_decide_eq_false hnNzB
          have ha2 : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 2#64 * 8#64)).val =
              stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 2)) := by
            dsimp only [Arg.val]
            rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 by rfl,
              bv64_slot_addr stkPtr (sp - 1#64) 2, hsub1]
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 ha2 (by omega) hm ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_store_array64 ha1 (by omega) hm ?_
          intro m1 hm1
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_store_array64 ha2 (by simp [List.length_set]; omega) hm1 ?_
          intro m2 hm2
          rw [wp_jump]
          dsimp only [Arg.val] at hm2 ⊢
          have hinvS := i64StackInv_set12_inv (by omega) hinvBA hnNz
          dsimp only at hinvS
          rw [getElem!_pos stk (3 * (sp.toNat - 1) + 1) (by omega),
            getElem!_pos stk (3 * (sp.toNat - 1) + 2) (by omega)] at hinvS
          have hbNz := i64Slot_top_ne_zero (by omega) hinvBA hnNz
          have htgt : target = b⁻¹ := by dsimp only [target]; rw [ite_eq_left heq3]
          exact hDoMul _ m2 (by simp [List.length_set]) (fun _ => hbNz) (by rwa [htgt]) hm2
      · intro hne3B
        dsimp only [Arg.val, CmpOp.evalBits] at hne3B
        have hne3 : tag ≠ 3#64 := of_decide_eq_false hne3B
        rw [wp_jump]
        have htgt : target = b := by dsimp only [target]; rw [ite_eq_right hne3]
        exact hDoMul stk ml rfl (fun h => absurd h hne3) (by rwa [htgt]) hm
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro heq2B
    dsimp only [Arg.val, CmpOp.evalBits] at heq2B
    rw [wp_jump]
    exact hRun (Or.inl (of_decide_eq_true heq2B))
  · intro hne2B
    dsimp only [Arg.val, CmpOp.evalBits] at hne2B
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro heq3B
      dsimp only [Arg.val, CmpOp.evalBits] at heq3B
      rw [wp_jump]
      exact hRun (Or.inr (of_decide_eq_true heq3B))
    · intro hne3B
      dsimp only [Arg.val, CmpOp.evalBits] at hne3B
      exact hRest (of_decide_eq_false hne2B) (of_decide_eq_false hne3B)

private theorem list_extract_getElem!_3 {xs : List (BitVec 64)} {off k : Nat}
    (hk : k < 3) (hoff : off + 3 ≤ xs.length) :
    (xs.extract off (off + 3))[k]! = xs[off + k]! := by
  have hl : (xs.extract off (off + 3)).length = 3 := by simp [List.extract]; omega
  rw [getElem!_pos _ k (by omega), getElem!_pos _ (off + k) (by omega)]
  simp [List.extract]

private theorem list_join3_pres {xs mid : List (BitVec 64)} {off : Nat}
    (hmid : mid.length = 3) (hoff : off + 3 ≤ xs.length) :
    let xs' := xs.take off ++ mid ++ xs.drop (off + 3)
    (∀ j, j < off → xs'[j]! = xs[j]!) ∧
    xs'[off]! = mid[0]! ∧ xs'[off + 1]! = mid[1]! ∧ xs'[off + 2]! = mid[2]! := by
  intro xs'
  have hpLen : (xs.take off).length = off := by simp [List.length_take]; omega
  have hxLen : xs'.length = xs.length := by
    simp [xs', List.length_append, List.length_take, List.length_drop]; omega
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [getElem!_pos _ j (by omega), getElem!_pos _ j (by omega)]
    dsimp only [xs']
    rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_left (by omega), List.getElem_take]
  · rw [getElem!_pos _ off (by omega), getElem!_pos _ 0 (by omega)]
    dsimp only [xs']
    rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp [hpLen]
  · rw [getElem!_pos _ (off + 1) (by omega), getElem!_pos _ 1 (by omega)]
    dsimp only [xs']
    rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp [hpLen]
  · rw [getElem!_pos _ (off + 2) (by omega), getElem!_pos _ 2 (by omega)]
    dsimp only [xs']
    rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp [hpLen]

private theorem eval_tag67_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wXs stk : List (BitVec 64)}
    {wordsPtr nWords stkPtr maxStk pos pos1 sp ld tag : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {rstk : List Rat} {Js : Cont [i64, i64]}
    (hPow : Γ.Has "frat_i64_pow" fratI64PowSpec)
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hnWords : nWords.toNat = wXs.length) (hpos1 : pos1 = pos + 1#64)
    (_hmaxStk : 3 * maxStk.toNat ≤ stk.length) (hspLe : sp.toNat ≤ maxStk.toNat)
    (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (hinv : I64StackInv stk sp.toNat rstk)
    (hm : (array64 stkPtr stk ⋆ (array64 wordsPtr wXs ⋆ R)) ml)
    (hExit : ExitOk Q stkPtr (array64 wordsPtr wXs ⋆ R) stk.length)
    (hJs : StepJoinOk wXs stk.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
      (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js) :
    wp Γ Q X
      (Expr.group (fun (_Js_3 : Tup Cont [[]]) => Blocks.cons (fun (_p19 : Tup Val []) =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var sp) (Arg.imm 0#64))
          fun (p20 : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p20.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.let_ (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var pos1) (Arg.var nWords))
            fun (p21 : Tup Val [Ty.bool]) =>
           Expr.jnz (Arg.var p21.fst) (Expr.ret (Arg.imm 0#64, ()))
             (Expr.let_ (op2 (.mul i64) (Arg.var pos1) (Arg.imm 8#64))
                fun (p22 : Tup Val [i64]) =>
              Expr.let_ (op2 (.add i64) (Arg.var wordsPtr) (Arg.var p22.fst))
                fun (p23 : Tup Val [i64]) =>
              Expr.load i64 (Arg.var p23.fst) fun ld_ew =>
              Expr.let_ (op2 (.add i64) (Arg.var pos1) (Arg.imm 1#64))
                fun (p24 : Tup Val [i64]) =>
              Expr.let_ (op2 (.sub i64) (Arg.var sp) (Arg.imm 1#64)) fun (p25 : Tup Val [i64]) =>
              Expr.let_ (op2 (.mul i64) (Arg.imm 24#64) (Arg.var p25.fst))
                fun (p26 : Tup Val [i64]) =>
              Expr.let_ (op2 (.add i64) (Arg.var stkPtr) (Arg.var p26.fst))
                fun (p : Tup Val [i64]) =>
              Expr.group (fun (_Js_4 : Tup Cont [[i64]]) => Blocks.cons
                (fun (p27 : Tup Val [i64]) =>
                 Expr.call (as := [i64, i64]) (bs := [i64]) "frat_i64_pow"
                   (Arg.var p.fst, Arg.var p27.fst, ()) fun (p' : Tup Val [i64]) =>
                 Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p'.fst) (Arg.imm 1#64))
                   fun (p28 : Tup Val [Ty.bool]) =>
                 Expr.jnz (Arg.var p28.fst) (Expr.ret (Arg.var p'.fst, ()))
                   (Expr.jump Js (Arg.var p24.fst, Arg.var sp, ()))) Blocks.nil)
              fun (Js_4 : Tup Cont [[i64]]) =>
              Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 7#64))
                fun (p27 : Tup Val [Ty.bool]) =>
              Expr.jnz (Arg.var p27.fst)
                (Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 63#32))
                   fun (p28 : Tup Val [i64]) =>
                 Expr.let_ (op2 (.lshr i64) (Arg.var ld_ew) (Arg.var p28.fst))
                   fun (p29 : Tup Val [i64]) =>
                 Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p29.fst) (Arg.imm 0#64))
                   fun (p30 : Tup Val [Ty.bool]) =>
                 Expr.jnz (Arg.var p30.fst)
                   (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                      fun (p31 : Tup Val [i64]) =>
                    Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p31.fst))
                      fun (p32 : Tup Val [i64]) =>
                    Expr.load i64 (Arg.var p32.fst) fun ld_1 =>
                    Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var ld_1) (Arg.imm 0#64))
                      fun (p33 : Tup Val [Ty.bool]) =>
                    Expr.jnz (Arg.var p33.fst) (Expr.ret (Arg.imm 0#64, ()))
                      (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                         fun (p34 : Tup Val [i64]) =>
                       Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p34.fst))
                         fun (p35 : Tup Val [i64]) =>
                       Expr.load i64 (Arg.var p35.fst) fun ld_2 =>
                       Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64))
                         fun (p36 : Tup Val [i64]) =>
                       Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p36.fst))
                         fun (p37 : Tup Val [i64]) =>
                       Expr.store (Arg.var ld_2) (Arg.var p37.fst)
                         (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64))
                            fun (p38 : Tup Val [i64]) =>
                          Expr.let_ (op2 (.add i64) (Arg.var p.fst) (Arg.var p38.fst))
                            fun (p' : Tup Val [i64]) =>
                          Expr.store (Arg.var ld_1) (Arg.var p'.fst)
                            (Expr.let_ (op2 (.sub i64) (Arg.imm 0#64) (Arg.var ld_ew))
                               fun (p'' : Tup Val [i64]) =>
                             Expr.jump Js_4.fst (Arg.var p''.fst, ())))))
                   (Expr.jump Js_4.fst (Arg.var ld_ew, ())))
                (Expr.jump Js_4.fst (Arg.var ld_ew, ()))))) Blocks.nil)
      (fun (Js_3 : Tup Cont [[]]) =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 6#64))
          fun (p : Tup Val [Ty.bool]) =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js_3.fst ())
          (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var tag) (Arg.imm 7#64))
            fun (p' : Tup Val [Ty.bool]) =>
           Expr.jnz (Arg.var p'.fst) (Expr.jump Js_3.fst ())
             (Expr.ret (Arg.imm 0#64, ()))))) ml := by
  intro ⟨J67, ⟨⟩⟩ ⟨hJ67, _⟩
  have hRun : (tag = 6#64 ∨ tag = 7#64) → J67 () ml := by
    intro htag67
    apply hJ67 () ml
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
    · intro hspB
      dsimp only [Arg.val, CmpOp.evalBits] at hspB
      have hsp1 : 1 ≤ sp.toNat := by
        by_cases hz : sp.toNat = 0
        · exfalso; exact of_decide_eq_false hspB (BitVec.eq_of_toNat_eq (by simpa using hz))
        · omega
      rcases h0 : rstk with _ | ⟨a, restR⟩
      · exfalso; have := hinv.2.1; rw [h0] at this; simp at this; omega
      have hinvA : I64StackInv stk sp.toNat (a :: restR) := by simpa [h0] using hinv
      have hstkLt : 3 * (sp.toNat - 1) + 2 < stk.length := by have := hinv.1; omega
      have hpos1N : pos1.toNat = pos.toNat + 1 := by
        rw [hpos1, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      refine wp_step_cmp_i64 .uge ?_
      rw [wp_jnz]
      constructor
      · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
      · intro hremB
        dsimp only [Arg.val, CmpOp.evalBits] at hremB
        have hpos1Lt : pos1.toNat < wXs.length := by
          have h := of_decide_eq_false hremB; rw [hnWords] at h; omega
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_load_words (idx := pos1.toNat)
          (by dsimp only [Arg.val]; exact bv64_words_addr wordsPtr pos1) hpos1Lt hm ?_
        have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                rw [show (1#64 : BitVec 64).toNat = 1 by rfl]; omega)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
        refine wp_step_add_i64 ?_; refine wp_step_sub_i64 ?_
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        dsimp only [Arg.val]
        intro ⟨Jpow, ⟨⟩⟩ ⟨hJpow, _⟩
        let ew := wXs[pos1.toNat]!
        have hDoPow : ∀ (stk' : List (BitVec 64)) (expAbs : BitVec 64) (baseQ : Rat)
            (ml' : Mem 64), stk'.length = stk.length →
            (tag = 6#64 → expAbs = ew ∧ baseQ = a) →
            (tag = 7#64 →
              ¬ (ew.toInt < 0 ∧ a = 0) ∧
              baseQ ^ expAbs.toNat = a ^ ew.toInt) →
            I64StackInv stk' sp.toNat (baseQ :: restR) →
            (array64 stkPtr stk' ⋆ (array64 wordsPtr wXs ⋆ R)) ml' →
            Jpow (expAbs, ()) ml' := by
          intro stk' expAbs baseQ ml' hlen' hcase6 hcase7 hinv' hm'
          apply hJpow (expAbs, ()) ml'
          let off := 3 * (sp.toNat - 1)
          let pre := stk'.take off
          let mid := stk'.extract off (off + 3)
          let post := stk'.drop (off + 3)
          have hoffLe : off + 3 ≤ stk'.length := by omega
          have hmidLen : mid.length = 3 := by simp [mid]; omega
          have hslotMid : I64SlotInv mid[0]! mid[1]! mid[2]! baseQ := by
            have htop' := i64StackInv_top hsp1 hinv'
            rw [list_extract_getElem!_3 (by omega) hoffLe,
              list_extract_getElem!_3 (by omega) hoffLe,
              list_extract_getElem!_3 (by omega) hoffLe]
            exact htop'
          have hslotAddr : stkPtr + 24#64 * (sp - 1#64) =
              stkPtr + BitVec.ofNat 64 (8 * off) := by
            have hs := bv64_slot_addr stkPtr (sp - 1#64) 0
            rw [show BitVec.ofNat 64 0 * 8#64 = 0#64 by decide, BitVec.add_zero, hsub1,
              Nat.add_zero] at hs
            exact hs
          have hmSplit : (array64 (stkPtr + 24#64 * (sp - 1#64)) mid ⋆
              (array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (off + 3))) post ⋆
                (array64 wordsPtr wXs ⋆ R))) ml' := by
            have he := array64_extract_range stkPtr stk' off 3 hoffLe
            rw [hslotAddr]
            have heqP : (array64 stkPtr stk' ⋆ (array64 wordsPtr wXs ⋆ R)) =
                (array64 (stkPtr + BitVec.ofNat 64 (8 * off)) mid ⋆
                  (array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (off + 3))) post ⋆
                    (array64 wordsPtr wXs ⋆ R))) := by
              rw [he]; ac_rfl
            exact heqP ▸ hm'
          refine wp_step_call hPow ?_
          dsimp only [fratI64PowSpec, vals, Arg.val]
          refine ⟨mid, baseQ, array64 stkPtr pre ⋆
              array64 (stkPtr + BitVec.ofNat 64 (8 * (off + 3))) post ⋆
              (array64 wordsPtr wXs ⋆ R),
            by omega, hslotMid, hmSplit, fun rc mid' m'' hlenM hrc hslotM hm'' => ?_⟩
          have hjoin := array64_join_range stkPtr stk' pre mid' post off 3 rfl rfl
            (by simp [pre, List.length_take]; omega) (by omega) hoffLe
          let stk'' := pre ++ mid' ++ post
          have hm''Full : (array64 stkPtr stk'' ⋆ (array64 wordsPtr wXs ⋆ R)) m'' := by
            have heqJ : (array64 (stkPtr + 24#64 * (sp - 1#64)) mid' ⋆
                (array64 stkPtr pre ⋆
                  array64 (stkPtr + BitVec.ofNat 64 (8 * (off + 3))) post ⋆
                  (array64 wordsPtr wXs ⋆ R))) =
                (array64 stkPtr stk'' ⋆ (array64 wordsPtr wXs ⋆ R)) := by
              rw [hslotAddr, ← hjoin.2.2]; ac_rfl
            exact heqJ ▸ hm''
          refine wp_step_cmp_i64 .ne ?_
          rw [wp_jnz]
          constructor
          · intro hrcNe1B
            dsimp only [Arg.val, CmpOp.evalBits] at hrcNe1B
            have hrcNe1 : rc ≠ 1#64 := of_decide_eq_true hrcNe1B
            have hrc2 : rc = 2#64 := hrc.elim (fun h => absurd h hrcNe1) id
            rw [wp_ret]
            exact hExit rc stk'' m'' (Or.inr hrc2) (by rw [hjoin.1]; omega) hm''Full
          · intro hrc1B
            dsimp only [Arg.val, CmpOp.evalBits] at hrc1B
            have hrc1 : rc = 1#64 := Classical.not_not.mp (of_decide_eq_false hrc1B)
            have hsm := hslotM hrc1
            have hpresJ := list_join3_pres (xs := stk') (mid := mid') (off := off)
              (by omega) hoffLe
            dsimp only at hpresJ
            have hslotS'' : I64SlotInv stk''[off]! stk''[off + 1]! stk''[off + 2]!
                (baseQ ^ expAbs.toNat) := by
              rw [hpresJ.2.1, hpresJ.2.2.1, hpresJ.2.2.2]; exact hsm
            have hstk''Len : stk''.length = stk.length := by
              dsimp only [stk'', pre, post]; rw [hjoin.1, hlen']
            have hstk''Len' : stk''.length = stk'.length := by rw [hstk''Len, hlen']
            have hinv'' := i64StackInv_write_range hsp1 hinv' hstk''Len' hpresJ.1 hslotS''
            rw [wp_jump]
            have hpos2N : (pos1 + 1#64).toNat = pos.toNat + 2 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), hpos1N, Nat.mod_eq_of_lt (by omega)]
            have hw : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) = ld.toNat := by
              rw [limbsVal_drop_mask64 hposLt, hld]
            have hewW : ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) &&& mask64) = ew.toNat := by
              rw [nat_shift_drop_one, ← hpos1N, limbsVal_drop_mask64 hpos1Lt]
            have hstep : stepRpnRat (wXs.length - pos.toNat)
                (limbsVal wXs >>> (64 * pos.toNat)) rstk =
                some (wXs.length - (pos1 + 1#64).toNat,
                  limbsVal wXs >>> (64 * (pos1 + 1#64).toNat),
                  (baseQ ^ expAbs.toNat) :: restR) := by
              rw [h0]
              rcases htag67 with heq6 | heq7
              · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 6 := by
                  rw [hw]; have := congrArg BitVec.toNat heq6; rw [htag] at this
                  simpa [BitVec.toNat_and] using this
                have hc6 := hcase6 heq6
                rw [stepRpnRat_tag6 (by omega) htagW, hc6.1, hc6.2, hewW, hpos2N,
                  nat_shift_drop_one, nat_shift_drop_one,
                  show wXs.length - (pos.toNat + 2) = wXs.length - pos.toNat - 2 by omega,
                  show 64 * (pos.toNat + 2) = 64 * (pos.toNat + 1) + 64 by omega]
              · have htagW : (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = 7 := by
                  rw [hw]; have := congrArg BitVec.toNat heq7; rw [htag] at this
                  simpa [BitVec.toNat_and] using this
                have hc7 := hcase7 heq7
                have hewBV :
                    BitVec.ofNat 64 ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) &&& mask64) =
                    ew := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hewW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ew.isLt]
                have hdiv0 : ¬ ((BitVec.ofNat 64 ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) &&&
                    mask64)).toInt < 0 ∧ a = 0) := by
                  rw [hewBV]; exact hc7.1
                rw [stepRpnRat_tag7 (by omega) htagW hdiv0, hewBV, hc7.2, hpos2N,
                  nat_shift_drop_one, nat_shift_drop_one,
                  show wXs.length - (pos.toNat + 2) = wXs.length - pos.toNat - 2 by omega,
                  show 64 * (pos.toNat + 2) = 64 * (pos.toNat + 1) + 64 by omega]
            exact hJs (pos1 + 1#64) sp stk'' _ (wXs.length - (pos1 + 1#64).toNat)
              (limbsVal wXs >>> (64 * (pos1 + 1#64).toNat)) m'' (by omega) hspLe hstk''Len
              hinv'' hstep rfl rfl hm''Full
        refine wp_step_cmp_i64 .eq ?_
        rw [wp_jnz]
        constructor
        · intro heq7B
          dsimp only [Arg.val, CmpOp.evalBits] at heq7B
          have heq7 : tag = 7#64 := of_decide_eq_true heq7B
          refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
          refine wp_step_cmp_i64 .ne ?_
          rw [wp_jnz]
          constructor
          · intro hmsbNzB
            dsimp only [Arg.val, CmpOp.evalBits] at hmsbNzB
            have hmsbNz : ew >>> 63#64 ≠ 0#64 := by
              have h := of_decide_eq_true hmsbNzB
              rw [show (BitVec.signExtend 64 63#32).toNat % 64 = 63 by decide] at h
              exact h
            refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
            have ha1 : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 1#64 * 8#64)).val =
                stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 1)) := by
              dsimp only [Arg.val]
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 by rfl,
                bv64_slot_addr stkPtr (sp - 1#64) 1, hsub1]
            refine wp_load_array64 ha1 (by omega) hm ?_
            refine wp_step_cmp_i64 .eq ?_
            rw [wp_jnz]
            constructor
            · intro _; rw [wp_ret]; exact hExit 0#64 stk ml (Or.inl rfl) rfl hm
            · intro hnNzB
              dsimp only [Arg.val, CmpOp.evalBits] at hnNzB
              have hnNz : stk[3 * (sp.toNat - 1) + 1]! ≠ 0#64 := by
                rw [getElem!_pos stk _ (by omega)]; exact of_decide_eq_false hnNzB
              have ha2 : (Arg.var (t := i64) ((stkPtr + 24#64 * (sp - 1#64)) + 2#64 * 8#64)).val =
                  stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - 1) + 2)) := by
                dsimp only [Arg.val]
                rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 by rfl,
                  bv64_slot_addr stkPtr (sp - 1#64) 2, hsub1]
              refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_load_array64 ha2 (by omega) hm ?_
              refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_store_array64 ha1 (by omega) hm ?_
              intro m1 hm1
              refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_store_array64 ha2 (by simp [List.length_set]; omega) hm1 ?_
              intro m2 hm2
              refine wp_step_sub_i64 ?_
              rw [wp_jump]
              dsimp only [Arg.val] at hm2 ⊢
              have hinvS := i64StackInv_set12_inv hsp1 hinvA hnNz
              dsimp only at hinvS
              rw [getElem!_pos stk (3 * (sp.toNat - 1) + 1) (by omega),
                getElem!_pos stk (3 * (sp.toNat - 1) + 2) (by omega)] at hinvS
              have haNz := i64Slot_top_ne_zero hsp1 hinvA hnNz
              exact hDoPow _ (0#64 - ew) a⁻¹ m2 (by simp [List.length_set])
                (fun h6 => absurd (h6.symm.trans heq7) (by decide))
                (fun _ => ⟨fun h => haNz h.2, (zpow_neg_bv64 a ew hmsbNz).symm⟩)
                hinvS hm2
          · intro hmsb0B
            dsimp only [Arg.val, CmpOp.evalBits] at hmsb0B
            have hmsb0 : ew >>> 63#64 = 0#64 := by
              have h := Classical.not_not.mp (of_decide_eq_false hmsb0B)
              rw [show (BitVec.signExtend 64 63#32).toNat % 64 = 63 by decide] at h
              exact h
            rw [wp_jump]
            exact hDoPow stk ew a ml rfl (fun h6 => absurd (h6.symm.trans heq7) (by decide))
              (fun _ => ⟨fun h => absurd h.1 (Int.not_lt.mpr (bv64_toInt_nonneg_of_msb0 ew hmsb0)),
                (zpow_nonneg_bv64 a ew hmsb0).symm⟩) hinvA hm
        · intro hne7B
          dsimp only [Arg.val, CmpOp.evalBits] at hne7B
          have hne7 : tag ≠ 7#64 := of_decide_eq_false hne7B
          have heq6 : tag = 6#64 := htag67.elim id (fun h => absurd h hne7)
          rw [wp_jump]
          exact hDoPow stk ew a ml rfl (fun _ => ⟨rfl, rfl⟩)
            (fun h7 => absurd h7 hne7) hinvA hm
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro heq6B
    dsimp only [Arg.val, CmpOp.evalBits] at heq6B
    rw [wp_jump]
    exact hRun (Or.inl (of_decide_eq_true heq6B))
  · intro hne6B
    dsimp only [Arg.val, CmpOp.evalBits] at hne6B
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro heq7B
      dsimp only [Arg.val, CmpOp.evalBits] at heq7B
      rw [wp_jump]
      exact hRun (Or.inr (of_decide_eq_true heq7B))
    · intro _
      rw [wp_ret]
      exact hExit 0#64 stk ml (Or.inl rfl) rfl hm

public theorem frat_i64_eval_expr_wp (Γ : Env)
    (hU64 : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    (hAdd : Γ.Has "frat_i64_add" fratI64AddSpec)
    (hMul : Γ.Has "frat_i64_mul" fratI64MulSpec)
    (hPow : Γ.Has "frat_i64_pow" fratI64PowSpec)
    (xs : Tup Val [i64, i64, i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hspec : fratI64EvalExprSpec xs m Q X) :
    Func.wp Γ frat_i64_eval_expr.body xs m Q X := by
  rcases xs with ⟨wordsPtr, nWords, nOps, stkPtr, maxStk, ⟨⟩⟩
  rcases hspec with ⟨wXs, stkXs, R, hnWords, hmaxStk, hwLenBytes, hm, hQ⟩
  have hwLen : wXs.length < 2 ^ 64 := by omega
  have hExit : ExitOk Q stkPtr (array64 wordsPtr wXs ⋆ R) stkXs.length := by
    intro rc stk' m' hrc hlen' hm'
    have hm'' : (array64 wordsPtr wXs ⋆ array64 stkPtr stk' ⋆ R) m' := by
      have heq : (array64 stkPtr stk' ⋆ (array64 wordsPtr wXs ⋆ R)) =
          (array64 wordsPtr wXs ⋆ array64 stkPtr stk' ⋆ R) := by ac_rfl
      exact heq ▸ hm'
    refine hQ rc stk' m' hlen' ?_ (fun h1 => by
      rcases hrc with rfl | rfl <;> simp at h1) hm''
    rcases hrc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  let Inv : Nat → Tup Val [i64, i64, i64] → Mem 64 → Prop :=
    fun n ⟨pos, opsDone, sp, ⟨⟩⟩ ml =>
      ∃ stk' rstk,
        n = nOps.toNat - opsDone.toNat ∧
        opsDone.toNat ≤ nOps.toNat ∧
        pos.toNat ≤ wXs.length ∧
        sp.toNat ≤ maxStk.toNat ∧
        stk'.length = stkXs.length ∧
        I64StackInv stk' sp.toNat rstk ∧
        runRpnPrefix opsDone.toNat wXs.length (limbsVal wXs) [] =
          some (wXs.length - pos.toNat, limbsVal wXs >>> (64 * pos.toNat), rstk) ∧
        (array64 stkPtr stk' ⋆ (array64 wordsPtr wXs ⋆ R)) ml
  dsimp only [Func.wp, frat_i64_eval_expr, frat_i64_eval_expr_body]
  refine wp_loop_group Inv ?_ ?_
  · rintro J n ⟨pos, opsDone, sp, ⟨⟩⟩ ml hIH ⟨stk', rstk, hn, hopsLe, hposLe, hspLe, hlen, hinv,
      hpre, hmL⟩
    dsimp only [Blocks.get_here]
    refine wp_step_cmp_i64 .ult ?_
    rw [wp_jnz]
    constructor
    · intro hltB
      dsimp only [Arg.val, CmpOp.evalBits] at hltB
      have hopsLt : opsDone.toNat < nOps.toNat := of_decide_eq_true hltB
      refine wp_step_cmp_i64 .uge ?_
      rw [wp_jnz]
      constructor
      · intro _; rw [wp_ret]; exact hExit 0#64 stk' ml (Or.inl rfl) hlen hmL
      · intro hposB
        dsimp only [Arg.val, CmpOp.evalBits] at hposB
        have hposLt : pos.toNat < wXs.length := by
          have h := of_decide_eq_false hposB; rw [hnWords] at h; omega
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_load_words (idx := pos.toNat)
          (by dsimp only [Arg.val]; exact bv64_words_addr wordsPtr pos) hposLt hmL ?_
        refine wp_step_add_i64 ?_; refine wp_step_add_i64 ?_; refine wp_step_and_i64 ?_
        dsimp only [Arg.val]
        intro ⟨Js, ⟨⟩⟩ ⟨hJs, _⟩
        have hStepOk : StepJoinOk wXs stk'.length maxStk stkPtr (array64 wordsPtr wXs ⋆ R)
            (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) rstk Js := by
          intro pos' sp' stk'' rstk' rem' s' ml' hpos' hsp' hlen'' hinv' hstep' rfl rfl hm''
          apply hJs (pos', sp', ()) ml'
          rw [wp_jump]
          dsimp only [vals, Arg.val]
          have hops1N : (opsDone + 1#64).toNat = opsDone.toNat + 1 := by
            have := nOps.isLt
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          have hpre' := runRpnPrefix_snoc hpre hstep'
          rw [← hops1N] at hpre'
          exact hIH (nOps.toNat - (opsDone + 1#64).toNat) (pos', opsDone + 1#64, sp', ()) ml'
            (by omega) ⟨stk'', rstk', rfl, by omega, hpos', hsp', by omega, hinv', hpre', hm''⟩
        have hExit' : ExitOk Q stkPtr (array64 wordsPtr wXs ⋆ R) stk'.length := by
          intro rc stk'' m' hrc hlen'' hm''
          exact hExit rc stk'' m' hrc (by omega) hm''
        have hpos1 : pos + 1#64 = pos + 1#64 := rfl
        have hld : wXs[pos.toNat]! = wXs[pos.toNat]! := rfl
        have htag : (wXs[pos.toNat]! &&& 255#64) = wXs[pos.toNat]! &&& 255#64 := rfl
        refine eval_tag8_wp hposLt hwLen hpos1 (by omega) hspLe hld htag hinv hmL hExit' hStepOk ?_
        intro hne8 J1 hJ1
        dsimp only
        refine eval_tag10_wp hposLt hwLen hpos1 (by omega) hspLe hld htag hinv hmL hExit' hJ1 ?_
        intro hne10 J2 hJ2
        dsimp only
        refine eval_tag9_wp hposLt hwLen hnWords hpos1 (by omega) hspLe hld htag hinv hmL
          hExit' hJ2 ?_
        intro hne9 J3 hJ3
        dsimp only
        refine eval_tag11_wp hU64 hposLt hwLen hnWords hpos1 (by omega) hspLe hld htag hinv hmL
          hExit' hJ3 ?_
        intro hne11 J4 hJ4
        dsimp only
        refine eval_tag5_wp hposLt hwLen hpos1 (by omega) hspLe hld htag hinv hmL hExit' hJ4 ?_
        intro hne5 J5 hJ5
        dsimp only
        refine eval_tag4_wp hposLt hwLen hpos1 (by omega) hspLe hld htag hinv hmL hExit' hJ5 ?_
        intro hne4 J6 hJ6
        dsimp only
        refine eval_tag01_wp hAdd hposLt hwLen hpos1 (by omega) hspLe hld htag hinv hmL
          hExit' hJ6 ?_
        intro hne0 hne1 J7 hJ7
        dsimp only
        refine eval_tag23_wp hMul hposLt hwLen hpos1 (by omega) hspLe hld htag hinv hmL
          hExit' hJ7 ?_
        intro _ _
        exact eval_tag67_wp hPow hposLt hwLen hnWords hpos1 (by omega) hspLe hld htag hinv hmL
          hExit' hJ7
    · intro hgeB
      dsimp only [Arg.val, CmpOp.evalBits] at hgeB
      have hopsEq : opsDone.toNat = nOps.toNat := by
        have h := of_decide_eq_false hgeB; omega
      refine wp_step_cmp_i64 .ne ?_
      rw [wp_jnz]
      constructor
      · intro _; rw [wp_ret]; exact hExit 0#64 stk' ml (Or.inl rfl) hlen hmL
      · intro hposEqB
        dsimp only [Arg.val, CmpOp.evalBits] at hposEqB
        have hposEq : pos.toNat = wXs.length := by
          have h := Classical.not_not.mp (of_decide_eq_false hposEqB)
          have ht := congrArg BitVec.toNat h
          rw [hnWords] at ht; exact ht
        refine wp_step_cmp_i64 .ne ?_
        rw [wp_jnz]
        constructor
        · intro _; rw [wp_ret]; exact hExit 0#64 stk' ml (Or.inl rfl) hlen hmL
        · intro hspEqB
          dsimp only [Arg.val, CmpOp.evalBits] at hspEqB
          have hsp1 : sp.toNat = 1 := by
            have h := Classical.not_not.mp (of_decide_eq_false hspEqB)
            subst h; rfl
          rcases h0 : rstk with _ | ⟨q, _ | _⟩
          · exfalso; have := hinv.2.1; rw [h0] at this; simp at this; omega
          · rw [wp_ret]
            have hm'' : (array64 wordsPtr wXs ⋆ array64 stkPtr stk' ⋆ R) ml := by
              have heq : (array64 stkPtr stk' ⋆ (array64 wordsPtr wXs ⋆ R)) =
                  (array64 wordsPtr wXs ⋆ array64 stkPtr stk' ⋆ R) := by ac_rfl
              exact heq ▸ hmL
            refine hQ 1#64 stk' ml hlen (Or.inr (Or.inl rfl)) (fun _ => ?_) hm''
            rw [hopsEq, hposEq, Nat.sub_self, h0, ← hnWords] at hpre
            have hstk3 : 1 ≤ stk'.length / 3 := by have := hinv.1; omega
            refine ⟨q, runRpnRat_of_runRpnPrefix hpre, hstk3, ?_⟩
            have htop := i64StackInv_top (sp := sp.toNat) (by omega) (by simpa [h0] using hinv)
            simpa [hsp1] using htop
          · exfalso; have := hinv.2.1; rw [h0] at this; simp at this; omega
  · intro J hJ
    rw [wp_jump]
    dsimp only [vals, Arg.val]
    have hstkInv0 : I64StackInv stkXs 0 [] := ⟨by omega, rfl, fun _ h => by omega⟩
    have hm0 : (array64 stkPtr stkXs ⋆ (array64 wordsPtr wXs ⋆ R)) m := by
      have heq : (array64 wordsPtr wXs ⋆ array64 stkPtr stkXs ⋆ R) =
          (array64 stkPtr stkXs ⋆ (array64 wordsPtr wXs ⋆ R)) := by ac_rfl
      exact heq ▸ hm
    refine hJ nOps.toNat (0#64, 0#64, 0#64, ()) m
      ⟨stkXs, [], by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl, hstkInv0,
        by simp [runRpnPrefix], hm0⟩

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
