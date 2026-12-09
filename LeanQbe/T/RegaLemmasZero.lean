module

public import LeanQbe.T.RegaW62Lemmas2

/-!
# Soundness and Label-Cleanliness for `tryMoviZero` (`T.RegaLemmasZero`)

Verifies `tryMoviZero_ok` (proving `T.mach.Run` regardless of whether `Hints.deadFlags` matches
actual flag liveness, because `clob` returned by `T.gpr.moviDeadFlags?` frames every flag fact
via `T.mach.Frame` + `killFlags`/`killRegs`) and `tryMoviZero_clean`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

public theorem ite_some_eq {α : Type} {b : Bool} {x y : α}
    (h : (if b then some x else none) = some y) : b = true ∧ x = y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

public theorem ite_none_eq {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then none else x) = some y) : b = false ∧ x = some y := by
  cases b with
  | true => cases h
  | false => exact ⟨rfl, h⟩

public theorem ite_not_none_eq {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if !b then none else x) = some y) : b = true ∧ x = some y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

public theorem ite_else_none_eq {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then x else none) = some y) : b = true ∧ x = some y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private def MoviZeroSpec (I : Isa) {sig ts : List Ty} (code : OpCode sig ts)
    (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts)
    (c : List I.Directive) (clob : FlagMask) (z32 : Bool) : Prop :=
  ∃ fn rd, I.gpr.moviDeadFlags? = some fn ∧
    c = (fn rd 0#64).1 ∧ clob = (fn rd 0#64).2 ∧
    ((∃ n, n ≤ 64 ∧ z32 = (Nat.beq n 32 && I.frame.bitWidths.contains 32) ∧
        ∃ (ht : ts = [.bits n]), dsts = ht ▸ (.gpr rd, ()) ∧
          ∀ (G : VCtx) (args₁ : Tup (Arg Val) sig) (P : Tup Val ts → Prop),
            TRel (ArgRel G) args₁ args → code.wp (vals args₁) P → P (ht ▸ (0#n, ()))) ∨
     (z32 = false ∧ ∃ (ht : ts = [.bool]), dsts = ht ▸ (.gpr rd, ()) ∧
        ∀ (G : VCtx) (args₁ : Tup (Arg Val) sig) (P : Tup Val ts → Prop),
          TRel (ArgRel G) args₁ args → code.wp (vals args₁) P → P (ht ▸ (false, ()))))

private theorem tryMoviZero_elim {I : Isa} {h : I.Hints} {ip : Nat} {st : SymState I}
    {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts}
    {c : List I.Directive} {clob : FlagMask} {z32 : Bool}
    (ht : tryMoviZero I h ip st code args dsts = some (c, clob, z32)) :
    MoviZeroSpec I code args dsts c clob z32 := by
  delta tryMoviZero at ht
  replace ht := (ite_none_eq ht).2
  cases hmd : I.gpr.moviDeadFlags? with
  | none => rw [hmd] at ht; cases ht
  | some fn =>
    rw [hmd] at ht; dsimp only at ht
    clear h ip st
    cases code with
    | copy t =>
      cases t with
      | bits n =>
        rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
        cases a with
        | var _ => cases ht
        | imm cb =>
          cases d0 with
          | vec _ => cases ht
          | gpr rd =>
            obtain ⟨hcb, heq⟩ := ite_some_eq ht
            simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hcb
            cases heq
            refine ⟨fn, rd, hmd, rfl, rfl, Or.inl ⟨n, hcb.1.1, rfl, rfl, rfl, ?_⟩⟩
            intro G args₁ P hargs hwp
            rcases args₁ with ⟨a₁, ⟨⟩⟩
            cases hargs; rename_i ha _; cases ha
            dsimp only [OpCode.wp, vals, Arg.val] at hwp
            rwa [hcb.2] at hwp
      | bool =>
        rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
        cases a with
        | var _ => cases ht
        | imm b =>
          cases b with
          | true => cases ht
          | false =>
            cases d0 with
            | vec _ | flag _ => cases ht
            | gpr rd =>
              cases ht
              refine ⟨fn, rd, hmd, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, ?_⟩⟩
              intro G args₁ P hargs hwp
              rcases args₁ with ⟨a₁, ⟨⟩⟩
              cases hargs; rename_i ha _; cases ha
              exact hwp
      | float _ | pair _ _ => cases ht
    | ofBool n =>
      rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
      cases a with
      | var _ => cases ht
      | imm b =>
        cases b with
        | true => cases ht
        | false =>
          cases d0 with
          | vec _ => cases ht
          | gpr rd =>
            obtain ⟨hnb, heq⟩ := ite_some_eq ht
            simp only [Bool.and_eq_true, Nat.ble_eq] at hnb
            cases heq
            refine ⟨fn, rd, hmd, rfl, rfl, Or.inl ⟨n, hnb.1, rfl, rfl, rfl, ?_⟩⟩
            intro G args₁ P hargs hwp
            rcases args₁ with ⟨a₁, ⟨⟩⟩
            cases hargs; rename_i ha _; cases ha
            exact hwp
    | bitcast t u hsz =>
      cases t with
      | bits m =>
        cases u with
        | bits n =>
          have hmn : m = n := hsz; subst hmn
          rcases args with ⟨a, ⟨⟩⟩; rcases dsts with ⟨d0, ⟨⟩⟩
          cases a with
          | var _ => cases ht
          | imm cb =>
            cases d0 with
            | vec _ => cases ht
            | gpr rd =>
              obtain ⟨hcb, heq⟩ := ite_some_eq ht
              simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hcb
              cases heq
              refine ⟨fn, rd, hmd, rfl, rfl, Or.inl ⟨m, hcb.1.1.1.1, rfl, rfl, rfl, ?_⟩⟩
              intro G args₁ P hargs hwp
              rcases args₁ with ⟨a₁, ⟨⟩⟩
              cases hargs; rename_i ha _; cases ha
              dsimp only [OpCode.wp, vals, Arg.val, toBits, ofBits] at hwp
              rwa [hcb.2] at hwp
        | _ => cases ht
      | _ => cases ht
    | _ => cases ht

section Lemmas
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop} {hints : T.toIsa.Hints}

public theorem tryMoviZero_ok {G : VCtx} {k ip : Nat} {st : SymState T.toIsa}
    {s : T.mach.MData} {sig ts : List Ty}
    {code : OpCode sig ts} {args₁ : Tup (Arg Val) sig} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst T.Reg T.VReg T.Cond) ts} {P : Tup Val ts → Prop}
    {c : List T.Directive} {clob : FlagMask} {z32 : Bool}
    (hargs : TRel (ArgRel G) args₁ args)
    (hwp : code.wp (vals args₁) P) (hinf : c.IsInfixAt (T.mach.prog host) k)
    (h : tryMoviZero T.toIsa hints ip st code args dsts = some (c, clob, z32))
    (fin : z32 = false → ∀ s',
      (∃ rvs, P rvs ∧ TRel (T.mach.PDstHolds s') dsts rvs) → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (tupDstGprs dsts ++ T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post)
    (fin32 : z32 = true → ∀ {rd} (ht : ts = [.bits 32]),
      dsts = (ht ▸ (PDst.gpr rd, ())) → ∀ s' (rv : BitVec 32), P (ht ▸ (rv, ())) →
      T.mach.getGpr s' rd = rv.setWidth 64 → T.mach.mem s' = T.mach.mem s →
      T.mach.Frame T.gpr.condReads s s' (rd :: T.frame.scratch) [] clob →
      T.mach.Run host (k + c.length) s' post) :
    T.mach.Run host k s post := by
  obtain ⟨fn, rd, hmd, rfl, rfl, hbr⟩ := tryMoviZero_elim h
  rcases hbr with ⟨n, hn, hz, rfl, rfl, hPfn⟩ | ⟨rfl, rfl, rfl, hPfn⟩
  · have hP := hPfn G args₁ P hargs hwp
    refine T.gprSpec.moviDeadFlags?_spec (rd := rd) (c := 0#64) hmd hinf
      fun s' ⟨hrd, hm⟩ hfr => ?_
    by_cases hn32 : n = 32
    · subst hn32
      cases hbw : T.frame.bitWidths.contains 32 with
      | true =>
        have hzt : z32 = true := by rw [hz, hbw]; rfl
        exact fin32 hzt rfl rfl s' 0#32 hP (by simpa using hrd) hm hfr
      | false =>
        have hzf : z32 = false := by rw [hz, hbw]; rfl
        exact fin hzf s' ⟨(0#32, ()), hP, .cons ⟨by decide, by rw [hrd]; rfl⟩ .nil⟩ hm hfr
    · have hzf : z32 = false := by
        have hbeq : Nat.beq n 32 = false :=
          Bool.eq_false_iff.mpr fun hb => hn32 (Nat.beq_eq.mp hb)
        rw [hz, hbeq]; rfl
      refine fin hzf s' ⟨(0#n, ()), hP, .cons ⟨hn, ?_⟩ .nil⟩ hm hfr
      rw [hrd, BitVec.setWidth_zero]
  · have hP := hPfn G args₁ P hargs hwp
    refine T.gprSpec.moviDeadFlags?_spec (rd := rd) (c := 0#64) hmd hinf
      fun s' ⟨hrd, hm⟩ hfr => ?_
    refine fin rfl s' ⟨(false, ()), hP, .cons ?_ .nil⟩ hm hfr
    show GprHolds (T.mach.getGpr s' rd) .bool false
    rw [hrd]; rfl

public theorem tryMoviZero_clean {I : Isa} (hcl : LabelClean I) {h : I.Hints} {ip : Nat}
    {st : SymState I} {sig ts : List Ty} {code : OpCode sig ts} {args : Tup (Arg VNat) sig}
    {dsts : Tup (PDst I.Reg I.VReg I.Cond) ts} {c : List I.Directive} {cl : FlagMask}
    {z32 : Bool} (ht : tryMoviZero I h ip st code args dsts = some (c, cl, z32)) :
    NoLab I c := by
  obtain ⟨fn, rd, hmd, rfl, -, -⟩ := tryMoviZero_elim ht
  exact hcl.moviDeadFlags _ _ _ hmd

end Lemmas
end Rega
end LeanQbe.T
