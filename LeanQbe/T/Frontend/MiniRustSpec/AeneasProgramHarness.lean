/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.ScalarLangKit

/-!
# Finite `SafeStepsIO`, Canonical `u64` Harness AST & Relocation Invariants (`AeneasProgramHarness`)

Foundational whole-program combinators, harness AST definitions, and address-relocation memory
invariants over unmodified AeneasBelt `MiniRust.Machine` (`<= std3`, `0` sorry, `0` axiom):

1. **`FinSafeStepsIO` & `finSafeStepsIO_intersect_safeStepsIO`**: finite inductive,
   `.predict`-free counterpart to `Specr.SafeStepsIO` with non-empty `.pick` witnesses, supporting
   `FinSafeStepsIO.toSafeStepsIO`, `FinSafeStepsIO.toSafeSteps`, and universal trace intersection
   with coinductive `SafeStepsIO`.
2. **`aeneasReach_to_safeStepsIO`**: lifts inductive `AeneasMachineReach` into coinductive
   `SafeStepsIO`.
3. **`mkU64BinHarnessProg`, `checkWf_mkU64BinHarnessProg` & `nat_print_line_inj`**: canonical
   2-function `(u64, u64) -> u64` whole-program AeneasBelt harness (`start` calls `targetFn(a, b)`,
   prints the `u64` result line to `.Stdout`, and exits), static `Program.checkWf` reduction, and
   exact integer stdout-line injectivity (`int_print_line_inj`, `nat_print_line_inj`).
4. **Pigeonhole Allocation Witness & `MemFrameInv`**: non-empty `BasicMemory.allocate` witness
   (`basicMem_allocate_nonempty_le8`), `basicMemory_leakCheck_noHeap`, `encode_u64_inv`, and
   address-relocation frame invariant (`RelList`, `AllocShapeEq`, `MemFrameInv`).
5. **`pureLocalScalarFn_checkWf_prog_irrel` & `pureLocalScalarFn_checkWf_ok`**: program
   irrelevance and direct static well-formedness (`Function.checkWf X86_64 = .ok ()`) for any
   `PureLocalScalarFn`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

/-! ## 1. Finite Predict-Free `FinSafeStepsIO` & Canonical `u64` Harness AST -/

@[expose] public section

/-- Finite inductive, `.predict`-free counterpart to `Specr.SafeStepsIO` where every demonic
`.pick` node also carries a `Nonempty` witness.
Implies coinductive `SafeStepsIO` (`FinSafeStepsIO.toSafeStepsIO`) and intersects any
coinductive `SafeStepsIO` theorem to yield a common terminating `(e, out', err')` outcome
(`finSafeStepsIO_intersect_safeStepsIO`). -/
inductive FinSafeStepsIO {Prov S ERes : Type}
    (step : S → SpecTree Prov (Except ERes S))
    (TermOk : ERes → String → String → Prop) :
    String → String → SpecTree Prov (Except ERes S) → Prop where
  | term (e : ERes) (out err : String) :
      TermOk e out err → FinSafeStepsIO step TermOk out err (.ret (.error e))
  | next (s' : S) (out err : String) :
      FinSafeStepsIO step TermOk out err (step s') →
      FinSafeStepsIO step TermOk out err (.ret (.ok s'))
  | write (st : DynWrite) (text out err : String)
      (k : Unit → SpecTree Prov (Except ERes S)) :
      FinSafeStepsIO step TermOk
        (match st with | .Stdout => out ++ text | .Stderr => out)
        (match st with | .Stdout => err | .Stderr => err ++ text)
        (k ()) →
      FinSafeStepsIO step TermOk out err (.vis (.write st text) k)
  | pick (dom : ChoiceType Prov) (distr : Option dom.Distr) (pred : dom.Carrier → Bool)
      (out err : String)
      (k : { x : dom.Carrier // pred x = true } → SpecTree Prov (Except ERes S)) :
      Nonempty { x : dom.Carrier // pred x = true } →
      (∀ x, FinSafeStepsIO step TermOk out err (k x)) →
      FinSafeStepsIO step TermOk out err (.vis (.pick dom distr pred) k)

/-- Entry-point `FnName` (`0`) of the canonical 2-function harness `Program`. -/
def harnessStartName : FnName := FnName.mk (Name.mk 0)

/-- Target `FnName` (`1`) of the canonical 2-function harness `Program`. -/
def harnessTargetName : FnName := FnName.mk (Name.mk 1)

/-- Return `LocalName` (`0 : unitTy`) of `harnessStartFn`. -/
def harnessRetLocal : LocalName := LocalName.mk (Name.mk 0)

/-- Call-destination `LocalName` (`1 : u64`) of `harnessStartFn`. -/
def harnessResLocal : LocalName := LocalName.mk (Name.mk 1)

/-- Entry `BbName` (`0`) of `harnessStartFn`: allocates `local 1` and calls `harnessTargetName`. -/
def harnessBb0 : BbName := BbName.mk (Name.mk 0)

/-- Print `BbName` (`1`) of `harnessStartFn`: invokes `PrintStdout` on `local 1`. -/
def harnessBb1 : BbName := BbName.mk (Name.mk 1)

/-- Exit `BbName` (`2`) of `harnessStartFn`: deallocates `local 1` and invokes `Exit`. -/
def harnessBb2 : BbName := BbName.mk (Name.mk 2)

/-- Block `bb0` of `harnessStartFn`: `StorageLive(_1); _1 = call fn1(a, b) -> bb1`. -/
def harnessStartBb0 (a b : Nat) : BasicBlock := {
  statements := [.StorageLive harnessResLocal]
  terminator := .Call
    (.Constant (.FnPointer harnessTargetName) (.Ptr .FnPtr))
    .Rust
    [.ByValue (.Constant (.Int (Int.ofNat a)) (.Int u64IntTy)),
     .ByValue (.Constant (.Int (Int.ofNat b)) (.Int u64IntTy))]
    (.Local harnessResLocal)
    (some harnessBb1)
    none
  kind := .Regular
}

/-- Block `bb1` of `harnessStartFn`: `PrintStdout(_1) -> bb2`. -/
def harnessStartBb1 : BasicBlock := {
  statements := []
  terminator := .Intrinsic .PrintStdout
    [.Load (.Local harnessResLocal)]
    (.Local harnessRetLocal)
    (some harnessBb2)
  kind := .Regular
}

/-- Block `bb2` of `harnessStartFn`: `StorageDead(_1); Exit()`. -/
def harnessStartBb2 : BasicBlock := {
  statements := [.StorageDead harnessResLocal]
  terminator := .Intrinsic .Exit [] (.Local harnessRetLocal) none
  kind := .Regular
}

/-- Canonical `C`-ABI `start` function calling `harnessTargetName(a, b : u64) -> u64`,
printing the `u64` result line to `.Stdout`, and exiting cleanly. -/
def harnessStartFn (a b : Nat) : Function := {
  locals := ⟨[(harnessRetLocal, MiniRust.unitTy), (harnessResLocal, .Int u64IntTy)]⟩
  args := []
  ret := harnessRetLocal
  calling_convention := .C
  blocks := ⟨[
    (harnessBb0, harnessStartBb0 a b),
    (harnessBb1, harnessStartBb1),
    (harnessBb2, harnessStartBb2)
  ]⟩
  start := harnessBb0
  implicit_writes := false
}

/-- Canonical 2-function whole-program AeneasBelt harness wrapping any `(u64, u64) -> u64`
`MiniRust.Function` `targetFn` with concrete inputs `(a, b)`. -/
def mkU64BinHarnessProg (targetFn : Function) (a b : Nat) : Program := {
  functions := ⟨[(harnessStartName, harnessStartFn a b), (harnessTargetName, targetFn)]⟩
  start := harnessStartName
  globals := SpecMap.empty
  traits := SpecMap.empty
  vtables := SpecMap.empty
}

end

/-! ## 2. `AeneasMachineReach` → `SafeStepsIO` & `FinSafeStepsIO` Combinators -/

public section

theorem FinSafeStepsIO.mono {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {TermOk₁ TermOk₂ : ERes → String → String → Prop}
    (hImp : ∀ e out err, TermOk₁ e out err → TermOk₂ e out err)
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    (h : FinSafeStepsIO step TermOk₁ out err t) :
    FinSafeStepsIO step TermOk₂ out err t := by
  induction h with
  | term e out err hok => exact .term e out err (hImp e out err hok)
  | next s' out err _ ih => exact .next s' out err ih
  | write st text out err k _ ih => exact .write st text out err k ih
  | pick dom distr pred out err k hne _ ih => exact .pick dom distr pred out err k hne ih

theorem FinSafeStepsIO.toSafeStepsIO {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {TermOk : ERes → String → String → Prop}
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    (h : FinSafeStepsIO step TermOk out err t) :
    SafeStepsIO step TermOk out err t := by
  induction h with
  | term e out err hok => exact SafeStepsIO.term step TermOk e out err hok
  | next s' out err _ ih => exact SafeStepsIO.next step TermOk s' out err ih
  | write st text out err k _ ih => exact SafeStepsIO.write step TermOk st text out err k ih
  | pick dom distr pred out err k _ _ ih =>
      exact SafeStepsIO.pick step TermOk dom distr pred out err k ih

theorem FinSafeStepsIO.toSafeSteps {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {TermOk : ERes → Prop}
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    (h : FinSafeStepsIO step (fun e _ _ => TermOk e) out err t) :
    SafeSteps step TermOk t :=
  SafeStepsIO.toSafeSteps h.toSafeStepsIO

/-- Universal trace intersection between finite `FinSafeStepsIO` and coinductive `SafeStepsIO`:
because `FinSafeStepsIO` terminates on every branch without `.predict` and witnesses a valid
choice at every demonic `.pick`, both predicates must jointly witness at least one common
terminating `(e, out', err')` triple. -/
theorem finSafeStepsIO_intersect_safeStepsIO {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {TermOk₁ TermOk₂ : ERes → String → String → Prop}
    {out err : String} {t : SpecTree Prov (Except ERes S)}
    (hFin : FinSafeStepsIO step TermOk₁ out err t)
    (hCo : SafeStepsIO step TermOk₂ out err t) :
    ∃ e out' err', TermOk₁ e out' err' ∧ TermOk₂ e out' err' := by
  induction hFin with
  | term e out err h1 =>
      cases hCo with
      | term _ _ _ h2 => exact ⟨e, out, err, h1, h2⟩
  | next s' out err _ ih =>
      cases hCo with
      | next _ _ _ hs2 => exact ih hs2
  | write st text out err k _ ih =>
      cases hCo with
      | write _ _ _ _ _ hw2 => exact ih hw2
  | pick dom distr pred out err k hne _ ih =>
      rcases hne with ⟨x0⟩
      cases hCo with
      | pick _ _ _ _ _ _ hk2 => exact ih x0 (hk2 x0)

private theorem specTreeWp_to_safeStepsIO {Prov S ERes : Type}
    {step : S → SpecTree Prov (Except ERes S)}
    {TermOk : ERes → String → String → Prop}
    {Next : S → Prop}
    (hNext : ∀ s' out' err', Next s' → SafeStepsIO step TermOk out' err' (step s'))
    {t : SpecTree Prov (Except ERes S)}
    (hWp : SpecTreeWp (fun | .ok s' => Next s' | .error _ => False) t) :
    ∀ out err, SafeStepsIO step TermOk out err t := by
  induction t with
  | ret r =>
      intro out err
      cases r with
      | ok s' => exact SafeStepsIO.next step TermOk s' out err (hNext s' out err hWp)
      | error _ => exact False.elim hWp
  | vis q k ih =>
      intro out err
      cases q with
      | panic _ => exact False.elim hWp
      | write _ _ => exact False.elim hWp
      | pick dom distr pred =>
          exact SafeStepsIO.pick step TermOk dom distr pred out err k
            (fun x => ih x (hWp x) out err)
      | predict dom pred =>
          rcases hWp with ⟨x, hx⟩
          exact SafeStepsIO.predict step TermOk dom pred out err k ⟨x, ih x hx out err⟩

/-- Lift inductive `AeneasMachineReach` directly into I/O-tracking coinductive `Specr.SafeStepsIO`
with zero syntactic restrictions on intermediate `.write` events. -/
theorem aeneasReach_to_safeStepsIO
    {Stop : Machine (BasicMem X86_64) → Prop}
    {TermOk : TerminationInfo → String → String → Prop}
    {m0 : Machine (BasicMem X86_64)} {out err : String}
    (hReach : AeneasMachineReach Stop (fun _ => False) m0)
    (hCont : ∀ mStop out' err', Stop mStop →
      SafeStepsIO (fun s => (Machine.step s).run) TermOk out' err' (Machine.step mStop).run) :
    SafeStepsIO (fun s => (Machine.step s).run) TermOk out err (Machine.step m0).run := by
  have hAll : ∀ out' err',
      SafeStepsIO (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m0).run := by
    refine hReach
      (fun m => ∀ out' err',
        SafeStepsIO (fun s => (Machine.step s).run) TermOk out' err' (Machine.step m).run)
      (fun m hs out' err' => hCont m out' err' hs) ?_
    intro m hStepWp out' err'
    refine specTreeWp_to_safeStepsIO (Next := fun m' => ∀ o e,
        SafeStepsIO (fun s => (Machine.step s).run) TermOk o e (Machine.step m').run)
      (fun _ o e hm' => hm' o e)
      (SpecTreeWp.mono ?_ hStepWp) out' err'
    intro r hr
    cases r with
    | ok _ => exact hr
    | error e => cases e <;> exact hr
  exact hAll out err

/-! ## 3. `mkU64BinHarnessProg` Static Well-Formedness & Output Line Injectivity -/

private theorem checkWf_harnessStartFn {targetFn : Function} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (harnessStartFn a b).checkWf X86_64 (mkU64BinHarnessProg targetFn a b) = .ok () := by
  have hrepA : u64IntTy.canRepresent (Int.ofNat a) = true :=
    canRepresent_ofNat_unsigned u64IntTy rfl validSize8 ha
  have hrepB : u64IntTy.canRepresent (Int.ofNat b) = true :=
    canRepresent_ofNat_unsigned u64IntTy rfl validSize8 hb
  unfold Function.checkWf
  have hvals : (harnessStartFn a b).locals.values = [MiniRust.unitTy, .Int u64IntTy] := rfl
  have hargs : (harnessStartFn a b).args = [] := rfl
  have hret : (harnessStartFn a b).ret = harnessRetLocal := rfl
  have hbvals : (harnessStartFn a b).blocks.values =
      [harnessStartBb0 a b, harnessStartBb1, harnessStartBb2] := rfl
  rw [hvals, hargs, hret, hbvals]
  simp only [ForIn.forIn, List.forIn'_cons, List.forIn'_nil,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hveFn : ValueExpr.checkWf X86_64 (harnessStartFn a b).locals
      (mkU64BinHarnessProg targetFn a b)
      (.Constant (.FnPointer harnessTargetName) (.Ptr .FnPtr)) = .ok (.Ptr .FnPtr) := rfl
  have hveA : ValueExpr.checkWf X86_64 (harnessStartFn a b).locals
      (mkU64BinHarnessProg targetFn a b)
      (.Constant (.Int (Int.ofNat a)) (.Int u64IntTy)) = .ok (.Int u64IntTy) := by
    change (do
      (Constant.Int (Int.ofNat a)).checkWf X86_64 (Ty.Int u64IntTy)
        (mkU64BinHarnessProg targetFn a b)
      return (Ty.Int u64IntTy)) = _
    unfold Constant.checkWf
    simp only [Bind.bind, Except.bind, hrepA]; rfl
  have hveB : ValueExpr.checkWf X86_64 (harnessStartFn a b).locals
      (mkU64BinHarnessProg targetFn a b)
      (.Constant (.Int (Int.ofNat b)) (.Int u64IntTy)) = .ok (.Int u64IntTy) := by
    change (do
      (Constant.Int (Int.ofNat b)).checkWf X86_64 (Ty.Int u64IntTy)
        (mkU64BinHarnessProg targetFn a b)
      return (Ty.Int u64IntTy)) = _
    unfold Constant.checkWf
    simp only [Bind.bind, Except.bind, hrepB]; rfl
  have hveLoad : ValueExpr.checkWf X86_64 (harnessStartFn a b).locals
      (mkU64BinHarnessProg targetFn a b)
      (.Load (.Local harnessResLocal)) = .ok (.Int u64IntTy) := rfl
  unfold harnessStartBb0 harnessStartBb1 harnessStartBb2 Statement.checkWf Terminator.checkWf
    ArgumentExpr.checkWf
  simp only [ForIn.forIn, List.forIn'_cons, List.forIn'_nil,
    Bind.bind, Except.bind, Pure.pure, Except.pure, hveFn, hveA, hveB, hveLoad]
  rfl

/-- `(mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok ()` reduces directly to
`targetFn.checkWf X86_64 (mkU64BinHarnessProg targetFn a b) = .ok ()` whenever `a, b < 2^64`. -/
theorem checkWf_mkU64BinHarnessProg {targetFn : Function} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (mkU64BinHarnessProg targetFn a b).checkWf X86_64 = .ok () ↔
      targetFn.checkWf X86_64 (mkU64BinHarnessProg targetFn a b) = .ok () := by
  have hstart : (harnessStartFn a b).checkWf X86_64 (mkU64BinHarnessProg targetFn a b) = .ok () :=
    checkWf_harnessStartFn ha hb
  unfold Program.checkWf
  have hv : (mkU64BinHarnessProg targetFn a b).vtables.entries = [] := rfl
  have hf : (mkU64BinHarnessProg targetFn a b).functions.values =
      [harnessStartFn a b, targetFn] := rfl
  have hg : (mkU64BinHarnessProg targetFn a b).globals.entries = [] := rfl
  have hget : (mkU64BinHarnessProg targetFn a b).functions.get
      (mkU64BinHarnessProg targetFn a b).start = some (harnessStartFn a b) := rfl
  rw [hv, hf, hg, hget]
  simp only [ForIn.forIn, List.forIn'_cons, List.forIn'_nil,
    Bind.bind, Except.bind, Pure.pure, Except.pure, hstart]
  cases targetFn.checkWf X86_64 (mkU64BinHarnessProg targetFn a b) with
  | error msg =>
      constructor <;> intro h <;> cases h
  | ok u =>
      cases u
      exact ⟨fun _ => rfl, fun _ => rfl⟩

private def charDigitVal? (c : Char) : Option Nat :=
  if c == '0' then some 0
  else if c == '1' then some 1
  else if c == '2' then some 2
  else if c == '3' then some 3
  else if c == '4' then some 4
  else if c == '5' then some 5
  else if c == '6' then some 6
  else if c == '7' then some 7
  else if c == '8' then some 8
  else if c == '9' then some 9
  else none

private def parseNatDigits (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs =>
      match charDigitVal? c with
      | some d => parseNatDigits (acc * 10 + d) cs
      | none => acc

private theorem charDigitVal_digitChar {d : Nat} (hd : d < 10) :
    charDigitVal? (Nat.digitChar d) = some d := by
  have h10 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases h10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.digitChar_eq_zero.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_one.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_two.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_three.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_four.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_five.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_six.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_seven.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_eight.mpr rfl]; rfl
  · rw [Nat.digitChar_eq_nine.mpr rfl]; rfl

private theorem allDigits_toDigits (n : Nat) :
    ∀ c ∈ Nat.toDigits 10 n, ∃ d < 10, c = Nat.digitChar d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro c hc
      rw [Nat.toDigits_eq_ite (by decide)] at hc
      by_cases hlt : n < 10
      · simp only [hlt, ↓reduceIte, List.mem_singleton] at hc
        exact ⟨n, hlt, hc⟩
      · simp only [hlt, ↓reduceIte, List.mem_append, List.mem_singleton] at hc
        rcases hc with h1 | rfl
        · exact ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) c h1
        · exact ⟨n % 10, Nat.mod_lt n (by decide), rfl⟩

private theorem parseNatDigits_append_digit :
    ∀ (xs : List Char) (acc d : Nat),
      (∀ c ∈ xs, ∃ d' < 10, c = Nat.digitChar d') →
      d < 10 →
      parseNatDigits acc (xs ++ [Nat.digitChar d]) = parseNatDigits acc xs * 10 + d := by
  intro xs
  induction xs with
  | nil =>
      intro acc d _ hd
      dsimp only [List.nil_append, parseNatDigits]
      rw [charDigitVal_digitChar hd]
  | cons x xs ih =>
      intro acc d hxs hd
      obtain ⟨dx, hdx, rfl⟩ := hxs x (List.mem_cons_self ..)
      dsimp only [List.cons_append, parseNatDigits]
      rw [charDigitVal_digitChar hdx]
      exact ih (acc * 10 + dx) d (fun c hc => hxs c (List.mem_cons_of_mem _ hc)) hd

private theorem parseNatDigits_toDigits (n : Nat) :
    parseNatDigits 0 (Nat.toDigits 10 n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [Nat.toDigits_eq_ite (by decide)]
      by_cases hlt : n < 10
      · simp only [hlt, ↓reduceIte]
        dsimp only [parseNatDigits]
        rw [charDigitVal_digitChar hlt]
        dsimp only [parseNatDigits]
        omega
      · simp only [hlt, ↓reduceIte]
        have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
        rw [parseNatDigits_append_digit _ 0 (n % 10) (allDigits_toDigits (n / 10)) hmod,
            ih (n / 10) (Nat.div_lt_self (by omega) (by decide))]
        omega

private theorem nat_repr_toList (n : Nat) :
    (Nat.repr n).toList = Nat.toDigits 10 n := by
  rw [Nat.repr_eq_ofList_toDigits, String.toList_ofList]

private theorem nat_repr_inj {a b : Nat} (h : Nat.repr a = Nat.repr b) : a = b := by
  have h1 := congrArg (fun s => parseNatDigits 0 s.toList) h
  simp only [nat_repr_toList, parseNatDigits_toDigits] at h1
  exact h1

private theorem int_print_line_inj {x y : Int} (h : s!"{x}\n" = s!"{y}\n") : x = y := by
  have hlist : (toString x).toList ++ (toString "\n").toList =
      (toString y).toList ++ (toString "\n").toList := by
    have htl := congrArg String.toList h
    simp only [String.toList_append] at htl
    exact htl
  have hstr : toString x = toString y :=
    String.ext_iff.mpr (List.append_cancel_right hlist)
  rw [Int.toString_eq_repr, Int.toString_eq_repr, Int.repr_eq_ite, Int.repr_eq_ite] at hstr
  have hnoMinus : ∀ n : Nat, ¬ ((Nat.repr n).toList.head? = some '-') := by
    intro n hh
    cases htd : Nat.toDigits 10 n with
    | nil => exact Nat.toDigits_ne_nil htd
    | cons c cs =>
        rw [nat_repr_toList, htd] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        obtain ⟨d, hd, hcd⟩ := allDigits_toDigits n c (htd ▸ List.mem_cons_self ..)
        have hval := charDigitVal_digitChar hd
        rw [← hcd, hh] at hval
        cases hval
  split at hstr <;> split at hstr
  · have hnat := nat_repr_inj hstr
    omega
  · have hh : (Nat.repr x.toNat).toList.head? =
        ("-" ++ Nat.repr (-y).toNat).toList.head? :=
      congrArg List.head? (congrArg String.toList hstr)
    have h1 : ("-" ++ Nat.repr (-y).toNat).toList.head? = some '-' := by
      rw [String.toList_append]; rfl
    rw [h1] at hh
    exact False.elim (hnoMinus x.toNat hh)
  · have hh : ("-" ++ Nat.repr (-x).toNat).toList.head? =
        (Nat.repr y.toNat).toList.head? :=
      congrArg List.head? (congrArg String.toList hstr)
    have h1 : ("-" ++ Nat.repr (-x).toNat).toList.head? = some '-' := by
      rw [String.toList_append]; rfl
    rw [h1] at hh
    exact False.elim (hnoMinus y.toNat hh.symm)
  · have htl : ("-" ++ Nat.repr (-x).toNat).toList.tail =
        ("-" ++ Nat.repr (-y).toNat).toList.tail :=
      congrArg List.tail (congrArg String.toList hstr)
    simp only [String.toList_append] at htl
    have h1 : ("-").toList = ['-'] := rfl
    rw [h1] at htl
    dsimp only [List.cons_append, List.tail_cons] at htl
    have hnat := nat_repr_inj (String.ext_iff.mpr htl)
    omega

/-- Exact injectivity of MiniRust `evalPrint` natural-number stdout lines. -/
theorem nat_print_line_inj {a b : Nat} (h : s!"{Int.ofNat a}\n" = s!"{Int.ofNat b}\n") :
    a = b :=
  Int.ofNat.inj (int_print_line_inj h)

/-! ## 4. Non-Empty `BasicMemory.allocate` Pigeonhole Witness & `ScalarRoundTrip` Helpers -/

private theorem overlaps_slotAddr0_imp_div {a : Allocation Unit Unit} {idx : Nat} {sz : Size}
    (haLen : a.data.length ≤ 8) (hsz : sz.raw ≤ 8)
    (hov : a.overlaps (slotAddr 0 idx) sz = true) :
    (a.addr.toNat - 1) / 16 = idx := by
  unfold Allocation.overlaps at hov
  dsimp only at hov
  let x : Int := a.addr
  split at hov
  · have heq : x = 8 + 16 * (idx : Int) := by
      have h0 : a.addr = slotAddr 0 idx := beq_iff_eq.mp hov
      unfold slotAddr at h0
      change x = ((0 + 8) / 8) * 8 + Int.ofNat (16 * idx) at h0
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at h0
      omega
    have hpos : 0 ≤ x := by omega
    have hto : (x.toNat : Int) = x := Int.toNat_of_nonneg hpos
    change (x.toNat - 1) / 16 = idx
    omega
  · rename_i hcond
    rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hcond
    have hc1 := of_decide_eq_false hcond.1
    have hc2 := of_decide_eq_false hcond.2
    unfold Allocation.size Size.bytes slotAddr at hc1 hc2
    have hc1' : ¬ (x + (a.data.length : Int) ≤ (0 + 8) / 8 * 8 + 16 * (idx : Int)) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at hc1
      exact hc1
    have hc2' : ¬ ((0 + 8) / 8 * 8 + 16 * (idx : Int) + (sz.raw : Int) ≤ x) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at hc2
      exact hc2
    have hpos : 0 ≤ x := by omega
    have hto : (x.toNat : Int) = x := Int.toNat_of_nonneg hpos
    change (x.toNat - 1) / 16 = idx
    omega

/-- Any `BasicMem X86_64` with at most `1028` live allocations, all of byte length `≤ 8`,
admits a valid concrete `pickInt` witness in `BasicMemory.allocate` for any `sz.raw ≤ 8`
and `al.log2 ≤ 3` (regardless of how high previous demonic choices were placed in `(0, 2^64)`). -/
theorem basicMem_allocate_nonempty_le8 {mm : BasicMem X86_64} {sz : Size} {al : Align}
    (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3)
    (hlenAll : ∀ a ∈ mm.allocations, a.live = true → a.data.length ≤ 8)
    (hcnt : (mm.allocations.filter (·.live)).length ≤ 1028) :
    Nonempty { addr : Int //
      (if addr ≤ 0 then false
       else if !(al.isAligned addr) then false
       else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
       else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
       else true) = true } := by
  let badIdxs := (mm.allocations.filter (·.live)).map (fun a => (a.addr.toNat - 1) / 16)
  have hbadLt : badIdxs.length < (List.range 1029).length := by
    simp only [badIdxs, List.length_map, List.length_range]
    omega
  have hex : ∃ idx ∈ List.range 1029, idx ∉ badIdxs :=
    Classical.byContradiction fun h => by
      have hsub : List.range 1029 ⊆ badIdxs := fun x hx =>
        Classical.byContradiction fun hnot => h ⟨x, hx, hnot⟩
      have hle := List.nodup_range.length_le_of_subset hsub
      omega
  obtain ⟨idx, hidxMem, hidxNot⟩ := hex
  have hidxLt : idx < 1029 := List.mem_range.mp hidxMem
  let addr := slotAddr 0 idx
  have hgt : 0 < addr := slotAddr_gt 0 idx
  have hnotLe : ¬ (addr ≤ 0) := by omega
  have halOk : al.isAligned addr = true := slotAddr_aligned 0 idx al hal
  have hinb : SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    have hps : Target.ptrSize X86_64 = Size.fromBytesConst 8 := rfl
    rw [hps]
    unfold SpecInt.inBounds SpecInt.bringInBounds Size.fromBytesConst Size.isZero Size.bytes
    have hupper : addr + Int.ofNat sz.raw < Int.ofNat (2 ^ (8 * 8)) := by
      unfold addr slotAddr; simp only [Int.ofNat_eq_natCast]; omega
    have hlower : 0 ≤ addr + Int.ofNat sz.raw := by
      simp only [Int.ofNat_eq_natCast]; omega
    have heq : (addr + Int.ofNat sz.raw).emod (Int.ofNat (2 ^ (8 * 8))) =
        addr + Int.ofNat sz.raw := by
      change (addr + Int.ofNat sz.raw) % Int.ofNat (2 ^ (8 * 8)) = _
      exact Int.emod_eq_of_lt hlower hupper
    have hz : ((8 : Nat) == 0) = false := rfl
    simp only [hz, Bool.not_false, Bool.true_and, beq_iff_eq]
    exact heq.symm
  have hnoov : mm.allocations.any (fun a => a.live && a.overlaps addr sz) = false := by
    rw [List.any_eq_false]
    intro a ha
    simp only [Bool.and_eq_true, not_and]
    intro hlive hov
    have hdiv := overlaps_slotAddr0_imp_div (hlenAll a ha hlive) hsz hov
    have hmemFilter : a ∈ mm.allocations.filter (·.live) := List.mem_filter.mpr ⟨ha, hlive⟩
    have hmemBad : idx ∈ badIdxs := by
      rw [← hdiv]
      exact List.mem_map.mpr ⟨a, hmemFilter, rfl⟩
    exact hidxNot hmemBad
  refine ⟨⟨addr, ?_⟩⟩
  simp only [hnotLe, ↓reduceIte, halOk, Bool.not_true, Bool.false_eq_true, hinb, hnoov]

/-- When a `BasicMem X86_64` contains no live `.Heap` allocation, `leakCheck` succeeds
deterministically without error or panic. -/
theorem basicMemory_leakCheck_noHeap {mm : BasicMem X86_64}
    (hnoHeap : ∀ a ∈ mm.allocations, a.live = true → a.kind ≠ .Heap) :
    (mm.leakCheck).run = .ret (.ok ()) := by
  unfold BasicMemory.leakCheck
  have go : ∀ (xs : List (Allocation Unit Unit)),
      (∀ a ∈ xs, a.live = true → a.kind ≠ .Heap) →
      (forIn' xs () fun allocation _ _ => do
        if allocation.live then
          match allocation.kind with
          | .Heap => throwMemoryLeak
          | .Global | .Function | .Stack | .VTable => pure ()
        pure (ForInStep.yield ()) : ResultPanicM Unit).run = .ret (.ok ()) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro h
        have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        simp only [List.forIn'_cons]
        cases hlive : a.live
        · exact htl
        · have hne : a.kind ≠ .Heap := h a (List.mem_cons_self ..) hlive
          cases hk : a.kind <;> first | exact htl | exact False.elim (hne hk)
  exact exceptT_bind_ok (fun _ => pure ()) (go mm.allocations hnoHeap)

end

/-! ## 5. Address-Relocation Memory & Frame Invariant (`AllocShapeEq`, `MemFrameInv`) -/

@[expose] public section

inductive RelList {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : RelList R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} :
      R x y → RelList R xs ys → RelList R (x :: xs) (y :: ys)


def AllocShapeEq (a1 a2 : Allocation Unit Unit) : Prop :=
  a1.data = a2.data ∧
  a1.align = a2.align ∧
  a1.kind = a2.kind ∧
  a1.live = a2.live ∧
  a1.align.isAligned a1.addr = true ∧
  a2.align.isAligned a2.addr = true


end

public section

private theorem relList_length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, RelList R xs ys → xs.length = ys.length := by
  intro xs ys h
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem forall2_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, RelList R xs ys →
      ∀ (k : Nat) (hk1 : k < xs.length) (hk2 : k < ys.length), R (xs[k]'hk1) (ys[k]'hk2) := by
  intro xs ys h
  induction h with
  | nil => intro _ hk1 _; exact nomatch hk1
  | cons hr _ ih =>
      intro k hk1 hk2
      cases k with
      | zero => exact hr
      | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem forall2_set {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, RelList R xs ys →
      ∀ (k : Nat) {v1 : α} {v2 : β}, R v1 v2 →
        RelList R (xs.set k v1) (ys.set k v2) := by
  intro xs ys h
  induction h with
  | nil => intro _ _ _ _; exact .nil
  | cons hxy htl ih =>
      intro k v1 v2 hv
      cases k with
      | zero => exact .cons hv htl
      | succ k => exact .cons hxy (ih k hv)

private theorem forall2_append_singleton {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, RelList R xs ys →
      ∀ {v1 : α} {v2 : β}, R v1 v2 → RelList R (xs ++ [v1]) (ys ++ [v2]) := by
  intro xs ys h
  induction h with
  | nil => intro _ _ hv; exact .cons hv .nil
  | cons hxy _ ih => intro _ _ hv; exact .cons hxy (ih hv)

private theorem forall2_allocShapeEq_filter_live_len :
    ∀ {xs ys : List (Allocation Unit Unit)}, RelList AllocShapeEq xs ys →
      (xs.filter (·.live)).length = (ys.filter (·.live)).length := by
  intro xs ys h
  induction h with
  | nil => rfl
  | @cons x y _ _ hxy _ ih =>
      simp only [List.filter, hxy.2.2.2.1]
      cases y.live
      · exact ih
      · simp only [List.length_cons, ih]

private theorem forall2_allocShapeEq_live_data_le8 :
    ∀ {xs ys : List (Allocation Unit Unit)}, RelList AllocShapeEq xs ys →
      (∀ a ∈ ys, a.live = true → a.data.length ≤ 8) →
      (∀ a ∈ xs, a.live = true → a.data.length ≤ 8) := by
  intro xs ys h
  induction h with
  | nil => intro _ _ ha _; exact nomatch ha
  | @cons x y _ _ hxy _ ih =>
      intro hy a ha hlive
      rcases List.mem_cons.mp ha with rfl | hatl
      · rw [hxy.1]
        exact hy y (List.mem_cons_self ..) (hxy.2.2.2.1 ▸ hlive)
      · exact ih (fun b hb => hy b (List.mem_cons_of_mem _ hb)) a hatl hlive

theorem forall2_allocShapeEq_noHeap :
    ∀ {xs ys : List (Allocation Unit Unit)}, RelList AllocShapeEq xs ys →
      (∀ a ∈ ys, a.live = true → a.kind ≠ .Heap) →
      (∀ a ∈ xs, a.live = true → a.kind ≠ .Heap) := by
  intro xs ys h
  induction h with
  | nil => intro _ _ ha _; exact nomatch ha
  | @cons x y _ _ hxy _ ih =>
      intro hy a ha hlive
      rcases List.mem_cons.mp ha with rfl | hatl
      · rw [hxy.2.2.1]
        exact hy y (List.mem_cons_self ..) (hxy.2.2.2.1 ▸ hlive)
      · exact ih (fun b hb => hy b (List.mem_cons_of_mem _ hb)) a hatl hlive


end

@[expose] public section

structure MemFrameInv (pf : ParsedFn) (mm1 mm2 : BasicMem X86_64)
    (locs1 locs2 : SpecMap LocalName (ThinPointer BasicProv)) : Prop where
  shape : RelList AllocShapeEq mm1.allocations mm2.allocations
  len4 : 4 ≤ mm2.allocations.length
  noHeap2 : ∀ a ∈ mm2.allocations, a.live = true → a.kind ≠ .Heap
  resSlot :
    (mm2.allocations[3]'(Nat.lt_of_lt_of_le (by decide) len4)).live = true ∧
    (mm2.allocations[3]'(Nat.lt_of_lt_of_le (by decide) len4)).kind = .Stack ∧
    (mm2.allocations[3]'(Nat.lt_of_lt_of_le (by decide) len4)).align = Align.mk 3 ∧
    (mm2.allocations[3]'(Nat.lt_of_lt_of_le (by decide) len4)).data.length = 8
  init4 : ∀ k (hk : k < 4),
    let a := mm2.allocations[k]'(Nat.lt_of_lt_of_le hk len4)
    a.addr + Int.ofNat a.data.length ≤ 64 ∧ a.data.length ≤ 8
  sorted1 : LocalKeysSorted locs1
  sorted2 : LocalKeysSorted locs2
  keysEq : locs1.keys = locs2.keys
  locsRel : ∀ nm,
    match locs1.get nm, locs2.get nm with
    | some p1, some p2 =>
        ∃ (ty : Ty) (sz : Size) (al : Align) (idx : Nat) (s : STy)
          (k : Nat) (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length),
          4 ≤ k ∧
          pf.fn.locals.get nm = some ty ∧
          ty.layout? X86_64 = some (.Sized sz al) ∧
          findLocalIdx pf.localEntries nm = some (idx, s) ∧
          p1 = ⟨(mm1.allocations[k]'hk1).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
          p2 = ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩ ∧
          (mm2.allocations[k]'hk2).addr = slotAddr 64 idx ∧
          (mm2.allocations[k]'hk2).live = true ∧
          (mm2.allocations[k]'hk2).kind = .Stack ∧
          (mm2.allocations[k]'hk2).align = al ∧
          (mm2.allocations[k]'hk2).data.length = sz.raw
    | none, none => True
    | _, _ => False
  liveAbove4 : ∀ k (hk2 : k < mm2.allocations.length),
    4 ≤ k → (mm2.allocations[k]'hk2).live = true →
      ∃ nm, locs2.get nm = some ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩
  disjLive2 : ∀ i j (hi : i < mm2.allocations.length) (hj : j < mm2.allocations.length),
    i ≠ j → (mm2.allocations[i]'hi).live = true → (mm2.allocations[j]'hj).live = true →
      (mm2.allocations[i]'hi).addr ≠ (mm2.allocations[j]'hj).addr


end

public section

private theorem filter_live_eq_map_filter_range (xs : List (Allocation Unit Unit)) :
    (xs.filter (·.live)).length =
      ((List.range xs.length).filter
        (fun i => if h : i < xs.length then (xs[i]'h).live else false)).length := by
  have go : ∀ (k : Nat) (ys : List (Allocation Unit Unit)) (hsum : k + ys.length = xs.length),
      (∀ j (hj : j < ys.length), ys[j]'hj = xs[k + j]'(by omega)) →
      (ys.filter (·.live)).length =
        ((List.range' k ys.length).filter
          (fun i => if h : i < xs.length then (xs[i]'h).live else false)).length := by
    intro k ys
    induction ys generalizing k with
    | nil => intros; rfl
    | cons y tl ih =>
        intro hsum hget
        have hsum' : k + (tl.length + 1) = xs.length := by
          rw [List.length_cons] at hsum; exact hsum
        have hy0 : y = xs[k]'(by omega) := by
          have h0 := hget 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero, Nat.add_zero] at h0
          exact h0
        have hkLt : k < xs.length := by omega
        have htl := ih (k + 1) (by omega) (fun j hj => by
          have hj1 := hget (j + 1) (Nat.succ_lt_succ hj)
          have hkadd : k + (j + 1) = k + 1 + j := by omega
          simp only [List.getElem_cons_succ, hkadd] at hj1
          exact hj1)
        dsimp only [List.length_cons, List.range', List.filter]
        simp only [hkLt, ↓reduceDIte, ← hy0]
        cases y.live
        · exact htl
        · simp only [List.length_cons, htl]
  rw [List.range_eq_range']
  exact go 0 xs (Nat.zero_add _) (fun j _ => by simp only [Nat.zero_add])

private theorem thinPtr_index_inj {a1 a2 : Address} {k1 k2 : Nat}
    (h : (⟨a1, some (⟨Int.ofNat k1⟩, ())⟩ : ThinPointer BasicProv) =
         ⟨a2, some (⟨Int.ofNat k2⟩, ())⟩) :
    k1 = k2 := by
  injection h with _ hp
  injection hp with hp'
  injection hp' with hid _
  injection hid with hi
  exact Int.ofNat.inj hi

theorem memFrameInv_live_bounds {pf : ParsedFn} {mm1 mm2 : BasicMem X86_64}
    {locs1 locs2 : SpecMap LocalName (ThinPointer BasicProv)}
    (hpure : PureLocalScalarFn pf) (hinv : MemFrameInv pf mm1 mm2 locs1 locs2) :
    (∀ a ∈ mm1.allocations, a.live = true → a.data.length ≤ 8) ∧
    (mm1.allocations.filter (·.live)).length ≤ 1028 := by
  have hlen2 : ∀ a ∈ mm2.allocations, a.live = true → a.data.length ≤ 8 := by
    intro a ha hlive
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    by_cases hk4 : k < 4
    · exact (hinv.init4 k hk4).2
    · obtain ⟨nm, hget2⟩ := hinv.liveAbove4 k hk (by omega) hlive
      have hrel := hinv.locsRel nm; rw [hget2] at hrel
      cases hg1 : locs1.get nm <;> rw [hg1] at hrel
      · exact False.elim hrel
      · obtain ⟨ty, sz, _, _, _, k', _, _, _, hty, hlay, _, _, hp2, _, _, _, _, hdl⟩ := hrel
        have hkk := thinPtr_index_inj hp2; subst hkk
        obtain ⟨_, sz', _, hlay', _, hsz8, _⟩ := hpure.2.2.2.2.2 nm ty hty
        rw [hlay] at hlay'
        injection hlay' with hls; injection hls with hszEq _; subst hszEq
        omega
  refine ⟨forall2_allocShapeEq_live_data_le8 hinv.shape hlen2, ?_⟩
  rw [forall2_allocShapeEq_filter_live_len hinv.shape, filter_live_eq_map_filter_range]
  let liveIdxs := (List.range mm2.allocations.length).filter
    (fun i => if h : i < mm2.allocations.length then (mm2.allocations[i]'h).live else false)
  let tag (i : Nat) : Nat :=
    if h : i < mm2.allocations.length then
      if i < 4 then i
      else 4 + (((mm2.allocations[i]'h).addr - 72) / 16).toNat
    else 0
  have hslotDecode : ∀ idx : Nat, (((slotAddr 64 idx - 72) / 16).toNat) = idx := by
    intro idx; unfold slotAddr
    have : (((64 + 8) / 8) * 8 + Int.ofNat (16 * idx) - 72) / 16 = Int.ofNat idx := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [this]; rfl
  have htagLt : ∀ i ∈ liveIdxs, tag i < 1028 := by
    intro i hi
    obtain ⟨hiR, hiF⟩ := List.mem_filter.mp hi
    have hiLt : i < mm2.allocations.length := List.mem_range.mp hiR
    simp only [hiLt, ↓reduceDIte] at hiF
    dsimp only [tag]; simp only [hiLt, ↓reduceDIte]
    by_cases hi4 : i < 4
    · simp only [hi4, ↓reduceIte]; omega
    · simp only [hi4, ↓reduceIte]
      obtain ⟨nm, hget2⟩ := hinv.liveAbove4 i hiLt (by omega) hiF
      have hrel := hinv.locsRel nm; rw [hget2] at hrel
      cases hg1 : locs1.get nm <;> rw [hg1] at hrel
      · exact False.elim hrel
      · obtain ⟨_, _, _, idx, _, k', _, _, _, _, _, hfind, _, hp2, haddr, _⟩ := hrel
        have hkk := thinPtr_index_inj hp2; subst hkk
        rw [haddr, hslotDecode idx]
        have hidxLt := (findLocalIdx_getElem hfind).1
        have h1024 := hpure.2.2.1
        omega
  have hliveNd : liveIdxs.Nodup := List.Pairwise.filter _ List.nodup_range
  have hmapNd : (liveIdxs.map tag).Nodup := by
    refine List.pairwise_map.mpr (hliveNd.imp_of_mem ?_)
    intro i j hi hj hne hteq
    obtain ⟨hiR, hiF⟩ := List.mem_filter.mp hi
    obtain ⟨hjR, hjF⟩ := List.mem_filter.mp hj
    have hiLt : i < mm2.allocations.length := List.mem_range.mp hiR
    have hjLt : j < mm2.allocations.length := List.mem_range.mp hjR
    simp only [hiLt, ↓reduceDIte] at hiF; simp only [hjLt, ↓reduceDIte] at hjF
    dsimp only [tag] at hteq; simp only [hiLt, hjLt, ↓reduceDIte] at hteq
    by_cases hi4 : i < 4 <;> by_cases hj4 : j < 4 <;> simp only [hi4, hj4, ↓reduceIte] at hteq
    · exact hne hteq
    · omega
    · omega
    · obtain ⟨nmi, hgi⟩ := hinv.liveAbove4 i hiLt (by omega) hiF
      obtain ⟨nmj, hgj⟩ := hinv.liveAbove4 j hjLt (by omega) hjF
      have hri := hinv.locsRel nmi; rw [hgi] at hri
      have hrj := hinv.locsRel nmj; rw [hgj] at hrj
      cases h1i : locs1.get nmi <;> rw [h1i] at hri
      · exact hri
      · cases h1j : locs1.get nmj <;> rw [h1j] at hrj
        · exact hrj
        · obtain ⟨_, _, _, idxi, _, ki, _, _, _, _, _, _, _, hpi, haddri, _⟩ := hri
          obtain ⟨_, _, _, idxj, _, kj, _, _, _, _, _, _, _, hpj, haddrj, _⟩ := hrj
          have hki := thinPtr_index_inj hpi; have hkj := thinPtr_index_inj hpj
          subst hki hkj
          rw [haddri, haddrj, hslotDecode idxi, hslotDecode idxj] at hteq
          have hidEq : idxi = idxj := by omega
          subst hidEq
          exact hinv.disjLive2 i j hiLt hjLt hne hiF hjF (haddri.trans haddrj.symm)
  have hlenMap : (liveIdxs.map tag).length ≤ (List.range 1028).length :=
    hmapNd.length_le_of_subset fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (htagLt i hi)
  rw [List.length_map, List.length_range] at hlenMap
  exact hlenMap

/-- `Fin`-indexed / slot-index preservation of `MemFrameInv` across any in-place slot update at
`k` preserving `AllocShapeEq`, `addr`, `kind`, `align`, `data.length`, and monotonicity of `live`
(unifies `memFrameInv_store` and `memFrameInv_dealloc_remove`). -/
private theorem memFrameInv_set_at {pf : ParsedFn} {mm1 mm2 : BasicMem X86_64}
    {locs1 locs2 locs1' locs2' : SpecMap LocalName (ThinPointer BasicProv)}
    (hinv : MemFrameInv pf mm1 mm2 locs1 locs2)
    {k : Nat} (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
    (a1 a2 : Allocation Unit Unit)
    (hnewShape : AllocShapeEq a1 a2)
    (haddr1 : a1.addr = (mm1.allocations[k]'hk1).addr)
    (haddr2 : a2.addr = (mm2.allocations[k]'hk2).addr)
    (hkind2 : a2.kind = (mm2.allocations[k]'hk2).kind)
    (halign2 : a2.align = (mm2.allocations[k]'hk2).align)
    (hlen2 : a2.data.length = (mm2.allocations[k]'hk2).data.length)
    (hliveMono : a2.live = true → (mm2.allocations[k]'hk2).live = true)
    (hlive3 : k = 3 → a2.live = (mm2.allocations[k]'hk2).live)
    (hs1' : LocalKeysSorted locs1') (hs2' : LocalKeysSorted locs2')
    (hkeys' : locs1'.keys = locs2'.keys)
    (hlocsRel : ∀ nm,
      match locs1'.get nm, locs2'.get nm with
      | some p1, some p2 =>
          ∃ (ty : Ty) (sz : Size) (al : Align) (idx : Nat) (s : STy)
            (j : Nat) (hj1 : j < mm1.allocations.length) (hj2 : j < mm2.allocations.length),
            4 ≤ j ∧ pf.fn.locals.get nm = some ty ∧
            ty.layout? X86_64 = some (.Sized sz al) ∧
            findLocalIdx pf.localEntries nm = some (idx, s) ∧
            p1 = ⟨(mm1.allocations[j]'hj1).addr, some (⟨Int.ofNat j⟩, ())⟩ ∧
            p2 = ⟨(mm2.allocations[j]'hj2).addr, some (⟨Int.ofNat j⟩, ())⟩ ∧
            (mm2.allocations[j]'hj2).addr = slotAddr 64 idx ∧
            ((mm2.allocations.set k a2)[j]'(by rw [List.length_set]; exact hj2)).live = true ∧
            (mm2.allocations[j]'hj2).kind = .Stack ∧
            (mm2.allocations[j]'hj2).align = al ∧
            (mm2.allocations[j]'hj2).data.length = sz.raw
      | none, none => True
      | _, _ => False)
    (hliveAbove : ∀ (i : Fin mm2.allocations.length),
      4 ≤ i.1 → ((mm2.allocations.set k a2)[i.1]'(by rw [List.length_set]; exact i.2)).live = true →
        ∃ nm, locs2'.get nm = some ⟨(mm2.allocations[i.1]'i.2).addr, some (⟨Int.ofNat i.1⟩, ())⟩) :
    MemFrameInv pf ⟨mm1.allocations.set k a1⟩ ⟨mm2.allocations.set k a2⟩ locs1' locs2' := by
  have hmeta2 : ∀ (i : Fin mm2.allocations.length),
      let a' := (mm2.allocations.set k a2)[i.1]'(by rw [List.length_set]; exact i.2)
      let a0 := mm2.allocations[i.1]'i.2
      a'.addr = a0.addr ∧ a'.kind = a0.kind ∧ a'.align = a0.align ∧
      a'.data.length = a0.data.length ∧ (a'.live = true → a0.live = true) := by
    intro ⟨i, hi⟩
    by_cases hik : k = i
    · subst hik; simp only [List.getElem_set_self]
      exact ⟨haddr2, hkind2, halign2, hlen2, hliveMono⟩
    · rw [List.getElem_set_ne hik]; exact ⟨rfl, rfl, rfl, rfl, id⟩
  have haddr1_at : ∀ (i : Fin mm1.allocations.length),
      ((mm1.allocations.set k a1)[i.1]'(by rw [List.length_set]; exact i.2)).addr =
        (mm1.allocations[i.1]'i.2).addr := by
    intro ⟨i, hi⟩
    by_cases hik : k = i
    · subst hik; rw [List.getElem_set_self]; exact haddr1
    · rw [List.getElem_set_ne hik]
  refine {
    shape := forall2_set hinv.shape k hnewShape
    len4 := by rw [List.length_set]; exact hinv.len4
    noHeap2 := by
      intro a ha hlive
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi0 : i < mm2.allocations.length := by rwa [List.length_set] at hi
      have hm := hmeta2 ⟨i, hi0⟩
      rw [hm.2.1]; exact hinv.noHeap2 _ (List.getElem_mem _) (hm.2.2.2.2 hlive)
    resSlot := by
      have h30 : 3 < mm2.allocations.length := Nat.lt_of_lt_of_le (by decide) hinv.len4
      have hm := hmeta2 ⟨3, h30⟩
      have hl3 : ((mm2.allocations.set k a2)[3]'(by rw [List.length_set]; exact h30)).live =
          (mm2.allocations[3]'h30).live := by
        by_cases hk3 : k = 3
        · subst hk3; simp only [List.getElem_set_self]; exact hlive3 rfl
        · simp only [List.getElem_set_ne hk3]
      exact ⟨hl3.trans hinv.resSlot.1, hm.2.1.trans hinv.resSlot.2.1,
        hm.2.2.1.trans hinv.resSlot.2.2.1, hm.2.2.2.1.trans hinv.resSlot.2.2.2⟩
    init4 := fun i hi4 => by
      have hi0 : i < mm2.allocations.length := Nat.lt_of_lt_of_le hi4 hinv.len4
      have hm := hmeta2 ⟨i, hi0⟩
      have h0 := hinv.init4 i hi4; dsimp only at h0 ⊢
      rw [hm.1, hm.2.2.2.1]; exact h0
    sorted1 := hs1'
    sorted2 := hs2'
    keysEq := hkeys'
    locsRel := fun nm => by
      have hr := hlocsRel nm
      cases hg1 : locs1'.get nm <;> cases hg2 : locs2'.get nm <;> rw [hg1, hg2] at hr
      · trivial
      · exact hr
      · exact hr
      · obtain ⟨ty, sz, al, idx, s, j, hj1, hj2, hj4, hty, hlay, hf, hp1, hp2,
          haddr, hlive, hkind, hal, hdl⟩ := hr
        have hm := hmeta2 ⟨j, hj2⟩
        have ha1 := haddr1_at ⟨j, hj1⟩
        exact ⟨ty, sz, al, idx, s, j, by rw [List.length_set]; exact hj1,
          by rw [List.length_set]; exact hj2, hj4, hty, hlay, hf,
          by rw [ha1]; exact hp1, by rw [hm.1]; exact hp2, by rw [hm.1]; exact haddr,
          hlive, by rw [hm.2.1]; exact hkind, by rw [hm.2.2.1]; exact hal,
          by rw [hm.2.2.2.1]; exact hdl⟩
    liveAbove4 := fun i hi hi4 hlive => by
      have hi0 : i < mm2.allocations.length := by rwa [List.length_set] at hi
      rw [(hmeta2 ⟨i, hi0⟩).1]
      exact hliveAbove ⟨i, hi0⟩ hi4 hlive
    disjLive2 := fun i j hi hj hne hli hlj => by
      have hi0 : i < mm2.allocations.length := by rwa [List.length_set] at hi
      have hj0 : j < mm2.allocations.length := by rwa [List.length_set] at hj
      have hmi := hmeta2 ⟨i, hi0⟩; have hmj := hmeta2 ⟨j, hj0⟩
      rw [hmi.1, hmj.1]
      exact hinv.disjLive2 i j hi0 hj0 hne (hmi.2.2.2.2 hli) (hmj.2.2.2.2 hlj)
  }

/-- Removing an already-absent local preserves `MemFrameInv` unchanged. -/
theorem memFrameInv_remove_none {pf : ParsedFn} {mm1 mm2 : BasicMem X86_64}
    {locs1 locs2 : SpecMap LocalName (ThinPointer BasicProv)}
    (hinv : MemFrameInv pf mm1 mm2 locs1 locs2)
    {nm : LocalName} (hnone2 : locs2.get nm = none) :
    MemFrameInv pf mm1 mm2 (locs1.remove nm).2 (locs2.remove nm).2 where
  shape := hinv.shape
  len4 := hinv.len4
  noHeap2 := hinv.noHeap2
  resSlot := hinv.resSlot
  init4 := hinv.init4
  sorted1 := localKeysSorted_remove hinv.sorted1 nm
  sorted2 := localKeysSorted_remove hinv.sorted2 nm
  keysEq := specMap_remove_keys_eq hinv.keysEq nm
  locsRel := fun nm' => by
    by_cases hEq : nm' = nm
    · subst hEq
      rw [specMap_get_remove_self hinv.sorted1 nm', specMap_get_remove_self hinv.sorted2 nm']
      trivial
    · rw [specMap_get_remove_ne hinv.sorted1 hEq, specMap_get_remove_ne hinv.sorted2 hEq]
      exact hinv.locsRel nm'
  liveAbove4 := fun i hi hi4 hli => by
    obtain ⟨nm', hg'⟩ := hinv.liveAbove4 i hi hi4 hli
    have hne : nm' ≠ nm := fun hEq => by subst hEq; rw [hnone2] at hg'; cases hg'
    exact ⟨nm', by rwa [specMap_get_remove_ne hinv.sorted2 hne]⟩
  disjLive2 := hinv.disjLive2

theorem memFrameInv_store {pf : ParsedFn} {mm1 mm2 : BasicMem X86_64}
    {locs1 locs2 : SpecMap LocalName (ThinPointer BasicProv)}
    (hinv : MemFrameInv pf mm1 mm2 locs1 locs2)
    {k : Nat} (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
    {bs : List (AbstractByte BasicProv)}
    (hbsLen : bs.length = (mm2.allocations[k]'hk2).data.length) :
    MemFrameInv pf
      ⟨mm1.allocations.set k { (mm1.allocations[k]'hk1) with data := bs }⟩
      ⟨mm2.allocations.set k { (mm2.allocations[k]'hk2) with data := bs }⟩
      locs1 locs2 := by
  have hkS := forall2_getElem hinv.shape k hk1 hk2
  refine memFrameInv_set_at hinv hk1 hk2 _ _
    ⟨rfl, hkS.2.1, hkS.2.2.1, hkS.2.2.2.1, hkS.2.2.2.2.1, hkS.2.2.2.2.2⟩
    rfl rfl rfl rfl hbsLen id (fun _ => rfl) hinv.sorted1 hinv.sorted2 hinv.keysEq
    (fun nm => ?_) (fun ⟨i, hi⟩ hi4 hli => ?_)
  · have hr := hinv.locsRel nm
    cases hg1 : locs1.get nm <;> cases hg2 : locs2.get nm <;> rw [hg1, hg2] at hr
    · trivial
    · exact hr
    · exact hr
    · obtain ⟨ty, sz, al, idx, s, j, hj1, hj2, hj4, hty, hlay, hf, hp1, hp2,
        haddr, hlive, hkind, hal, hdl⟩ := hr
      refine ⟨ty, sz, al, idx, s, j, hj1, hj2, hj4, hty, hlay, hf, hp1, hp2,
        haddr, ?_, hkind, hal, hdl⟩
      by_cases hkj : k = j
      · subst hkj; simpa only [List.getElem_set_self] using hlive
      · simpa only [List.getElem_set_ne hkj] using hlive
  · refine hinv.liveAbove4 i hi hi4 ?_
    by_cases hki : k = i
    · subst hki; simpa only [List.getElem_set_self] using hli
    · simpa only [List.getElem_set_ne hki] using hli

theorem memFrameInv_dealloc_remove {pf : ParsedFn} {mm1 mm2 : BasicMem X86_64}
    {locs1 locs2 : SpecMap LocalName (ThinPointer BasicProv)}
    (hinv : MemFrameInv pf mm1 mm2 locs1 locs2)
    {nm : LocalName} {k : Nat}
    (hk1 : k < mm1.allocations.length) (hk2 : k < mm2.allocations.length)
    (hk4 : 4 ≤ k)
    (hget2 : locs2.get nm = some ⟨(mm2.allocations[k]'hk2).addr, some (⟨Int.ofNat k⟩, ())⟩) :
    MemFrameInv pf
      ⟨mm1.allocations.set k { (mm1.allocations[k]'hk1) with live := false }⟩
      ⟨mm2.allocations.set k { (mm2.allocations[k]'hk2) with live := false }⟩
      (locs1.remove nm).2 (locs2.remove nm).2 := by
  have hkS := forall2_getElem hinv.shape k hk1 hk2
  refine memFrameInv_set_at hinv hk1 hk2 _ _
    ⟨hkS.1, hkS.2.1, hkS.2.2.1, rfl, hkS.2.2.2.2.1, hkS.2.2.2.2.2⟩
    rfl rfl rfl rfl rfl (fun h => nomatch h) (fun h => by omega)
    (localKeysSorted_remove hinv.sorted1 nm) (localKeysSorted_remove hinv.sorted2 nm)
    (specMap_remove_keys_eq hinv.keysEq nm)
    (fun nm' => ?_) (fun ⟨i, hi⟩ hi4 hli => ?_)
  · by_cases hEq : nm' = nm
    · subst hEq
      rw [specMap_get_remove_self hinv.sorted1 nm', specMap_get_remove_self hinv.sorted2 nm']
      trivial
    · rw [specMap_get_remove_ne hinv.sorted1 hEq, specMap_get_remove_ne hinv.sorted2 hEq]
      have hr := hinv.locsRel nm'
      cases hg1 : locs1.get nm' <;> cases hg2 : locs2.get nm' <;> rw [hg1, hg2] at hr
      · trivial
      · exact hr
      · exact hr
      · obtain ⟨ty, sz, al, idx, s, j, hj1, hj2, hj4, hty, hlay, hf, hp1, hp2,
          haddr, hlive, hkind, hal, hdl⟩ := hr
        have hkj : k ≠ j := fun hkjEq => by
          subst hkjEq
          have hrNm := hinv.locsRel nm; rw [hget2] at hrNm
          cases hg1Nm : locs1.get nm <;> rw [hg1Nm] at hrNm
          · exact hrNm
          · obtain ⟨_, _, _, idxNm, _, _, _, _, _, _, _, hfNm, _, hp2Nm, haddrNm, _⟩ := hrNm
            have hkNm := thinPtr_index_inj hp2Nm; subst hkNm
            have hidxEq : idx = idxNm := Classical.byContradiction fun hne =>
              slotAddr_ne 64 hne (haddr.symm.trans haddrNm)
            subst hidxEq
            have he := (findLocalIdx_getElem hf).2.symm.trans (findLocalIdx_getElem hfNm).2
            injection he with hp; injection hp with hnmEq _; exact hEq hnmEq
        refine ⟨ty, sz, al, idx, s, j, hj1, hj2, hj4, hty, hlay, hf, hp1, hp2,
          haddr, ?_, hkind, hal, hdl⟩
        simpa only [List.getElem_set_ne hkj] using hlive
  · by_cases hki : k = i
    · subst hki; simp only [List.getElem_set_self, Bool.false_eq_true] at hli
    · simp only [List.getElem_set_ne hki] at hli
      obtain ⟨nm', hget'⟩ := hinv.liveAbove4 i hi hi4 hli
      have hne : nm' ≠ nm := fun hEq => by
        subst hEq; rw [hget2] at hget'; injection hget' with hp; exact hki (thinPtr_index_inj hp)
      exact ⟨nm', by rwa [specMap_get_remove_ne hinv.sorted2 hne]⟩

theorem memFrameInv_slotAddr_valid {pf : ParsedFn} {mm1 mm2 : BasicMem X86_64}
    {locs1 locs2 : SpecMap LocalName (ThinPointer BasicProv)}
    (hpure : PureLocalScalarFn pf) (hinv : MemFrameInv pf mm1 mm2 locs1 locs2)
    {nm : LocalName} {idx : Nat} {s : STy} {sz : Size} {al : Align}
    (hnone2 : locs2.get nm = none)
    (hfind : findLocalIdx pf.localEntries nm = some (idx, s))
    (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3) :
    let addr := slotAddr 64 idx
    (if addr ≤ 0 then false
     else if !(al.isAligned addr) then false
     else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
     else if mm2.allocations.any (fun a => a.live && a.overlaps addr sz) then false
     else true) = true := by
  have hidxLt : idx < 1024 := Nat.lt_trans (findLocalIdx_getElem hfind).1 hpure.2.2.1
  refine basicMem_slotAddr_valid_disjoint (by decide) (by decide) hidxLt hsz hal ?_
  intro a ha hlive
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  by_cases hk4 : k < 4
  · exact Or.inl (hinv.init4 k hk4).1
  · obtain ⟨nm', hget2⟩ := hinv.liveAbove4 k hk (by omega) hlive
    have hneNm : nm' ≠ nm := fun hEq => by subst hEq; rw [hnone2] at hget2; cases hget2
    have hr := hinv.locsRel nm'; rw [hget2] at hr
    cases hg1 : locs1.get nm' <;> rw [hg1] at hr
    · exact False.elim hr
    · obtain ⟨ty', sz', _, idx', _, k', _, _, _, hty', hlay', hf', _, hp2', haddr',
        _, _, _, hdl'⟩ := hr
      have hkk := thinPtr_index_inj hp2'; subst hkk
      have hneIdx : idx' ≠ idx := by
        intro hIdxEq; subst hIdxEq
        have he1 := (findLocalIdx_getElem hf').2
        have he2 := (findLocalIdx_getElem hfind).2
        rw [he1] at he2; injection he2 with hp; injection hp with hnmEq _
        exact hneNm hnmEq
      obtain ⟨_, sz'', _, hlay'', _, hsz8', _⟩ := hpure.2.2.2.2.2 nm' ty' hty'
      rw [hlay'] at hlay''; injection hlay'' with hls; injection hls with hszEq _; subst hszEq
      exact Or.inr ⟨idx', hneIdx, haddr', by omega⟩

theorem memFrameInv_alloc_insert {pf : ParsedFn} {mm1 mm2 : BasicMem X86_64}
    {locs1 locs2 : SpecMap LocalName (ThinPointer BasicProv)}
    (hpure : PureLocalScalarFn pf) (hinv : MemFrameInv pf mm1 mm2 locs1 locs2)
    {nm : LocalName} {ty : Ty} {sz : Size} {al : Align} {idx : Nat} {s : STy}
    {addr1 : Int}
    (hnone2 : locs2.get nm = none)
    (hty : pf.fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hfind : findLocalIdx pf.localEntries nm = some (idx, s))
    (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3)
    (hal1 : al.isAligned addr1 = true) :
    let k := mm2.allocations.length
    let alloc1 : Allocation Unit Unit :=
      ⟨List.replicate sz.raw .Uninit, addr1, al, .Stack, true, ()⟩
    let alloc2 : Allocation Unit Unit :=
      ⟨List.replicate sz.raw .Uninit, slotAddr 64 idx, al, .Stack, true, ()⟩
    let p1 : ThinPointer BasicProv := ⟨addr1, some (⟨Int.ofNat (mm1.allocations.length)⟩, ())⟩
    let p2 : ThinPointer BasicProv := ⟨slotAddr 64 idx, some (⟨Int.ofNat k⟩, ())⟩
    MemFrameInv pf
      ⟨mm1.allocations ++ [alloc1]⟩
      ⟨mm2.allocations ++ [alloc2]⟩
      (locs1.insertOnly nm p1)
      (locs2.insertOnly nm p2) := by
  intro k alloc1 alloc2 p1 p2
  have hlenEq : mm1.allocations.length = k := relList_length_eq hinv.shape
  have hal2 : al.isAligned (slotAddr 64 idx) = true := slotAddr_aligned 64 idx al hal
  have hnewShape : AllocShapeEq alloc1 alloc2 := ⟨rfl, rfl, rfl, rfl, hal1, hal2⟩
  have hvalid2 := memFrameInv_slotAddr_valid hpure hinv hnone2 hfind hsz hal
  have hnoov2 :
      mm2.allocations.any (fun a => a.live && a.overlaps (slotAddr 64 idx) sz) = false := by
    dsimp only at hvalid2
    split at hvalid2
    · cases hvalid2
    · split at hvalid2
      · cases hvalid2
      · split at hvalid2
        · cases hvalid2
        · split at hvalid2
          · cases hvalid2
          · rename_i hnot; exact Bool.eq_false_iff.mpr hnot
  have hdisjNew : ∀ i (hi : i < k), (mm2.allocations[i]'hi).live = true →
      (mm2.allocations[i]'hi).addr ≠ slotAddr 64 idx := by
    intro i hi hli hEq
    have hnot := (List.any_eq_false.mp hnoov2) (mm2.allocations[i]'hi) (List.getElem_mem _)
    simp only [hli, Bool.true_and, Bool.not_eq_true] at hnot
    unfold Allocation.overlaps at hnot
    dsimp only at hnot
    split at hnot
    · simp only [hEq, beq_self_eq_true] at hnot; cases hnot
    · cases hnot
  have hnone1 : locs1.get nm = none := by
    have hr := hinv.locsRel nm; rw [hnone2] at hr
    cases hg1 : locs1.get nm with
    | none => rfl
    | some _ => rw [hg1] at hr; exact False.elim hr
  refine {
    shape := forall2_append_singleton hinv.shape hnewShape
    len4 := by rw [List.length_append, List.length_singleton]; have := hinv.len4; omega
    noHeap2 := by
      intro a ha hlive
      rcases List.mem_append.mp ha with ha0 | ha1
      · exact hinv.noHeap2 a ha0 hlive
      · simp only [List.mem_singleton] at ha1
        rw [ha1]
        intro hH; cases hH
    resSlot := by
      have h3lt : 3 < k := by have := hinv.len4; omega
      simp only [List.getElem_append_left h3lt]
      exact hinv.resSlot
    init4 := by
      intro i hi4
      have hilt : i < k := by have := hinv.len4; omega
      simp only [List.getElem_append_left hilt]
      exact hinv.init4 i hi4
    sorted1 := localKeysSorted_insertOnly hinv.sorted1 nm p1
    sorted2 := localKeysSorted_insertOnly hinv.sorted2 nm p2
    keysEq := specMap_insertOnly_keys_eq hinv.keysEq nm p1 p2
    locsRel := by
      intro nm'
      by_cases hEq : nm' = nm
      · subst hEq
        rw [specMap_get_insertOnly_eq, specMap_get_insertOnly_eq]
        have hk1 : k < (mm1.allocations ++ [alloc1]).length := by
          rw [List.length_append, List.length_singleton, hlenEq]; exact Nat.lt_succ_self k
        have hk2 : k < (mm2.allocations ++ [alloc2]).length := by
          rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self k
        have hg1 : (mm1.allocations ++ [alloc1])[k]'hk1 = alloc1 :=
          List.getElem_concat_length hlenEq.symm hk1
        have hg2 : (mm2.allocations ++ [alloc2])[k]'hk2 = alloc2 :=
          List.getElem_concat_length rfl hk2
        refine ⟨ty, sz, al, idx, s, k, hk1, hk2, hinv.len4, hty, hlay, hfind,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hg1]; dsimp only [p1, alloc1]; rw [hlenEq]
        · rw [hg2]
        · rw [hg2]
        · rw [hg2]
        · rw [hg2]
        · rw [hg2]
        · rw [hg2]; exact List.length_replicate
      · rw [specMap_get_insertOnly_ne _ hEq, specMap_get_insertOnly_ne _ hEq]
        have hr := hinv.locsRel nm'
        cases hg1 : locs1.get nm' <;> cases hg2 : locs2.get nm' <;> rw [hg1, hg2] at hr
        · trivial
        · exact hr
        · exact hr
        · obtain ⟨ty', sz', al', idx', s', j, hj1, hj2, hj4, hty', hlay', hf', hp1', hp2',
            haddr', hlive', hkind', hal', hdl'⟩ := hr
          have hj1' : j < (mm1.allocations ++ [alloc1]).length :=
            Nat.lt_trans hj1 (by
              rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)
          have hj2' : j < (mm2.allocations ++ [alloc2]).length :=
            Nat.lt_trans hj2 (by
              rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _)
          refine ⟨ty', sz', al', idx', s', j, hj1', hj2', hj4,
            hty', hlay', hf', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (simp only [List.getElem_append_left hj1, List.getElem_append_left hj2]; assumption)
    liveAbove4 := by
      intro i hi hi4 hlive
      have hiLen : i < k + 1 := by rwa [List.length_append, List.length_singleton] at hi
      by_cases hik : i < k
      · simp only [List.getElem_append_left hik] at hlive ⊢
        obtain ⟨nm', hget'⟩ := hinv.liveAbove4 i hik hi4 hlive
        have hne : nm' ≠ nm := fun hEq => by subst hEq; rw [hnone2] at hget'; cases hget'
        exact ⟨nm', by rwa [specMap_get_insertOnly_ne _ hne]⟩
      · have hiEq : i = k := by omega
        subst hiEq
        have hg2 : (mm2.allocations ++ [alloc2])[k]'hi = alloc2 :=
          List.getElem_concat_length rfl hi
        rw [hg2]
        exact ⟨nm, specMap_get_insertOnly_eq locs2 nm p2⟩
    disjLive2 := by
      intro i j hi hj hne hli hlj
      have hiLen : i < k + 1 := by rwa [List.length_append, List.length_singleton] at hi
      have hjLen : j < k + 1 := by rwa [List.length_append, List.length_singleton] at hj
      by_cases hik : i < k <;> by_cases hjk : j < k
      · simp only [List.getElem_append_left hik, List.getElem_append_left hjk] at hli hlj ⊢
        exact hinv.disjLive2 i j hik hjk hne hli hlj
      · have hjEq : j = k := by omega
        subst hjEq
        have hgj : (mm2.allocations ++ [alloc2])[k]'hj = alloc2 :=
          List.getElem_concat_length rfl hj
        rw [List.getElem_append_left hik, hgj]
        exact hdisjNew i hik (by simp only [List.getElem_append_left hik] at hli; exact hli)
      · have hiEq : i = k := by omega
        subst hiEq
        have hgi : (mm2.allocations ++ [alloc2])[k]'hi = alloc2 :=
          List.getElem_concat_length rfl hi
        rw [hgi, List.getElem_append_left hjk]
        exact (hdisjNew j hjk (by simp only [List.getElem_append_left hjk] at hlj; exact hlj)).symm
      · omega
  }

end

/-! ## 6. `PureLocalScalarFn` Static `Function.checkWf` Program Irrelevance & Soundness -/

@[expose] public section

/-- Check that a `Statement` is not `StorageDead` on `ret` or any argument local. -/
def stmtDeadOk (fn : Function) (s : Statement) : Bool :=
  Statement.casesOn (motive := fun _ => Bool) s
    (fun _ _ => true) (fun _ => true) (fun _ _ => true)
    (fun _ _ => true) (fun _ => true) (fun _ => true)
    (fun loc => !(loc == fn.ret || fn.args.any (loc == ·)))

/-- Check that an `Abort` terminator with a continuation block targets an existing block. -/
def termAbortNbOk (fn : Function) (t : Terminator) : Bool :=
  Terminator.casesOn (motive := fun _ => Bool) t
    (fun _ => true) (fun _ _ _ => true) true
    (fun intr args _ nb =>
      if intr == .Abort then
        List.casesOn (motive := fun _ => Bool) args
          (Option.casesOn (motive := fun _ => Bool) nb true fun nb' => (fn.blocks.get nb').isSome)
          (fun _ _ => true)
      else true)
    (fun _ _ _ _ _ _ => true) true (fun _ _ => true) (fun _ => true) true

/-- Decidable side conditions beyond `PureLocalScalarFn` guaranteeing `Function.checkWf = .ok ()`:
all `args`/`ret` exist in `locals`, all blocks are `.Regular`, no `StorageDead` targets `ret` or
an `arg`, and any `Abort` terminator with a continuation block targets an existing block. -/
def pureLocalScalarWfSideConds (fn : Function) : Bool :=
  fn.args.all fn.locals.containsKey &&
  fn.locals.containsKey fn.ret &&
  fn.blocks.values.all fun blk =>
    (blk.kind == .Regular) && blk.statements.all (stmtDeadOk fn) && termAbortNbOk fn blk.terminator

end

public section

private theorem ty_int_checkWf_ok {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    (prog : Program) :
    (MiniRust.Ty.Int it).checkWf X86_64 prog = .ok () ∧
    ∃ al, (MiniRust.Ty.Int it).layout? X86_64 = some (.Sized it.size al) := by
  rcases it with ⟨sg, ⟨raw⟩⟩
  rcases hsz with rfl | rfl | rfl | rfl <;> cases sg <;> exact ⟨rfl, _, rfl⟩

private theorem ty_scalarRoundTrip_checkWf_ok {ty : MiniRust.Ty}
    (hrt : ScalarRoundTrip ty) (prog : Program) :
    ty.checkWf X86_64 prog = .ok () := by
  rcases hrt.1 with rfl | rfl | rfl | rfl <;> rfl

private theorem placeExpr_checkWf_local (locals : SpecMap LocalName MiniRust.Ty)
    (prog : Program) (nm : LocalName) :
    PlaceExpr.checkWf X86_64 locals prog (.Local nm) =
      (match locals.get nm with
       | none => throwWf "PlaceExpr::Local: unknown local name"
       | some localTy => .ok localTy) := rfl

private theorem ensureWfPure_true (msg : String) : ensureWfPure true msg = .ok () := rfl

private theorem valueExpr_checkWf_binop_rel_ok {locals : SpecMap LocalName MiniRust.Ty}
    {prog : Program} {rop : RelOp} {lhs rhs : ValueExpr} {t : MiniRust.Ty}
    (hok : (match t with | .Int _ | .Bool | .Ptr _ => true | _ => false) = true)
    (hl : ValueExpr.checkWf X86_64 locals prog lhs = .ok t)
    (hr : ValueExpr.checkWf X86_64 locals prog rhs = .ok t)
    (hself : (t == t) = true) (hcmp : (rop == .Cmp) = false) :
    ValueExpr.checkWf X86_64 locals prog (.BinOp (.Rel rop) lhs rhs) = .ok .Bool := by
  change (do
    let leftTy ← ValueExpr.checkWf X86_64 locals prog lhs
    let rightTy ← ValueExpr.checkWf X86_64 locals prog rhs
    ensureWfPure (match leftTy with | .Int _ | .Bool | .Ptr _ => true | _ => false)
      "BinOp::Rel: invalid left type"
    ensureWfPure (rightTy == leftTy) "BinOp::Rel: invalid right type"
    match rop with | .Cmp => pure (MiniRust.Ty.Int IntType.I8) | _ => pure MiniRust.Ty.Bool) = _
  rw [hl]; dsimp only [Bind.bind, Except.bind]
  rw [hr]; dsimp only [Bind.bind, Except.bind]
  rw [hok, ensureWfPure_true]; dsimp only [Bind.bind, Except.bind]
  rw [hself, ensureWfPure_true]; dsimp only [Bind.bind, Except.bind]
  cases rop with
  | Cmp => exact False.elim (Bool.noConfusion hcmp)
  | _ => rfl

private theorem coreExprTyped_valueExpr_checkWf_ok {fn : Function}
    (hLoc : ∀ nm ty, fn.locals.get nm = some ty → ScalarRoundTrip ty)
    {fuel : Nat} {e : ValueExpr} {ty : MiniRust.Ty}
    (ht : CoreExprTyped fn fuel e ty) (prog : Program) :
    ValueExpr.checkWf X86_64 fn.locals prog e = .ok ty := by
  induction ht with
  | @constInt _ i it hsz hrep =>
      have htyWf := (ty_int_checkWf_ok hsz prog).1
      have hcWf : Constant.checkWf X86_64 (.Int i) (.Int it) prog = .ok () := by
        change ensureWfPure (it.canRepresent i) _ = .ok (); rw [hrep]; rfl
      change ((MiniRust.Ty.Int it).checkWf X86_64 prog >>= fun _ =>
        Constant.checkWf X86_64 (.Int i) (.Int it) prog >>= fun _ =>
          .ok (MiniRust.Ty.Int it)) = .ok (.Int it)
      rw [htyWf]; dsimp only [Bind.bind, Except.bind]; rw [hcWf]
  | constBool _ => rfl
  | @constPtr _ addr hinb =>
      have hcWf : Constant.checkWf X86_64 (.PointerWithoutProvenance addr)
          (.Ptr (.Raw .None)) prog = .ok () := by
        change ensureWfPure (SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64)) _ = .ok ()
        have hps : Target.ptrSize X86_64 = Size.fromBytesConst 8 := rfl
        rw [hps, hinb]; rfl
      have htyWf : (MiniRust.Ty.Ptr (.Raw .None)).checkWf X86_64 prog = .ok () := rfl
      change ((MiniRust.Ty.Ptr (.Raw .None)).checkWf X86_64 prog >>= fun _ =>
        Constant.checkWf X86_64 (.PointerWithoutProvenance addr) (.Ptr (.Raw .None)) prog >>=
          fun _ => .ok (MiniRust.Ty.Ptr (.Raw .None))) = .ok (MiniRust.Ty.Ptr (.Raw .None))
      rw [htyWf]; dsimp only [Bind.bind, Except.bind]; rw [hcWf]
  | unitTuple => rfl
  | loadLocal hget =>
      obtain ⟨_, _, hlay, _⟩ := (hLoc _ _ hget).2
      change (PlaceExpr.checkWf X86_64 fn.locals prog _ >>= _) = .ok _
      rw [placeExpr_checkWf_local, hget]; dsimp only [Bind.bind, Except.bind]; rw [hlay]; rfl
  | intNeg _ ih =>
      change (ValueExpr.checkWf X86_64 fn.locals prog _ >>= _) = .ok _
      rw [ih]; rfl
  | @transmuteBool _ _ dst h1 _ ih =>
      obtain ⟨hdstWf, _, hdstLay⟩ := ty_int_checkWf_ok (it := dst) (Or.inl h1) prog
      change (ValueExpr.checkWf X86_64 fn.locals prog _ >>= _) = .ok (MiniRust.Ty.Int dst)
      rw [ih]; dsimp only [Bind.bind, Except.bind]
      have hbLay : MiniRust.Ty.Bool.layout? X86_64 =
          some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
      rw [hbLay]; dsimp only [Bind.bind, Except.bind]
      rw [hdstWf]; dsimp only [Bind.bind, Except.bind]; rw [hdstLay]; rfl
  | @binInt _ iop lhs rhs it _ _ _ ihl ihr =>
      have hself : (it == it) = true := (intType_beq_iff it it).mpr rfl
      change (ValueExpr.checkWf X86_64 fn.locals prog lhs >>= _) = .ok (MiniRust.Ty.Int it)
      rw [ihl]; dsimp only [Bind.bind, Except.bind]; rw [ihr]; dsimp only [Bind.bind, Except.bind]
      cases iop <;> first | rfl | (rw [hself]; rfl)
  | @binRelInt _ rop _ _ it hcmp _ _ ihl ihr =>
      have hself : (MiniRust.Ty.Int it == .Int it) = true := by
        show MiniRust.Ty.beq (.Int it) (.Int it) = true
        unfold MiniRust.Ty.beq; exact (intType_beq_iff it it).mpr rfl
      exact valueExpr_checkWf_binop_rel_ok rfl ihl ihr hself hcmp
  | binRelPtr hcmp _ _ ihl ihr =>
      have hself : (MiniRust.Ty.Ptr (.Raw .None) == .Ptr (.Raw .None)) = true := by
        show MiniRust.Ty.beq (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) = true
        unfold MiniRust.Ty.beq; rfl
      exact valueExpr_checkWf_binop_rel_ok rfl ihl ihr hself hcmp

private theorem forIn_list_congr {α β : Type} {xs : List α}
    {f g : α → β → WfM (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ b, f x b = g x b) :
    ∀ (init : β), forIn xs init f = forIn xs init g := by
  induction xs with
  | nil => intro _; rfl
  | cons a tl ih =>
      intro init
      simp only [ForIn.forIn, List.forIn'_cons, Bind.bind, Except.bind]
      rw [h a (List.mem_cons_self ..) init]
      cases g a init with
      | error _ => rfl
      | ok step =>
          cases step with
          | done _ => rfl
          | yield b' => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) b'

private theorem forIn_list_unit_ok {α : Type} {xs : List α}
    {f : α → PUnit → WfM (ForInStep PUnit)}
    (h : ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      simp only [ForIn.forIn, List.forIn'_cons, Bind.bind, Except.bind]
      rw [h a (List.mem_cons_self ..)]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem wfM_bind_congr {α β : Type} {a1 a2 : WfM α} {f1 f2 : α → WfM β}
    (ha : a1 = a2) (hf : ∀ x, f1 x = f2 x) :
    (a1 >>= f1) = (a2 >>= f2) := by
  rw [ha]
  cases a2 with
  | error _ => rfl
  | ok x => exact hf x

private theorem coreStmtWf_checkWf_prog_irrel {fn : Function}
    (hLoc : ∀ nm ty, fn.locals.get nm = some ty → ScalarRoundTrip ty)
    {s : Statement} (hs : CoreStmtWf fn s = true) (prog1 prog2 : Program) :
    s.checkWf X86_64 fn prog1 = s.checkWf X86_64 fn prog2 := by
  cases CoreStmtTyped.of_wf hs with
  | storageLive _ | storageDead _ => rfl
  | validateLocal _ _ | placeMentionLocal _ | deinitLocal _ =>
      unfold Statement.checkWf; dsimp only; rw [placeExpr_checkWf_local, placeExpr_checkWf_local]
  | assignLocal hty hrhs _ =>
      unfold Statement.checkWf; dsimp only
      rw [placeExpr_checkWf_local, placeExpr_checkWf_local, hty,
        coreExprTyped_valueExpr_checkWf_ok hLoc hrhs prog1,
        coreExprTyped_valueExpr_checkWf_ok hLoc hrhs prog2]

private theorem coreStmtWf_checkWf_ok {fn : Function}
    (hLoc : ∀ nm ty, fn.locals.get nm = some ty → ScalarRoundTrip ty)
    {s : Statement} (hDead : stmtDeadOk fn s = true) (hs : CoreStmtWf fn s = true)
    (prog : Program) :
    s.checkWf X86_64 fn prog = .ok () := by
  cases CoreStmtTyped.of_wf hs with
  | storageLive hty =>
      unfold Statement.checkWf SpecMap.containsKey ensureWfPure
      dsimp only; rw [hty]; rfl
  | storageDead hty =>
      unfold stmtDeadOk at hDead; rw [Bool.not_eq_true'] at hDead
      unfold Statement.checkWf SpecMap.containsKey ensureWfPure
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [hty, hDead]; rfl
  | validateLocal _ hty | deinitLocal hty =>
      obtain ⟨_, _, hlay, _⟩ := (hLoc _ _ hty).2
      unfold Statement.checkWf; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [placeExpr_checkWf_local, hty]; dsimp only; rw [hlay]; rfl
  | placeMentionLocal hty =>
      unfold Statement.checkWf; dsimp only; rw [placeExpr_checkWf_local, hty]; rfl
  | assignLocal hty hrhs heq =>
      have hrt := hLoc _ _ hty
      have hEq := ty_beq_right_eq_of_scalarRoundTrip hrt heq; subst hEq
      obtain ⟨_, _, hlay, _⟩ := hrt.2
      unfold Statement.checkWf; dsimp only
      rw [placeExpr_checkWf_local, hty]
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [coreExprTyped_valueExpr_checkWf_ok hLoc hrhs prog]
      dsimp only
      rw [ty_beq_self_of_scalarRoundTrip hrt, ensureWfPure_true]
      dsimp only; rw [hlay]; rfl

private theorem coreTermWf_checkWf_prog_irrel {fn : Function}
    (hLoc : ∀ nm ty, fn.locals.get nm = some ty → ScalarRoundTrip ty)
    {term : Terminator} (ht : CoreTermWf fn term = true) (kind : BbKind)
    (prog1 prog2 : Program) :
    term.checkWf X86_64 kind fn prog1 = term.checkWf X86_64 kind fn prog2 := by
  cases CoreTermTyped.of_wf ht with
  | goto _ | unreachable | return_ => rfl
  | abort _ =>
      unfold Terminator.checkWf
      dsimp only [ForIn.forIn, List.forIn'_nil, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [placeExpr_checkWf_local, placeExpr_checkWf_local]
  | assume _ _ hcond =>
      unfold Terminator.checkWf; dsimp only
      rw [placeExpr_checkWf_local, placeExpr_checkWf_local]
      refine wfM_bind_congr rfl fun rty => ?_
      cases rty.layout? X86_64 with
      | none => rfl
      | some _ =>
          exact wfM_bind_congr rfl fun _ =>
            wfM_bind_congr (forIn_list_congr (fun a ha _ => by
              rw [List.mem_singleton.mp ha,
                coreExprTyped_valueExpr_checkWf_ok hLoc hcond prog1,
                coreExprTyped_valueExpr_checkWf_ok hLoc hcond prog2]) PUnit.unit) fun _ => rfl
  | switchInt hval _ _ =>
      unfold Terminator.checkWf; dsimp only
      rw [coreExprTyped_valueExpr_checkWf_ok hLoc hval prog1,
        coreExprTyped_valueExpr_checkWf_ok hLoc hval prog2]

private theorem checkNextBlock_regular_ok {fn : Function}
    (hReg : ∀ blk ∈ fn.blocks.values, blk.kind = .Regular)
    {nb : BbName} (hget : (fn.blocks.get nb).isSome = true) :
    fn.checkNextBlock .Regular nb = .ok () := by
  unfold Function.checkNextBlock
  cases hg : fn.blocks.get nb with
  | none => rw [hg] at hget; cases hget
  | some blk =>
      have hmem : blk ∈ fn.blocks.values := by
        unfold SpecMap.get at hg
        cases hf : fn.blocks.entries.find? (fun (ek, _) => compare ek nb == .eq) with
        | none => rw [hf] at hg; cases hg
        | some p =>
            rw [hf] at hg; injection hg with hp
            exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hf, hp⟩
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, ensureWfPure]
      rw [hReg blk hmem]; rfl

private theorem coreTermWf_checkWf_ok {fn : Function}
    (hLoc : ∀ nm ty, fn.locals.get nm = some ty → ScalarRoundTrip ty)
    (hReg : ∀ blk ∈ fn.blocks.values, blk.kind = .Regular)
    {term : Terminator} (hAbortNb : termAbortNbOk fn term = true)
    (ht : CoreTermWf fn term = true) (prog : Program) :
    term.checkWf X86_64 .Regular fn prog = .ok () := by
  rcases CoreTermTyped.of_wf ht with hnb | _ | _ | hrty | ⟨hret, hnb, hcond⟩ | ⟨hval, hfb, hcases⟩
  · exact checkNextBlock_regular_ok hReg hnb
  · rfl
  · rfl
  · rename_i _ nb _
    obtain ⟨_, _, hlay, _⟩ := (hLoc _ _ hrty).2
    unfold Terminator.checkWf; dsimp only
    rw [placeExpr_checkWf_local, hrty]; dsimp only [Bind.bind, Except.bind]
    rw [hlay]; simp only [ForIn.forIn, List.forIn'_nil, Pure.pure, Except.pure]
    cases nb with
    | none => rfl
    | some _ => exact checkNextBlock_regular_ok hReg hAbortNb
  · unfold Terminator.checkWf; dsimp only
    rw [placeExpr_checkWf_local, hret]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [forIn_list_unit_ok (xs := [_])]
    · exact checkNextBlock_regular_ok hReg hnb
    · intro arg harg
      rw [List.mem_singleton.mp harg, coreExprTyped_valueExpr_checkWf_ok hLoc hcond prog]; rfl
  · unfold Terminator.checkWf; dsimp only
    rw [coreExprTyped_valueExpr_checkWf_ok hLoc hval prog]
    dsimp only [Bind.bind, Except.bind]
    rw [forIn_list_unit_ok (xs := _)]
    · exact checkNextBlock_regular_ok hReg hfb
    · intro p hp
      obtain ⟨hrep, hnb⟩ := hcases p hp
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [hrep, ensureWfPure_true]; dsimp only [Bind.bind, Except.bind]
      rw [checkNextBlock_regular_ok hReg hnb]

private theorem specSet_contains_iff_mem (s : SpecSet LocalName) (x : LocalName) :
    s.contains x = true ↔ x ∈ s.elements := by
  unfold SpecSet.contains
  rw [List.any_eq_true]
  exact ⟨fun ⟨e, he, hcmp⟩ =>
      ((localName_compare_eq_iff e x).mp (beq_iff_eq.mp hcmp)) ▸ he,
    fun hx => ⟨x, hx, beq_iff_eq.mpr ((localName_compare_eq_iff x x).mpr rfl)⟩⟩

private theorem specSet_mem_insertSorted (x y : LocalName) :
    ∀ (xs : List LocalName), y ∈ SpecSet.insertSorted x xs ↔ y = x ∨ y ∈ xs := by
  intro xs
  induction xs with
  | nil =>
      change y ∈ [x] ↔ y = x ∨ y ∈ []
      simp only [List.mem_singleton, List.not_mem_nil, or_false]
  | cons e rest ih =>
      unfold SpecSet.insertSorted
      cases hc : compare x e with
      | lt => simp only [List.mem_cons]
      | eq =>
          have hxe : x = e := (localName_compare_eq_iff x e).mp hc
          subst hxe; simp only [List.mem_cons, or_self_left]
      | gt =>
          rw [List.mem_cons, ih, List.mem_cons, ← or_assoc, or_comm (a := y = e), or_assoc]

private theorem forIn_args_tryInsert_ok
    {step : LocalName → SpecSet LocalName → WfM (ForInStep (SpecSet LocalName))} :
    ∀ (args : List LocalName) (s0 : SpecSet LocalName),
      args.Nodup →
      (∀ a ∈ args, a ∉ s0.elements) →
      (∀ a ∈ args, ∀ s, a ∉ s.elements → step a s = .ok (.yield (s.insert a))) →
      ∃ s1 : SpecSet LocalName,
        (∀ x, x ∈ s1.elements ↔ x ∈ args ∨ x ∈ s0.elements) ∧
        forIn args s0 step = .ok s1 := by
  intro args
  induction args with
  | nil =>
      intro s0 _ _ _
      exact ⟨s0, fun _ => by simp only [List.not_mem_nil, false_or], rfl⟩
  | cons a tl ih =>
      intro s0 hnd hdisj hstep
      rw [List.nodup_cons] at hnd
      have haNot := hdisj a (List.mem_cons_self ..)
      have hdisj' : ∀ b ∈ tl, b ∉ (s0.insert a).elements := by
        intro b hb hmem
        rcases (specSet_mem_insertSorted a b s0.elements).mp hmem with rfl | hs0
        · exact hnd.1 hb
        · exact hdisj b (List.mem_cons_of_mem _ hb) hs0
      obtain ⟨s1, hs1Mem, hs1Run⟩ := ih (s0.insert a) hnd.2 hdisj'
        (fun b hb => hstep b (List.mem_cons_of_mem _ hb))
      refine ⟨s1, fun x => ?_, ?_⟩
      · rw [hs1Mem x]; unfold SpecSet.insert
        rw [specSet_mem_insertSorted, List.mem_cons, ← or_assoc, or_comm (a := x ∈ tl)]
      · simp only [ForIn.forIn, List.forIn'_cons, Bind.bind, Except.bind,
          hstep a (List.mem_cons_self ..) s0 haNot]
        exact hs1Run

private theorem wfM_forIn_args_ok {β : Type}
    {step : LocalName → SpecSet LocalName → WfM (ForInStep (SpecSet LocalName))}
    {cont : SpecSet LocalName → WfM β} {res : WfM β}
    (args : List LocalName) (s0 : SpecSet LocalName)
    (hnd : args.Nodup) (hdisj : ∀ a ∈ args, a ∉ s0.elements)
    (hstep : ∀ a ∈ args, ∀ s, a ∉ s.elements → step a s = .ok (.yield (s.insert a)))
    (hcont : ∀ s1 : SpecSet LocalName,
      (∀ x, x ∈ s1.elements ↔ x ∈ args ∨ x ∈ s0.elements) → cont s1 = res) :
    (forIn args s0 step >>= cont) = res := by
  obtain ⟨s1, hmem, hrun⟩ := forIn_args_tryInsert_ok args s0 hnd hdisj hstep
  rw [hrun]; exact hcont s1 hmem

/-- Static `Function.checkWf X86_64` is completely independent of the ambient `Program` for any
`PureLocalScalarFn` whose parsed block list matches `pf.fn.blocks.entries`. -/
theorem pureLocalScalarFn_checkWf_prog_irrel {pf : ParsedFn}
    (hPure : PureLocalScalarFn pf) (hbb : pf.bbEntries = pf.fn.blocks.entries)
    (prog1 prog2 : Program) :
    pf.fn.checkWf X86_64 prog1 = pf.fn.checkWf X86_64 prog2 := by
  have hLocWf : ∀ ty ∈ pf.fn.locals.values,
      ty.checkWf X86_64 prog1 = ty.checkWf X86_64 prog2 := by
    intro ty hty
    obtain ⟨⟨nm, ty'⟩, hmem, hEq⟩ := List.mem_map.mp hty
    dsimp only at hEq; subst hEq
    have hrt := hPure.2.2.2.2.2 nm ty' (specMap_get_of_mem_entries hPure.2.1 hmem)
    rw [ty_scalarRoundTrip_checkWf_ok hrt prog1, ty_scalarRoundTrip_checkWf_ok hrt prog2]
  have hBlkCore : ∀ blk ∈ pf.fn.blocks.values,
      (∀ s ∈ blk.statements, CoreStmtWf pf.fn s = true) ∧
      CoreTermWf pf.fn blk.terminator = true := by
    intro blk hblk
    obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hblk
    rw [← hbb] at hpMem; rw [← hpEq]; exact hPure.1.2.2 p hpMem
  unfold Function.checkWf
  refine wfM_bind_congr (forIn_list_congr (fun ty hty _ => ?_) PUnit.unit) fun _ => ?_
  · rw [hLocWf ty hty]
  · refine wfM_bind_congr rfl fun sl => wfM_bind_congr rfl fun _ => ?_
    cases sl.tryInsert pf.fn.ret with
    | error _ => rfl
    | ok _ =>
        refine wfM_bind_congr (forIn_list_congr (fun blk hblk _ => ?_) PUnit.unit) fun _ => rfl
        obtain ⟨hStmts, hTerm⟩ := hBlkCore blk hblk
        refine wfM_bind_congr (forIn_list_congr (fun s hs _ => ?_) PUnit.unit) fun _ => ?_
        · rw [coreStmtWf_checkWf_prog_irrel hPure.2.2.2.2.2 (hStmts s hs) prog1 prog2]
        · rw [coreTermWf_checkWf_prog_irrel hPure.2.2.2.2.2 hTerm blk.kind prog1 prog2]

/-- Direct static well-formedness (`pf.fn.checkWf X86_64 prog = .ok ()`) for any
`PureLocalScalarFn` satisfying the decidable side conditions `pureLocalScalarWfSideConds`,
eliminating per-function `ValueExpr.checkWf`/`PlaceExpr.checkWf` manual unfolding proofs. -/
theorem pureLocalScalarFn_checkWf_ok {pf : ParsedFn}
    (hPure : PureLocalScalarFn pf) (hbb : pf.bbEntries = pf.fn.blocks.entries)
    (hSide : pureLocalScalarWfSideConds pf.fn = true) (prog : Program) :
    pf.fn.checkWf X86_64 prog = .ok () := by
  unfold pureLocalScalarWfSideConds at hSide
  rw [Bool.and_eq_true, Bool.and_eq_true] at hSide
  obtain ⟨⟨hArgsCont, hRetCont⟩, hBlksSide⟩ := hSide
  have hArgsCont' := List.all_eq_true.mp hArgsCont
  have hBlkSide' : ∀ blk ∈ pf.fn.blocks.values,
      blk.kind = .Regular ∧
      (∀ s ∈ blk.statements, stmtDeadOk pf.fn s = true) ∧
      termAbortNbOk pf.fn blk.terminator = true := by
    intro blk hblk
    have h1 := List.all_eq_true.mp hBlksSide blk hblk
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    refine ⟨?_, List.all_eq_true.mp h1.1.2, h1.2⟩
    cases hk : blk.kind <;> rw [hk] at h1 <;> first | rfl | cases h1.1.1
  have hReg : ∀ blk ∈ pf.fn.blocks.values, blk.kind = .Regular :=
    fun blk hblk => (hBlkSide' blk hblk).1
  unfold Function.checkWf
  rw [forIn_list_unit_ok (xs := pf.fn.locals.values)]
  · change (forIn pf.fn.args SpecSet.empty _ >>= _) = (Except.ok () : WfM Unit)
    refine wfM_forIn_args_ok pf.fn.args SpecSet.empty hPure.2.2.2.1
      (fun _ _ => List.not_mem_nil) ?_ ?_
    · intro a ha s haNot
      have hnot : s.contains a = false :=
        Bool.eq_false_iff.mpr fun h => haNot ((specSet_contains_iff_mem s a).mp h)
      have htry : s.tryInsert a = .ok (s.insert a) := by
        unfold SpecSet.tryInsert; rw [hnot]; rfl
      rw [hArgsCont' a ha, ensureWfPure_true]
      dsimp only [Bind.bind, Except.bind]
      rw [htry]; rfl
    · intro sl hslMem
      have hRetNot : sl.contains pf.fn.ret = false :=
        Bool.eq_false_iff.mpr fun hc => by
          have hm := (hslMem pf.fn.ret).mp ((specSet_contains_iff_mem sl pf.fn.ret).mp hc)
          rcases hm with harg | hnil
          · exact hPure.2.2.2.2.1 harg
          · exact nomatch hnil
      have hRetIns : sl.tryInsert pf.fn.ret = .ok (sl.insert pf.fn.ret) := by
        unfold SpecSet.tryInsert; rw [hRetNot]; rfl
      dsimp only [Bind.bind, Except.bind]
      rw [hRetCont, ensureWfPure_true]
      dsimp only [Bind.bind, Except.bind]
      rw [hRetIns]
      rw [forIn_list_unit_ok (xs := pf.fn.blocks.values)]
      · rfl
      · intro blk hblk
        obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hblk
        rw [← hbb] at hpMem
        have hcore := hPure.1.2.2 p hpMem
        rw [hpEq] at hcore
        obtain ⟨hKind, hDead, hAbortNb⟩ := hBlkSide' blk hblk
        rw [forIn_list_unit_ok (xs := blk.statements)]
        · dsimp only [Bind.bind, Except.bind]
          rw [hKind, coreTermWf_checkWf_ok hPure.2.2.2.2.2 hReg hAbortNb hcore.2 prog]; rfl
        · intro s hs
          rw [coreStmtWf_checkWf_ok hPure.2.2.2.2.2 (hDead s hs) (hcore.1 s hs) prog]; rfl
  · intro ty hty
    obtain ⟨⟨nm, ty'⟩, hmem, hEq⟩ := List.mem_map.mp hty
    dsimp only at hEq; subst hEq
    have hrt := hPure.2.2.2.2.2 nm ty' (specMap_get_of_mem_entries hPure.2.1 hmem)
    obtain ⟨sz, al, hlay, _⟩ := hrt.2
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [ty_scalarRoundTrip_checkWf_ok hrt prog]
    dsimp only [Bind.bind, Except.bind]
    rw [hlay]; rfl

end

end LeanQbe.T.Frontend.MiniRustSpec
