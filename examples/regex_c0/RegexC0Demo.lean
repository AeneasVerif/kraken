module

public import RegexC0.Tactic
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Native.Std3Guard
meta import RegexC0.Tactic

/-!
# `RegexC0Demo`: membership proofs that run the verified C0 checker

`regex_c0!` (native code or the compiled verified interpreter, one observation axiom) proves
`r.lang w` and `¬ r.lang w`. `kernel_only` checks that the same pipeline, with the C0 code run
by the kernel, needs no axiom beyond the standard three. The kernel checks that the bytes
decode to `r` and `w`.
-/

set_option autoImplicit false

namespace RegexC0Demo

open RegexSpec

/-- `[lo-hi]` on characters. -/
@[reducible] def cr (lo hi : Char) : RE := .range lo.toNat hi.toNat

/-- Any character. -/
@[reducible] def anyc : RE := .range 0 0x10FFFF

/-- `[a-z][a-z0-9]*`. -/
@[reducible] def ident : RE := .cat (cr 'a' 'z') (.star (.alt (cr 'a' 'z') (cr '0' '9')))

theorem ident_pos : ident.lang "x42abc".toList := by regex_c0!

theorem ident_neg : ¬ ident.lang "4x".toList := by regex_c0!

theorem empty_neg : ¬ RE.empty.lang [] := by regex_c0!

theorem eps_pos : RE.eps.lang [] := by regex_c0!

/-- Unicode: Greek letters (without accents: `ό` is outside `α-ω`), then a euro sign, then an
emoji. -/
theorem unicode_pos :
    (RE.cat (.star (cr 'α' 'ω')) (.cat (cr '€' '€') (.range 0x1F600 0x1F64F))).lang
      "λογος€😀".toList := by
  regex_c0!

theorem unicode_neg :
    ¬ (RE.cat (.star (cr 'α' 'ω')) (.cat (cr '€' '€') (.range 0x1F600 0x1F64F))).lang
      "logos€😀".toList := by
  regex_c0!

/-- Strings with no `a`: complement of `.*a.*`. -/
@[reducible] def noA : RE := .compl (.cat (.star anyc) (.cat (cr 'a' 'a') (.star anyc)))

/-- Strings of even length, intersected with strings without `a`. -/
@[reducible] def evenNoA : RE := .inter (.star (.cat anyc anyc)) noA

theorem evenNoA_pos : evenNoA.lang "bcdbcd".toList := by regex_c0!

theorem evenNoA_neg_odd : ¬ evenNoA.lang "bcdbc".toList := by regex_c0!

theorem evenNoA_neg_a : ¬ evenNoA.lang "bcabcd".toList := by regex_c0!

/-- 50 characters of `(ab)*`. -/
def ab50 : String := "ababababababababababababababababababababababababab"

/-- A long string: 2000 characters of `(ab)*`, built from literals with `++` (the tactic accepts
such strings; the kernel checks that the characters it states form the string). -/
def ab2000 : String :=
  ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++
  ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++
  ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++
  ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50 ++ ab50

/-- The long string against `(ab)*`. -/
theorem long_pos : (RE.star (.cat (cr 'a' 'a') (cr 'b' 'b'))).lang ab2000.toList := by
  regex_c0!

/-- The same long string, against `(ab)*b`. -/
theorem long_neg :
    ¬ (RE.cat (.star (.cat (cr 'a' 'a') (cr 'b' 'b'))) (cr 'b' 'b')).lang ab2000.toList := by
  regex_c0!

/-- `(a|b)* a (a|b)^5`: the derivatives outgrow the first scratch size, so the tactic retries
with a bigger buffer (return code `3`). -/
@[reducible] def ab : RE := .alt (cr 'a' 'a') (cr 'b' 'b')
@[reducible] def sixth : RE :=
  .cat (.cat (.cat (.cat (.cat (.cat (.star ab) (cr 'a' 'a')) ab) ab) ab) ab) ab

theorem sixth_pos : sixth.lang "bbbbabbbabaabbbabbabaaabbbabbbbb".toList := by regex_c0!

theorem sixth_neg : ¬ sixth.lang "abbababbbabaabbbabbabaaabbbbbbbb".toList := by regex_c0!

/-- Internal regression check, not user syntax: the same pipeline with the C0 code run by the
kernel (`ExecPolicy.kernelOnly`) closes the goal with no axiom beyond the standard three. The
input is a one-record regex and the empty string: one derivative step (a one-character string)
already exceeds the default heartbeat limit. -/
theorem kernel_only : RE.eps.lang [] := by
  run_tac RegexC0.Tactic.regexC0 { policy := some .kernelOnly }

set_option linter.unusedVariables false in
/-- A false goal is rejected. -/
example : True := by
  fail_if_success
    have : ident.lang "4x".toList := by regex_c0!
  trivial

/-! ## Axioms -/

open Lean LeanQbe.T.Native.Std3Guard in
run_meta do
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let isObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 || (n.toString.splitOn "_interp_obs").length > 1
  for thm in [``kernel_only] do
    for ax in ← collectAxioms thm do
      unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
  for thm in [``ident_pos, ``ident_neg, ``empty_neg, ``eps_pos, ``unicode_pos, ``unicode_neg,
      ``evenNoA_pos, ``evenNoA_neg_odd, ``evenNoA_neg_a, ``long_pos, ``long_neg,
      ``sixth_pos, ``sixth_neg] do
    let axs ← collectAxioms thm
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{thm}: expected 0 observation axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
    else
      unless (axs.filter isObs).size == 1 do
        throwError "{thm}: expected exactly one observation axiom, got {axs}"
      for ax in axs do
        unless isObs ax || allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"

end RegexC0Demo
