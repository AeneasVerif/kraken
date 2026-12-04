module

public import RegexC0.Tactic
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Native.Std3Guard

/-!
# `RegexDemo`: the `regex_c0!` showcase run by `scripts/native_ci.sh`

Two goals proved by `regex_c0!` under whatever execution the build selects: native code when a
realization for the host is registered and the loader may map executable memory, the verified
interpreter otherwise (`LEANQBE_NATIVE_HOST=none`, `-Dleanqbe.exec.policy=interp`, W^X denied).
The check below fails unless each theorem depends on exactly one observation axiom of the
expected kind (`_native_obs` with one loaded image, or `_interp_obs` with none) besides the
standard three. Run with `lake lean RegexDemo.lean` (`lake lean` loads the native loader).
-/

set_option autoImplicit false

namespace RegexDemo

open RegexSpec

/-- `abba ∈ [a-b]*`. -/
public theorem ci_pos : (RE.star (.range 97 98)).lang "abba".toList := by regex_c0!

/-- `abc ∉ [a-b]*`. -/
public theorem ci_neg : ¬ (RE.star (.range 97 98)).lang "abc".toList := by regex_c0!

open Lean Meta LeanQbe.T.Native.Std3Guard in
run_meta do
  let isNat (n : Name) : Bool := (n.toString.splitOn "_native_obs").length > 1
  let isInt (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  let native := (← collectAxioms ``ci_pos).any isNat
  let imgs ← LeanQbe.Attest.loadedImages
  let want : Nat := if native then 1 else 0
  unless imgs == want do throwError "expected loadedImages={want}, got {imgs}"
  for thm in [``ci_pos, ``ci_neg] do
    let axs ← collectAxioms thm
    let obs := axs.filter fun ax => isNat ax || isInt ax
    unless obs.size == 1 && (if native then obs.all isNat else obs.all isInt) do
      throwError "{thm}: expected one {if native then "_native_obs" else "_interp_obs"}, got {axs}"
    for ax in axs do
      unless isNat ax || isInt ax || allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  IO.println s!"RegexDemo (mechanism={if native then "native" else "interp"}, \
    loadedImages={imgs}): membership attested PASS"

#print axioms ci_pos
#print axioms ci_neg

end RegexDemo
