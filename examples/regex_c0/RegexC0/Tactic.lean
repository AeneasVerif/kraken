module

public import RegexC0.Proc
public import RegexC0.Native
public import LeanQbeAttest
public meta import Lean
meta import LeanQbeAttest
meta import RegexC0.Proc

/-!
# `RegexC0.Tactic`: `regex_c0!`, membership proofs that run the verified C0 checker

`regex_c0!` proves `r.lang w` and `¬ r.lang w` for a closed `r : RegexSpec.RE` and a closed
`w : List Char` (typically `"abc".toList`) by

1. encoding `r` as records (post-order, children first) and `w` as `u64` code points (untrusted),
2. running the verified C0 `rx_match` on them through `LeanQbe.Attest.runExec`,
3. applying `rx_lang` or `rx_not_lang` to the attested postcondition, and
4. leaving it to the kernel to check that the bytes hold `r` and `w` (`encP`: the kernel encodes
   `r`; `codesK` reads the string).

The scratch buffer is sized from the input and the checker runs once, attested. Only if it runs
out of room (return code `3`) are the sizes doubled, with (unattested) probes, until it has
room; then it runs once more, attested, at that size.

`regex_c0!` uses the default policy (native code or the compiled verified interpreter) and
records the observed run as an observation axiom. The kernel-only policy is not user syntax;
`regexC0 { policy := some .kernelOnly }` is kept for an internal regression check.
-/

set_option autoImplicit false

namespace RegexC0.Tactic

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native RegexC0 RegexSpec

meta section

/-- Maximum scratch buffer size in bytes for `regex_c0!` probes. -/
public register_option regex_c0.maxScratchBytes : Nat := {
  defValue := 2 ^ 32
  descr := "Maximum scratch buffer size in bytes for regex_c0! probes"
}

/-- A natural number literal (after `whnf` if needed). -/
private def natOf (e : Expr) : MetaM Nat := do
  if let some n ← evalNat e |>.run then return n
  match (← whnf e) with
  | .lit (.natVal n) => return n
  | e' => throwError "regex_c0: not a numeral: {e'}"

private abbrev EncM := StateT (Array (Nat × Nat × Nat)) MetaM

private def push (t a b : Nat) : EncM Nat := do
  let rs ← get
  set (rs.push (t, a, b))
  return rs.size

/-- Encode a closed regex as records, children before parents; returns its record index. -/
private partial def encRE (e : Expr) : EncM Nat := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``RE.empty, #[]) => push 0 0 0
  | (``RE.eps, #[]) => push 1 0 0
  | (``RE.range, #[lo, hi]) =>
    let (lo, hi) := (← natOf lo, ← natOf hi)
    unless lo < 2 ^ 64 ∧ hi < 2 ^ 64 do throwError "regex_c0: range bound too large"
    push 2 lo hi
  | (``RE.cat, #[a, b]) => do let i ← encRE a; let j ← encRE b; push 3 i j
  | (``RE.alt, #[a, b]) => do let i ← encRE a; let j ← encRE b; push 4 i j
  | (``RE.inter, #[a, b]) => do let i ← encRE a; let j ← encRE b; push 5 i j
  | (``RE.compl, #[a]) => do let i ← encRE a; push 6 i 0
  | (``RE.star, #[a]) => do let i ← encRE a; push 7 i 0
  | _ => throwError "regex_c0: not a closed regex: {e}"

/-- The value of a closed string built from literals with `++` (`String.append`) and constants
that unfold to such terms. -/
private partial def strLit? (e : Expr) : MetaM (Option String) := do
  let e := (← instantiateMVars e).consumeMData
  if let .lit (.strVal s) := e then return some s
  match e.getAppFnArgs with
  | (``HAppend.hAppend, #[.const ``String _, .const ``String _, .const ``String _, _, a, b])
  | (``String.append, #[a, b]) =>
    let some a ← strLit? a | return none
    let some b ← strLit? b | return none
    return some (a ++ b)
  | _ =>
    if e.getAppFn.isConst then
      if let some e' ← unfoldDefinition? e then return ← strLit? e'
    return none

/-- The code points of a closed `List Char`. -/
private partial def codesOf (e : Expr) : MetaM (Array Nat) := do
  let e ← instantiateMVars e
  if let (``String.toList, #[s]) := e.getAppFnArgs then
    if let some s ← strLit? s then
      return s.toList.toArray.map Char.toNat
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.nil, #[_]) => return #[]
  | (``List.cons, #[_, c, t]) =>
    let c ← instantiateMVars c
    let n ← match c.getAppFnArgs with
      | (``Char.ofNat, #[n]) => pure (Char.ofNat (← natOf n)).toNat
      | _ => natOf (mkApp (mkConst ``Char.toNat) c)
    return #[n] ++ (← codesOf t)
  | _ => throwError "regex_c0: not a closed string: {e}"

private def pushWord (out : ByteArray) (w : Nat) : ByteArray := Id.run do
  let mut out := out
  for i in [0:8] do out := out.push ((w >>> (8 * i)) % 256).toUInt8
  return out

/-- `⌈log₂ n⌉`, at least `1`. -/
private def clog2 (n : Nat) : Nat := Id.run do
  let mut k := 1
  while 2 ^ k < n do k := k + 1
  return k

/-- The regex buffer at scale `s` and the scratch size it needs, in bytes. -/
private def encodeAt (recs : Array (Nat × Nat × Nat)) (s : Nat) : ByteArray × Nat := Id.run do
  let r := recs.size
  let cap := min ((4 + 2 * r) * 2 ^ s) (2 ^ 40 - 1)
  let hb := min (clog2 (2 * cap)) 40
  let cb := min (clog2 cap) 40
  let (tcap, kcap) := (cap, cap)
  let need := 16 + 4 * cap + 2 ^ hb + 3 * 2 ^ cb + tcap + 3 * kcap + r
  let mut out := ByteArray.empty
  for w in [r, cap, hb, tcap, cb, kcap] do out := pushWord out w
  for (t, a, b) in recs do
    out := pushWord (pushWord (pushWord out t) a) b
  return (out, 8 * need)

/-- The `SizedBytes` literal the attestation hook states for a buffer. -/
private def sizedLit (b : ByteArray) : Expr :=
  mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit b.size) (mkRawNatLit (encodeByteArray b))

/-- Fill the theorem `thm` with the arguments `gs`; a `none` is an equation hypothesis closed by
`Eq.refl`. With `check`, the kernel first checks each such equation (both sides reduce to the
same value), for precise error messages. -/
private def fillThm (thm : Expr) (gs : Array (Option Expr)) (msgs : Array String)
    (check : Bool) : MetaM Expr := do
  let mut ty ← inferType thm
  let mut args : Array Expr := #[]
  let mut k := 0
  for g in gs do
    let .forallE _ dom _ _ ← whnfR ty | throwError "regex_c0: unexpected theorem shape"
    let a ← match g with
      | some a => pure a
      | none =>
        let some (_, lhs, rhs) := dom.eq? | throwError "regex_c0: unexpected theorem shape"
        if check then
          unless Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs matches .ok true do
            throwError "regex_c0: {msgs.getD k "a kernel check failed"}"
        k := k + 1
        mkEqRefl lhs
    args := args.push a
    ty := ty.bindingBody!.instantiate1 a
  return mkAppN thm args

/-- The proof term from `rx_lang` / `rx_not_lang` (or their `_str` forms for `s.toList` with a
string `s` built from literals, see `strLit?`) after the run. -/
private def decodeArgs (neg : Bool) (W : Nat) (re str : ByteArray) (rc : Nat) (hPost rE wE : Expr)
    (check := true) : MetaM Expr := do
  let (A, B) := (sizedLit re, sizedLit str)
  let rcE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit rc)
  let pre : Array (Option Expr) := #[mkNatLit W, A, B, rcE, hPost, none, none, none, rE,
    none, none, none]
  let msgs := #["unexpected return code", "the regex buffer length is not a multiple of 8",
    "the string buffer length is not a multiple of 8", "a range bound does not fit in a word",
    "the record count of the regex buffer is not that of the goal's regex",
    "the regex buffer does not hold the encoding of the goal's regex"]
  -- For `s.toList` with a string `s` built from literals, avoid UTF-8 decoding in the kernel:
  -- state the characters `L` of `s` and let the kernel check `String.ofList L = s` (it expands a
  -- literal `s` to exactly that term).
  match (← instantiateMVars wE).getAppFnArgs with
  | (``String.toList, #[sE]) =>
    if let some sv ← strLit? sE then
      let L ← mkListLit (mkConst ``Char)
        (sv.toList.map fun c => mkApp (mkConst ``Char.ofNat) (mkRawNatLit c.toNat))
      return ← fillThm (mkConst (if neg then ``rx_not_lang_str else ``rx_lang_str))
        (pre ++ #[some sE, some L, none, none])
        (msgs ++ #["the characters do not form the goal's string",
          "the string buffer does not hold the goal's string"]) check
  | _ => pure ()
  fillThm (mkConst (if neg then ``rx_not_lang else ``rx_lang)) (pre ++ #[some wE, none])
    (msgs ++ #["the string buffer does not hold the goal's string"]) check

/-- Parse the goal: `(negated?, r, w)`. -/
private def parseGoal (ty : Expr) : MetaM (Bool × Expr × Expr) := do
  let (neg, lang) := match ty.getAppFnArgs with
    | (``Not, #[p]) => (true, p)
    | _ => (false, ty)
  let (``RE.lang, #[rE, wE]) := lang.getAppFnArgs
    | throwError "regex_c0: the goal is not `r.lang w` or `¬ r.lang w`"
  return (neg, rE, wE)

/-- Encode the goal's regex and string. Returns the records of the regex and the string buffer. -/
private def encodeGoal (rE wE : Expr) : MetaM (Array (Nat × Nat × Nat) × ByteArray) := do
  let (_, recs) ← (encRE rE).run #[]
  let codes ← codesOf wE
  let mut str := ByteArray.empty
  for c in codes do
    unless c < 2 ^ 64 do throwError "regex_c0: code point too large"
    str := pushWord str c
  return (recs, str)

/-- The regex buffer and scratch size at scale `s`, failing if the checker would need too much
memory. -/
private def encodeChecked (recs : Array (Nat × Nat × Nat)) (s : Nat) :
    MetaM (ByteArray × Nat) := do
  let (re, W) := encodeAt recs s
  let maxBytes := regex_c0.maxScratchBytes.get (← getOptions)
  unless W ≤ maxBytes do
    throwError "regex_c0: derivatives exceed {maxBytes} bytes (increase regex_c0.maxScratchBytes)"
  unless W ≤ 2 ^ 39 do throwError "regex_c0: the checker needs too much memory"
  return (re, W)

/-- Probe (unattested) from scale `s` upwards until the checker has room (return code not `3`).
Returns the regex buffer and the scratch size of the first such scale. -/
private partial def probeFrom (recs : Array (Nat × Nat × Nat)) (str : ByteArray) (s : Nat) :
    MetaM (ByteArray × Nat) := do
  let (re, W) ← encodeChecked recs s
  let res ← LeanQbe.Attest.probeExec (mkApp (mkConst ``rxProc) (mkNatLit W)) #[re, str]
  if res.rc != 3 then return (re, W) else probeFrom recs str (s + 1)

/-- The tactic, under the execution policy of `cfg`. Not user syntax for other policies: the
regression check in `RegexC0Demo` calls it with `ExecPolicy.kernelOnly` through `run_tac`.

In the common case this is one (attested) run, at the estimated scratch size (scale `0`). Only
if the checker runs out of room (return code `3`) does it probe (unattested) for a larger size,
then run once more, attested, at that size. -/
public def regexC0 (cfg : ExecConfig) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let (neg, rE, wE) ← parseGoal ty
  let (recs, str) ← encodeGoal rE wE
  let expect : UInt64 := if neg then 0 else 1
  let (re0, W0) ← encodeChecked recs 0
  -- Kernel-check the encoding once, for precise error messages (the checked equations do not
  -- depend on `W` or the header sizing words).
  let _ ← decodeArgs neg W0 re0 str expect.toNat (mkConst ``True.intro) rE wE
  let run (re : ByteArray) (W : Nat) : MetaM (ExecResult × Expr) :=
    LeanQbe.Attest.runExec (mkApp (mkConst ``rxProc) (mkNatLit W)) #[re, str] cfg
  let (res, hPost) ← run re0 W0
  let (re, W, res, hPost) ← if res.rc != 3 then pure (re0, W0, res, hPost) else
    let (re, W) ← probeFrom recs str 1
    let (res, hPost) ← run re W
    pure (re, W, res, hPost)
  if res.rc == 2 then throwError "regex_c0: the checker rejected the input (return code 2)"
  if res.rc == 3 then
    throwError "regex_c0: the checker ran out of scratch space or fuel (return code 3)"
  unless res.rc == expect do
    throwError "regex_c0: the checker says the goal is false (return code {res.rc})"
  let proof ← decodeArgs neg W re str expect.toNat hPost rE wE (check := false)
  match Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType proof) ty with
  | .ok true => closeMainGoal `regex_c0 proof
  | _ => throwError "regex_c0: the proof does not have the goal's type"

end

public section

/-- Prove `r.lang w` or `¬ r.lang w` by running the verified C0 checker with the default
execution policy (native code or the compiled interpreter); the run is recorded as an
observation axiom. -/
syntax "regex_c0!" : tactic

end

elab_rules : tactic
  | `(tactic| regex_c0!) => regexC0 {}

end RegexC0.Tactic
