module

public import LeanQbe.T.MainLemmas
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainFlat
public import LeanQbe.T.MainHints
public import LeanQbe.T.Spill

/-!
# Architecture-Generic Certificate & Linker Test Harness (`Common.CertHarness`)

Target-generic and pure-`Isa` helpers for invoking compiler passes, checking link invariants,
counting directives, checking `MainFlat` parity, and gathering `Spill.hints` across
dual-architecture test suites without importing either `Kraken.X64` or `Kraken.AArch64`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.CertHarness

open LeanQbe.T

/-- Compute hints for a function list under pure `isa` and legal rules `lt`. -/
@[expose, reducible] def hintsOfIsa (isa : Isa) (lt : LegalTarget) (fs : List Fn) :
    List isa.Hints :=
  fs.map (Fn.computeHints isa lt)

/-- Pure-`Isa` verified compilation check with explicit `hs` hints (`0` `Target` meta deps). -/
@[expose, reducible] def chkIsaWithHints (isa : Isa) (progSmall : List isa.Directive → Bool)
    (lt : LegalTarget) (fs : List Fn) (hs : List isa.Hints)
    (exs : List (SigEntry × Nat) := []) (maxBound : Nat := 2048)
    (exits : List Sym := []) (nX : Nat := 0) : Bool :=
  checkCompileResult isa.frame.label progSmall
    (compileModule isa lt isa.frame.raBytes exs exits nX fs hs)
    (fs.map Fn.name) exits maxBound

/-- Pure-`Isa` verified compilation check using default `hintsOfIsa`. -/
@[expose, reducible] def chkIsa (isa : Isa) (progSmall : List isa.Directive → Bool)
    (lt : LegalTarget) (fs : List Fn) (exs : List (SigEntry × Nat) := [])
    (maxBound : Nat := 2048) (exits : List Sym := []) (nX : Nat := 0) : Bool :=
  chkIsaWithHints isa progSmall lt fs (hintsOfIsa isa lt fs) exs maxBound exits nX

/-- Emitted directive list under pure `isa` with explicit `hs` hints. -/
@[expose, reducible] def codeOfIsaWithHints (isa : Isa) (lt : LegalTarget) (fs : List Fn)
    (hs : List isa.Hints) (exs : List (SigEntry × Nat) := [])
    (exits : List Sym := []) (nX : Nat := 0) : List isa.Directive :=
  extractCode (compileModule isa lt isa.frame.raBytes exs exits nX fs hs)

/-- Emitted directive list under pure `isa` using default `hintsOfIsa`. -/
@[expose, reducible] def codeOfIsa (isa : Isa) (lt : LegalTarget) (fs : List Fn)
    (exs : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0) :
    List isa.Directive :=
  codeOfIsaWithHints isa lt fs (hintsOfIsa isa lt fs) exs exits nX

/-- Compute hints for a function list under target `T` and legal rules `lt`. -/
@[expose, reducible] def hintsOf (T : Target) (lt : LegalTarget) (fs : List Fn) :
    List T.toIsa.Hints :=
  hintsOfIsa T.toIsa lt fs

/-- End-to-end verified compilation check (lowering, labels, stack bounds). -/
@[expose, reducible] def chk (T : Target) (L : TargetLayout T) (lt : LegalTarget) (fs : List Fn)
    (exs : List (SigEntry × Nat) := []) (maxBound : Nat := 2048)
    (exits : List Sym := []) (nX : Nat := 0) : Bool :=
  checkCompile T L lt exs exits nX fs (hintsOf T lt fs) maxBound

/-- Emitted directive list of a module under target `T` (empty on compile error). -/
@[expose, reducible] def codeOf (T : Target) (lt : LegalTarget) (fs : List Fn)
    (exs : List (SigEntry × Nat) := []) (exits : List Sym := []) (nX : Nat := 0) :
    List T.toIsa.Directive :=
  extractCode (compileModule T.toIsa lt T.frame.raBytes exs exits nX fs (hintsOf T lt fs))

/-- Count directives (or elements) matching predicate `p`. -/
@[expose] def countDirs {α : Type} (p : α → Bool) (ds : List α) : Nat :=
  (ds.filter p).length

/-- Reify a PHOAS `Fn` into a first-order `TFlatFn`. -/
@[expose] def toTFlatFn (f : Fn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, reifyFunc f.body⟩

/-- Check `compileFlatFn` == `compileFn` parity under pure `isa` and `lt`. -/
@[expose] def flatParityCheckIsa (isa : Isa) [BEq isa.Directive] (lt : LegalTarget)
    (f : Fn) : Bool :=
  let tf := toTFlatFn f
  let h := Fn.computeHints isa lt tf.toFn
  let hOrig := Fn.computeHints isa lt f
  if !tf.wfCheck then false
  else
    match compileFlatFn isa lt h tf, compileFn isa lt h tf.toFn,
        compileFlatFn isa lt hOrig tf, compileFn isa lt hOrig f with
    | .ok fc, .ok xc, .ok fc0, .ok xc0 => fc == xc && fc0 == xc0
    | _, _, _, _ => false

/-- Compute `Spill.hints` (no mid-end) for `f` under explicit `cfg`. -/
@[expose, reducible] def hintsOfCfgIsa (isa : Isa) (cfg : Spill.Cfg) (f : Fn) : isa.Hints :=
  Spill.hints isa f (cfg := cfg)

/-- Lower `f` directly via `Rega.lowerFn` under `Spill.Cfg` `cfg` (`none` on lowering rejection). -/
@[expose] def lowerCfgIsa? (isa : Isa) (cfg : Spill.Cfg) (f : Fn) : Option (List isa.Directive) :=
  match Rega.lowerFn isa (hintsOfCfgIsa isa cfg f) f.ext f with
  | .ok c => some c
  | .error _ => none

/-- Check that `All` chunks in a `LinkedCert` satisfy target layout and linker hygiene. -/
@[expose, reducible] def checkLinksOk {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    {C : Rega.LabelClean T.toIsa} {m : Module} {b : Nat}
    (cert : LinkedCert T L lt C m [] [] 0 b) : Bool :=
  checkLinkList L [] cert.chunks

end LeanQbeTest.T.Common.CertHarness
