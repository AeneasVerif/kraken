module

/-!
# Arch-Free WP-Gated Observation Axiom Spec Foundation (`LeanQbe.T.Native.Spec`)

Pure, OS-neutral, architecture-free specification layer (`0` `@[extern]`, `0` custom axioms,
`<= std3`) decoupling verified native code blobs and their WP-gated observation semantics from
any OS loader (`LeanQbe.Native`) or executable format (ELF/Mach-O):

- `NativeArch`: target CPU architecture (`.x86_64 | .aarch64`).
- `NativeArg` / `ScratchSpec` / `NativeAbi`: 6-register C ABI argument descriptors separating
  read-only input byte slices (`.ptr` / `.len` indexing `NativeInputs`) from zero-initialized
  mutable scratch buffers (`.scratchPtr` / `.scratchLen` indexing `ScratchSpec`, matching
  `LeanQbe.Native.Buf.zeros`) so large workspace arenas are never serialized into observation
  axioms.
- `CodeImage`: OS-neutral, position-independent executable machine-code bytes and
  named entry-point byte offsets.
- `NativeDom`: decidable input-domain guard (`NativeInputs → Bool`) required by `CodeImage.Spec`
  and `CodeImage.post_of_returns` to rule out per-input `False`-equivalence on out-of-domain
  inputs.
- `NativeSem`: architecture target semantics interface combining an explicit (possibly
  nondeterministic) operational relation `mayReturn` with a domain-gated weakest precondition
  `wp` satisfying monotonicity (`wp_mono`), operational soundness (`wp_sound`), and per-input
  totality on domain-valid inputs (`wp_total`).
- `CodeImage.Spec` / `CodeImage.Returns` / `CodeImage.post_of_returns`: `Returns` is defined
  directly as `sem.mayReturn` (NOT impredicatively as `∀ Q, Spec Q → Q`). Every `domOk`-valid
  input satisfies `domOk_consistent` (`¬ Spec ... (fun ins' _ => ins' ≠ ins)`), preventing any
  observation minted on a `domOk`-admitted input from proving `False`, while remaining 100%
  compatible with nondeterministic executions admitting multiple distinct return values.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.Native

/-! ## 1. OS-Neutral Architecture, ABI, Scratch Buffers, and Code Image Types -/

set_option genInjectivity false in
/-- Target CPU architecture for an OS-neutral native code blob. -/
public inductive NativeArch where
  | x86_64
  | aarch64

set_option genInjectivity false in
/-- Register argument descriptor for the 6-argument C ABI (`a0..a5`).
- `.imm v`: 64-bit immediate value passed directly in the register.
- `.ptr buf` / `.len buf`: pointer to / byte length of read-only input slice `buf` in
  `NativeInputs`.
- `.scratchPtr buf` / `.scratchLen buf`: pointer to / byte length of zero-initialized mutable
  scratch buffer `buf` in `NativeAbi.scratch` (matching `LeanQbe.Native.Buf.zeros`). -/
public inductive NativeArg where
  | imm (v : UInt64)
  | ptr (buf : Nat)
  | len (buf : Nat)
  | scratchPtr (buf : Nat)
  | scratchLen (buf : Nat)

/-- Byte sizes of zero-initialized mutable scratch buffers (`Buf.zeros`), allocated fresh per
native invocation and deliberately excluded from `NativeInputs` so large workspace arenas are
never serialized into observation-axiom terms. -/
public abbrev ScratchSpec := Array Nat

set_option genInjectivity false in
/-- Calling convention descriptor: up to six register arguments (`args`), zero-initialized
mutable scratch buffer sizes (`scratch`), and output slices `(scratchIdx, byteLen)` to read
back from the final scratch buffers (`outs`). -/
public structure NativeAbi where
  args : Array NativeArg
  scratch : ScratchSpec := #[]
  outs : Array (Nat × Nat) := #[]

/-- Construct a `NativeAbi` from register arguments, optional mutable scratch buffer sizes, and
optional `(scratchIdx, byteLen)` output slices to read back. -/
@[expose] public def NativeAbi.ofArgs (args : Array NativeArg) (scratch : ScratchSpec := #[])
    (outs : Array (Nat × Nat) := #[]) : NativeAbi :=
  { args, scratch, outs }

/-- Exact read-only input byte slices passed to a native invocation (excluding mutable scratch). -/
public abbrev NativeInputs := Array (List UInt8)

/-- Exact read-back output byte slices from mutable scratch buffers (`abi.outs`). -/
public abbrev NativeOutputs := Array (List UInt8)

/-- Observation of one native invocation: the 64-bit return register (`rax`/`x0`) and the
requested output byte slices read back from mutable scratch buffers (`abi.outs`). -/
public structure NativeObs where
  rc : BitVec 64
  outs : NativeOutputs := #[]

/-- Decidable input-domain guard (`domOk ins = true`) restricting both `CodeImage.Spec` and
observation-axiom elimination to inputs guaranteed to admit a safe conforming run. -/
public abbrev NativeDom := NativeInputs → Bool

/-- Postcondition relating read-only input slices to the observed return register and output
buffer slices. -/
public abbrev NativePost := NativeInputs → NativeObs → Prop

set_option genInjectivity false in
/-- OS-neutral executable code image: target architecture, position-independent machine-code
bytes, and named entry-point byte offsets (`(name, offset)`). -/
public structure CodeImage where
  arch : NativeArch
  text : ByteArray
  entries : List (String × Nat) := []

@[inline] private def decEqField {γ α : Type} [DecidableEq α] (p : γ → α) {a b : γ}
    (k : p a = p b → Decidable (a = b)) : Decidable (a = b) :=
  if h : p a = p b then k h else isFalse fun hab => h (congrArg p hab)

public instance : Inhabited NativeArch := ⟨.x86_64⟩
public instance : Inhabited NativeArg := ⟨.imm 0⟩
public instance : Inhabited NativeAbi := ⟨⟨#[], #[], #[]⟩⟩
public instance : Inhabited NativeObs := ⟨⟨0#64, #[]⟩⟩
public instance : Inhabited CodeImage := ⟨⟨.x86_64, ByteArray.empty, []⟩⟩

@[expose] public def NativeArch.beq (a b : NativeArch) : Bool :=
  NativeArch.casesOn a (NativeArch.casesOn b true false) (NativeArch.casesOn b false true)

public instance : BEq NativeArch := ⟨NativeArch.beq⟩

public def NativeArch.decEq (a b : NativeArch) : Decidable (a = b) :=
  NativeArch.casesOn a
    (NativeArch.casesOn b (isTrue rfl) (isFalse fun h => NativeArch.noConfusion h))
    (NativeArch.casesOn b (isFalse fun h => NativeArch.noConfusion h) (isTrue rfl))

public instance : DecidableEq NativeArch := NativeArch.decEq

public def NativeArch.reprPrec (a : NativeArch) (_ : Nat) : Std.Format :=
  .text (NativeArch.casesOn a "NativeArch.x86_64" "NativeArch.aarch64")

public instance : Repr NativeArch := ⟨NativeArch.reprPrec⟩

public def NativeArg.beq (a b : NativeArg) : Bool :=
  NativeArg.casesOn a
    (fun v => NativeArg.casesOn b (fun v' => v == v') (fun _ => false) (fun _ => false)
      (fun _ => false) (fun _ => false))
    (fun i => NativeArg.casesOn b (fun _ => false) (fun i' => i == i') (fun _ => false)
      (fun _ => false) (fun _ => false))
    (fun i => NativeArg.casesOn b (fun _ => false) (fun _ => false) (fun i' => i == i')
      (fun _ => false) (fun _ => false))
    (fun i => NativeArg.casesOn b (fun _ => false) (fun _ => false) (fun _ => false)
      (fun i' => i == i') (fun _ => false))
    (fun i => NativeArg.casesOn b (fun _ => false) (fun _ => false) (fun _ => false)
      (fun _ => false) (fun i' => i == i'))

public instance : BEq NativeArg := ⟨NativeArg.beq⟩

public def NativeArg.decEq (a b : NativeArg) : Decidable (a = b) :=
  NativeArg.casesOn a
    (fun v => NativeArg.casesOn b
      (fun v' => if h : v = v' then isTrue (h ▸ rfl)
        else isFalse fun hab => h (NativeArg.noConfusion hab id))
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h))
    (fun i => NativeArg.casesOn b
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun i' => if h : i = i' then isTrue (h ▸ rfl)
        else isFalse fun hab => h (NativeArg.noConfusion hab id))
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h))
    (fun i => NativeArg.casesOn b
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun i' => if h : i = i' then isTrue (h ▸ rfl)
        else isFalse fun hab => h (NativeArg.noConfusion hab id))
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h))
    (fun i => NativeArg.casesOn b
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun i' => if h : i = i' then isTrue (h ▸ rfl)
        else isFalse fun hab => h (NativeArg.noConfusion hab id))
      (fun _ => isFalse fun h => NativeArg.noConfusion h))
    (fun i => NativeArg.casesOn b
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun _ => isFalse fun h => NativeArg.noConfusion h)
      (fun i' => if h : i = i' then isTrue (h ▸ rfl)
        else isFalse fun hab => h (NativeArg.noConfusion hab id)))

public instance : DecidableEq NativeArg := NativeArg.decEq

public def NativeArg.reprPrec (a : NativeArg) (_ : Nat) : Std.Format :=
  .text (NativeArg.casesOn a
    (fun v => "NativeArg.imm " ++ toString v)
    (fun i => "NativeArg.ptr " ++ toString i)
    (fun i => "NativeArg.len " ++ toString i)
    (fun i => "NativeArg.scratchPtr " ++ toString i)
    (fun i => "NativeArg.scratchLen " ++ toString i))

public instance : Repr NativeArg := ⟨NativeArg.reprPrec⟩

public def NativeAbi.beq (a b : NativeAbi) : Bool :=
  a.args == b.args && a.scratch == b.scratch && a.outs == b.outs

public instance : BEq NativeAbi := ⟨NativeAbi.beq⟩

public def NativeAbi.decEq (a b : NativeAbi) : Decidable (a = b) :=
  NativeAbi.casesOn a fun a1 a2 a3 => NativeAbi.casesOn b fun b1 b2 b3 =>
    decEqField NativeAbi.args fun (h1 : a1 = b1) =>
    decEqField NativeAbi.scratch fun (h2 : a2 = b2) =>
    decEqField NativeAbi.outs fun (h3 : a3 = b3) => isTrue (h1 ▸ h2 ▸ h3 ▸ rfl)

public instance : DecidableEq NativeAbi := NativeAbi.decEq

public def NativeAbi.reprPrec (a : NativeAbi) (_ : Nat) : Std.Format :=
  .text ("NativeAbi(args=" ++ toString a.args.size ++
    ",scratch=" ++ toString a.scratch.size ++ ",outs=" ++ toString a.outs.size ++ ")")

public instance : Repr NativeAbi := ⟨NativeAbi.reprPrec⟩

public def NativeObs.beq (a b : NativeObs) : Bool :=
  a.rc == b.rc && a.outs == b.outs

public instance : BEq NativeObs := ⟨NativeObs.beq⟩

public def NativeObs.decEq (a b : NativeObs) : Decidable (a = b) :=
  NativeObs.casesOn a fun a1 a2 => NativeObs.casesOn b fun b1 b2 =>
    decEqField NativeObs.rc fun (h1 : a1 = b1) =>
    decEqField NativeObs.outs fun (h2 : a2 = b2) => isTrue (h1 ▸ h2 ▸ rfl)

public instance : DecidableEq NativeObs := NativeObs.decEq

public def NativeObs.reprPrec (o : NativeObs) (_ : Nat) : Std.Format :=
  .text ("NativeObs(rc=" ++ toString o.rc ++
    ",outs=" ++ toString o.outs.size ++ ")")

public instance : Repr NativeObs := ⟨NativeObs.reprPrec⟩

public def CodeImage.beq (a b : CodeImage) : Bool :=
  a.arch == b.arch && a.text == b.text && a.entries == b.entries

public instance : BEq CodeImage := ⟨CodeImage.beq⟩

/-- Look up the byte offset of exported entry symbol `name` in `img.text`. -/
@[expose] public def CodeImage.entry? (img : CodeImage) (name : String) : Option Nat :=
  (img.entries.find? (·.1 == name)).map (·.2)

/-- Decidable check that `entry` resolves to an in-bounds byte offset in `img.text`. -/
@[expose] public def CodeImage.hasValidEntry (img : CodeImage) (entry : String) : Bool :=
  Option.casesOn (img.entry? entry) false fun off => decide (off < img.text.size)

/-- Decidable check that every `(j, len)` output descriptor in `abi.outs` names an in-bounds
scratch buffer `j < abi.scratch.size` with `len ≤ abi.scratch[j]`. -/
@[expose] public def NativeAbi.outsWellFormed (abi : NativeAbi) : Bool :=
  abi.outs.toList.all fun p =>
    Option.casesOn abi.scratch[p.1]? false fun cap => decide (p.2 ≤ cap)

@[simp] public theorem NativeAbi.outsWellFormed_empty (args : Array NativeArg)
    (scratch : ScratchSpec) : (NativeAbi.ofArgs args scratch #[]).outsWellFormed = true := rfl

public theorem NativeAbi.outsWellFormed_bound {abi : NativeAbi}
    (h : abi.outsWellFormed = true) {k : Nat} (hk : k < abi.outs.size) :
    ∃ hj : abi.outs[k].1 < abi.scratch.size, abi.outs[k].2 ≤ abi.scratch[abi.outs[k].1] := by
  have hall := List.all_eq_true.mp h abi.outs[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk))
  cases hget : abi.scratch[abi.outs[k].1]? with
  | none => rw [hget] at hall; cases hall
  | some cap =>
    rw [hget] at hall
    rcases Array.getElem?_eq_some_iff.mp hget with ⟨hj, hcap⟩
    subst hcap
    exact ⟨hj, of_decide_eq_true hall⟩

/-- Decidable check that `abi` uses at most 6 register arguments, every `.scratchPtr` /
`.scratchLen` references a valid scratch buffer `< abi.scratch.size`, and every output slice
in `abi.outs` is in bounds of its scratch buffer. -/
@[expose] public def NativeAbi.scratchWellFormed (abi : NativeAbi) : Bool :=
  decide (abi.args.size ≤ 6) &&
    (abi.args.toList.all (fun a => NativeArg.casesOn a
      (fun _ => true) (fun _ => true) (fun _ => true)
      (fun j => decide (j < abi.scratch.size))
      (fun j => decide (j < abi.scratch.size))) &&
    abi.outsWellFormed)

/-- Decidable check that `abi` uses at most 6 register arguments, every `.ptr` / `.len`
references an input buffer `< numInputs`, every `.scratchPtr` / `.scratchLen` references
a mutable scratch buffer `< abi.scratch.size`, and every output slice in `abi.outs` is in
bounds of its scratch buffer. -/
@[expose] public def NativeAbi.wellFormed (abi : NativeAbi) (numInputs : Nat) : Bool :=
  decide (abi.args.size ≤ 6) &&
    (abi.args.toList.all (fun a => NativeArg.casesOn a
      (fun _ => true)
      (fun i => decide (i < numInputs))
      (fun i => decide (i < numInputs))
      (fun j => decide (j < abi.scratch.size))
      (fun j => decide (j < abi.scratch.size))) &&
    abi.outsWellFormed)

/-- Combine the structural ABI buffer-count guard `abi.wellFormed ins.size` with an additional
decidable input-domain predicate `extra`. -/
@[expose] public def NativeAbi.guardDom (abi : NativeAbi) (extra : NativeDom) : NativeDom :=
  fun ins => abi.wellFormed ins.size && extra ins

/-! ## 2. Target Semantics (`NativeSem`) & Domain-Gated Observation Foundation -/

set_option genInjectivity false in
/-- Architecture target semantics pairing a (possibly nondeterministic) operational execution
relation `mayReturn` with a domain-gated weakest precondition `wp`.

An architecture instantiation (e.g., x86-64/AArch64 `Kraken` + `JitExecSpec` in P2–P4) proves:
- `wp_mono`: monotonicity of `wp` in postcondition `Q` on `domOk`-valid inputs.
- `wp_sound`: every conforming operational run in `mayReturn` on a `domOk`-valid input satisfies
  the proved postcondition `Q`.
- `wp_total`: every `domOk`-valid input admits at least one conforming operational run in
  `mayReturn`, closing the per-input `False`-equivalence hazard without requiring determinism. -/
public structure NativeSem where
  /-- Target CPU architecture modeled by this semantics. -/
  arch : NativeArch
  /-- Operational execution relation: `mayReturn img entry abi ins obs` holds when a conforming
  run of `(img, entry, abi)` on read-only inputs `ins` (with zero-initialized mutable scratch
  buffers `abi.scratch`) may terminate with return register `obs.rc` (`rax`/`x0`) and read-back
  output scratch slices `obs.outs` (`abi.outs`).
  Relational: nondeterministic runs may admit multiple distinct `obs` values for the same `ins`. -/
  mayReturn : CodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop
  /-- Domain-gated weakest precondition: for every input `ins` with `domOk ins = true`,
  `(img, entry, abi)` is memory- and ABI-safe, has at least one conforming run (`wp_total`),
  and every conforming run produces `obs` satisfying `Q ins obs` (`wp_sound`). -/
  wp : CodeImage → String → NativeAbi → NativeDom → NativePost → Prop
  /-- Postcondition monotonicity of `wp` on domain-valid inputs. -/
  wp_mono : ∀ {img entry abi domOk P Q},
    (∀ ins obs, domOk ins = true → P ins obs → Q ins obs) →
    wp img entry abi domOk P → wp img entry abi domOk Q
  /-- Soundness of `wp` with respect to `mayReturn` on domain-valid inputs. -/
  wp_sound : ∀ {img entry abi domOk Q ins obs},
    wp img entry abi domOk Q → domOk ins = true → mayReturn img entry abi ins obs → Q ins obs
  /-- Per-input totality on domain-valid inputs: every `ins` admitted by `domOk` admits at
  least one conforming operational run in `mayReturn`. -/
  wp_total : ∀ {img entry abi domOk Q ins},
    wp img entry abi domOk Q → domOk ins = true → ∃ obs, mayReturn img entry abi ins obs

/-- Canonical `NativeSem` induced by a safety predicate `safe` and a (possibly nondeterministic)
operational execution relation `exec img entry abi ins obs`.

Proving `wp img entry abi domOk Q` requires safety, per-input totality on `domOk`
(`∀ ins, domOk ins = true → ∃ obs, exec img entry abi ins obs`), and postcondition soundness on
`domOk` (`∀ ins obs, domOk ins = true → exec img entry abi ins obs → Q ins obs`). -/
@[expose] public def NativeSem.ofExec (arch : NativeArch)
    (safe : CodeImage → String → NativeAbi → NativeDom → Prop)
    (exec : CodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop) : NativeSem where
  arch := arch
  mayReturn := exec
  wp := fun img entry abi domOk Q =>
    safe img entry abi domOk ∧
    (∀ ins, domOk ins = true → ∃ obs, exec img entry abi ins obs) ∧
    (∀ ins obs, domOk ins = true → exec img entry abi ins obs → Q ins obs)
  wp_mono := fun himpl h =>
    ⟨h.1, h.2.1, fun ins obs hdom hx => himpl ins obs hdom (h.2.2 ins obs hdom hx)⟩
  wp_sound := fun h hdom hx => h.2.2 _ _ hdom hx
  wp_total := fun h hdom => h.2.1 _ hdom

/-- Structural well-formedness of `(img, entry, abi)` against target semantics `sem`:
matching architecture, in-bounds entry offset, at most 6 register arguments, and in-bounds
scratch and output buffer references. -/
@[expose] public def CodeImage.WellFormed (img : CodeImage) (sem : NativeSem)
    (entry : String) (abi : NativeAbi) : Prop :=
  img.arch = sem.arch ∧
  (∃ off, img.entry? entry = some off ∧ off < img.text.size) ∧
  abi.scratchWellFormed = true

/-- Domain-gated WP specification: `(img, entry, abi)` is structurally well-formed for `sem`,
every input admitted by `domOk` satisfies `abi.wellFormed ins.size = true`, and
`sem.wp img entry abi domOk Q` holds (establishing safety, per-input totality on `domOk`, and
postcondition `Q` on every conforming run for every `domOk`-valid input). -/
@[expose] public def CodeImage.Spec (img : CodeImage) (sem : NativeSem)
    (domOk : NativeDom) (entry : String) (abi : NativeAbi) (Q : NativePost) : Prop :=
  img.WellFormed sem entry abi ∧
  (∀ ins, domOk ins = true → abi.wellFormed ins.size = true) ∧
  sem.wp img entry abi domOk Q

/-- Operational observation predicate: `obs` is an observation (`rc` and `outs`) that a
conforming native run of `(img, entry, abi)` on read-only inputs `ins` (with zero-initialized
mutable scratch buffers `abi.scratch`) may produce under `sem`.

Defined directly from the operational relation `sem.mayReturn` rather than impredicatively as
`∀ Q, Spec Q → Q`: immune to per-input `False`-equivalence on `domOk`-valid inputs and natively
compatible with nondeterministic executions. -/
@[expose] public def CodeImage.Returns (img : CodeImage) (sem : NativeSem)
    (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) : Prop :=
  sem.mayReturn img entry abi ins obs

/-! ## 3. Core Foundational Theorems (`<= std3`) -/

/-- `CodeImage.Returns` is definitionally the operational `sem.mayReturn` relation. -/
public theorem CodeImage.Returns_iff_mayReturn
    (img : CodeImage) (sem : NativeSem) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) :
    img.Returns sem entry abi ins obs ↔ sem.mayReturn img entry abi ins obs :=
  Iff.rfl

/-- Fundamental domain-gated WP soundness bridge: given a kernel-checked WP proof
`h : img.Spec sem domOk entry abi Q`, a domain-validity proof `hdom : domOk ins = true`, and
an operational observation `r : img.Returns sem entry abi ins obs`, derive `Q ins obs` in the
kernel. Because `hdom` is required, out-of-domain inputs can never enter this rule, and because
`mayReturn` is relational, this learns only `Q ins obs` (never uniqueness of `obs`). -/
public theorem CodeImage.post_of_returns
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi}
    {Q : NativePost} {ins : NativeInputs} {obs : NativeObs}
    (h : img.Spec sem domOk entry abi Q)
    (hdom : domOk ins = true)
    (r : img.Returns sem entry abi ins obs) : Q ins obs :=
  sem.wp_sound h.2.2 hdom r

/-- Per-input adequacy / totality: every `domOk`-valid input of a `Spec`-verified procedure
admits at least one conforming operational observation `obs` satisfying `Q ins obs`. -/
public theorem CodeImage.exists_returns_of_spec
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {Q : NativePost} {ins : NativeInputs}
    (h : img.Spec sem domOk entry abi Q)
    (hdom : domOk ins = true) :
    ∃ obs, img.Returns sem entry abi ins obs ∧ Q ins obs :=
  let ⟨obs, hmay⟩ := sem.wp_total h.2.2 hdom
  ⟨obs, hmay, sem.wp_sound h.2.2 hdom hmay⟩

/-- Per-input consistency (closes the `False`-equivalence hazard): for any input `ins` admitted
by `domOk`, `Spec ... (fun ins' _ => ins' ≠ ins)` is UNPROVABLE, so minting an observation on
any `domOk`-valid input can never derive `False` via a vacuous input-exclusion postcondition. -/
public theorem CodeImage.domOk_consistent
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs}
    (hdom : domOk ins = true) :
    ¬ img.Spec sem domOk entry abi (fun ins' _ => ins' ≠ ins) := fun hbad =>
  let ⟨_, hmay⟩ := sem.wp_total hbad.2.2 hdom
  sem.wp_sound hbad.2.2 hdom hmay rfl

/-- Any `domOk`-valid input rules out a vacuous `Spec ... (fun _ _ => False)` proof. -/
public theorem CodeImage.domOk_not_spec_false
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs}
    (hdom : domOk ins = true) :
    ¬ img.Spec sem domOk entry abi (fun _ _ => False) := fun hfalse =>
  let ⟨_, hmay⟩ := sem.wp_total hfalse.2.2 hdom
  sem.wp_sound hfalse.2.2 hdom hmay

/-- Consistency / non-vacuity from a concrete domain-valid `Returns` observation. -/
public theorem CodeImage.not_spec_false_of_returns
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (hdom : domOk ins = true)
    (r : img.Returns sem entry abi ins obs) :
    ¬ img.Spec sem domOk entry abi (fun _ _ => False) :=
  fun hfalse => CodeImage.post_of_returns hfalse hdom r

/-- Nondeterminism compatibility: two distinct observations `obs₁` and `obs₂` may simultaneously
satisfy `Returns` for the same `domOk`-valid input `ins`, and `post_of_returns` yields
`Q ins obs₁ ∧ Q ins obs₂` without implying uniqueness. -/
public theorem CodeImage.nondet_returns_post
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi}
    {Q : NativePost} {ins : NativeInputs} {obs₁ obs₂ : NativeObs}
    (hspec : img.Spec sem domOk entry abi Q)
    (hdom : domOk ins = true)
    (hret₁ : img.Returns sem entry abi ins obs₁)
    (hret₂ : img.Returns sem entry abi ins obs₂) :
    Q ins obs₁ ∧ Q ins obs₂ :=
  ⟨CodeImage.post_of_returns hspec hdom hret₁, CodeImage.post_of_returns hspec hdom hret₂⟩

/-- Postcondition monotonicity of `CodeImage.Spec` on domain-valid inputs. -/
public theorem CodeImage.Spec.mono
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {P Q : NativePost}
    (himpl : ∀ ins obs, domOk ins = true → P ins obs → Q ins obs)
    (hspec : img.Spec sem domOk entry abi P) :
    img.Spec sem domOk entry abi Q :=
  ⟨hspec.1, hspec.2.1, sem.wp_mono himpl hspec.2.2⟩

/-- Covariant transport of `CodeImage.Spec` along a semantics refinement (e.g., decoder
narrowing `M0DecodeRel → XedDecodeRel`). -/
public theorem CodeImage.Spec.mono_sem
    {img : CodeImage} {sem₁ sem₂ : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {Q : NativePost}
    (harch : sem₁.arch = sem₂.arch)
    (hwp : ∀ P, sem₁.wp img entry abi domOk P → sem₂.wp img entry abi domOk P)
    (hspec : img.Spec sem₁ domOk entry abi Q) :
    img.Spec sem₂ domOk entry abi Q :=
  ⟨⟨hspec.1.1.trans harch, hspec.1.2.1, hspec.1.2.2⟩, hspec.2.1, hwp Q hspec.2.2⟩

/-- Contravariant transport of `CodeImage.Returns` along a semantics inclusion
`sem₂.mayReturn → sem₁.mayReturn`. -/
public theorem CodeImage.Returns.mono_sem
    {img : CodeImage} {sem₁ sem₂ : NativeSem} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (hmay : sem₂.mayReturn img entry abi ins obs → sem₁.mayReturn img entry abi ins obs)
    (hret : img.Returns sem₂ entry abi ins obs) :
    img.Returns sem₁ entry abi ins obs :=
  hmay hret

/-- Model soundness of `CodeImage.Returns`: any operational execution relation `exec` included
in `sem.mayReturn` validates `img.Returns sem entry abi ins obs`. -/
public theorem CodeImage.returns_of_exec
    {img : CodeImage} {sem : NativeSem} {entry : String} {abi : NativeAbi}
    {exec : CodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop}
    (hsub : ∀ ins obs, exec img entry abi ins obs → sem.mayReturn img entry abi ins obs)
    {ins : NativeInputs} {obs : NativeObs}
    (hexec : exec img entry abi ins obs) :
    img.Returns sem entry abi ins obs :=
  hsub ins obs hexec

/-- Corollary for `NativeSem.ofExec`: every concrete `exec` witness yields `Returns`. -/
public theorem NativeSem.returns_of_ofExec
    {arch : NativeArch}
    {safe : CodeImage → String → NativeAbi → NativeDom → Prop}
    {exec : CodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (hexec : exec img entry abi ins obs) :
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins obs :=
  hexec

/-- Nondeterminism consistency for `NativeSem.ofExec`: when a relational `exec` admits two
distinct outputs `obs₁ ≠ obs₂` for the same `domOk`-valid input `ins`, both `Returns` facts
hold simultaneously alongside `Spec` and `Q ins obs₁ ∧ Q ins obs₂`. -/
public theorem NativeSem.ofExec_nondet_consistent
    {arch : NativeArch}
    {safe : CodeImage → String → NativeAbi → NativeDom → Prop}
    {exec : CodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop}
    {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {Q : NativePost} {ins : NativeInputs} {obs₁ obs₂ : NativeObs}
    (hspec : img.Spec (NativeSem.ofExec arch safe exec) domOk entry abi Q)
    (hdom : domOk ins = true)
    (hne : obs₁ ≠ obs₂)
    (h₁ : exec img entry abi ins obs₁)
    (h₂ : exec img entry abi ins obs₂) :
    obs₁ ≠ obs₂ ∧
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins obs₁ ∧
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins obs₂ ∧
    Q ins obs₁ ∧ Q ins obs₂ :=
  ⟨hne, h₁, h₂,
    CodeImage.post_of_returns hspec hdom h₁,
    CodeImage.post_of_returns hspec hdom h₂⟩

/-- On any `domOk`-valid input of a `Spec`-verified `NativeSem.ofExec` semantics, operational
`Returns` coincides with the impredicative WP characterization `∀ Q, Spec ... Q → Q ins obs`,
while avoiding the out-of-domain `False`-equivalence hazard. -/
public theorem NativeSem.returns_iff_forall_spec_ofExec
    {arch : NativeArch}
    {safe : CodeImage → String → NativeAbi → NativeDom → Prop}
    {exec : CodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop}
    {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec (NativeSem.ofExec arch safe exec) domOk entry abi (fun _ _ => True))
    (hdom : domOk ins = true) :
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins obs ↔
      ∀ Q, img.Spec (NativeSem.ofExec arch safe exec) domOk entry abi Q → Q ins obs :=
  ⟨fun hret _ hQ => CodeImage.post_of_returns hQ hdom hret,
   fun hall => hall (exec img entry abi)
     ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, fun _ _ _ hx => hx⟩⟩

public theorem CodeImage.entry?_mem (img : CodeImage) (name : String) (off : Nat)
    (h : img.entry? name = some off) :
    (name, off) ∈ img.entries := by
  cases hf : img.entries.find? (·.1 == name) with
  | none => dsimp only [CodeImage.entry?] at h; rw [hf] at h; cases h
  | some e =>
    dsimp only [CodeImage.entry?] at h
    rw [hf] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hnm : e.1 = name := beq_iff_eq.mp hpred
    have hoff : e.2 = off := Option.some.inj h
    rcases e with ⟨enm, eoff⟩
    cases hnm; cases hoff
    exact hmem

public theorem CodeImage.hasValidEntry_iff (img : CodeImage) (entry : String) :
    img.hasValidEntry entry = true ↔ ∃ off, img.entry? entry = some off ∧ off < img.text.size := by
  dsimp only [CodeImage.hasValidEntry]
  cases h : img.entry? entry with
  | none =>
    exact ⟨fun hf => Bool.noConfusion hf, fun ⟨_, heq, _⟩ => by cases heq⟩
  | some off =>
    exact ⟨fun hd => ⟨off, rfl, of_decide_eq_true hd⟩,
      fun ⟨_, heq, hlt⟩ => decide_eq_true (Option.some.inj heq ▸ hlt)⟩

public theorem NativeAbi.wellFormed_size_le {abi : NativeAbi} {numInputs : Nat}
    (hwf : abi.wellFormed numInputs = true) : abi.args.size ≤ 6 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hwf).1

public theorem NativeAbi.scratchWellFormed_size_le {abi : NativeAbi}
    (hwf : abi.scratchWellFormed = true) : abi.args.size ≤ 6 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hwf).1

public theorem NativeAbi.scratchWellFormed_of_wellFormed {abi : NativeAbi} {numInputs : Nat}
    (hwf : abi.wellFormed numInputs = true) : abi.scratchWellFormed = true := by
  have h1 := Bool.and_eq_true_iff.mp hwf
  have h2 := Bool.and_eq_true_iff.mp h1.2
  have hall := List.all_eq_true.mp h2.1
  refine Bool.and_eq_true_iff.mpr ⟨h1.1, Bool.and_eq_true_iff.mpr ⟨?_, h2.2⟩⟩
  refine List.all_eq_true.mpr fun a ha => ?_
  have harg := hall a ha
  cases a with
  | imm _ | ptr _ | len _ => rfl
  | scratchPtr _ | scratchLen _ => exact harg

public theorem NativeAbi.outsWellFormed_of_scratchWellFormed {abi : NativeAbi}
    (hwf : abi.scratchWellFormed = true) : abi.outsWellFormed = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hwf).2).2

public theorem NativeAbi.wellFormed_of_guardDom {abi : NativeAbi} {extra : NativeDom}
    {ins : NativeInputs} (h : abi.guardDom extra ins = true) :
    abi.wellFormed ins.size = true :=
  (Bool.and_eq_true_iff.mp h).1

public theorem NativeAbi.extra_of_guardDom {abi : NativeAbi} {extra : NativeDom}
    {ins : NativeInputs} (h : abi.guardDom extra ins = true) :
    extra ins = true :=
  (Bool.and_eq_true_iff.mp h).2

end LeanQbe.T.Native
