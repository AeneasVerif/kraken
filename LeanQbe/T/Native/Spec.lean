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
- `CodeBlob` / `CodeImage`: OS-neutral, position-independent executable machine-code bytes and
  named entry-point byte offsets (with offset-`0` `CodeImage.ofBlob` compatibility).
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
- `VerifiedProc`: self-contained procedure descriptor ready for P2–P4's `MetaM` `runAttested`
  observation-axiom hook (which must restrict `sem` to trusted ISA instantiations, verify
  `sound` in the kernel `<= std3` before `mmap`, and check `domOk ins = true` in the kernel
  before minting).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

/-! ## 1. OS-Neutral Architecture, ABI, Scratch Buffers, and Code Image Types -/

/-- Target CPU architecture for an OS-neutral native code blob. -/
public inductive NativeArch where
  | x86_64
  | aarch64
  deriving Repr, BEq, DecidableEq, Inhabited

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
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Byte sizes of zero-initialized mutable scratch buffers (`Buf.zeros`), allocated fresh per
native invocation and deliberately excluded from `NativeInputs` so large workspace arenas are
never serialized into observation-axiom terms. -/
public abbrev ScratchSpec := Array Nat

/-- Calling convention descriptor: up to six register arguments (`args`) plus zero-initialized
mutable scratch buffer sizes (`scratch`). -/
public structure NativeAbi where
  args : Array NativeArg
  scratch : ScratchSpec := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Construct a `NativeAbi` from register arguments and optional mutable scratch buffer sizes. -/
@[expose] public def NativeAbi.ofArgs (args : Array NativeArg) (scratch : ScratchSpec := #[]) :
    NativeAbi :=
  { args, scratch }

/-- Exact read-only input byte slices passed to a native invocation (excluding mutable scratch). -/
public abbrev NativeInputs := Array (List UInt8)

/-- Decidable input-domain guard (`domOk ins = true`) restricting both `CodeImage.Spec` and
observation-axiom elimination to inputs guaranteed to admit a safe conforming run. -/
public abbrev NativeDom := NativeInputs → Bool

/-- Postcondition relating read-only input slices to the 64-bit return register (`rax`/`x0`). -/
public abbrev NativePost := NativeInputs → BitVec 64 → Prop

/-- OS-neutral, position-independent executable machine-code blob. -/
public structure CodeBlob where
  arch : NativeArch
  text : ByteArray
  deriving BEq, Inhabited

/-- OS-neutral executable code image: target architecture, position-independent machine-code
bytes, and named entry-point byte offsets (`(name, offset)`). -/
public structure CodeImage where
  arch : NativeArch
  text : ByteArray
  entries : List (String × Nat) := []
  deriving BEq, Inhabited

/-- Project the raw position-independent `CodeBlob` of `img`. -/
@[expose] public def CodeImage.toBlob (img : CodeImage) : CodeBlob :=
  { arch := img.arch, text := img.text }

/-- Wrap a raw `CodeBlob` as a single-entry `CodeImage` at byte offset `0`. -/
@[expose] public def CodeImage.ofBlob (blob : CodeBlob) (entryName : String := "main") :
    CodeImage :=
  { arch := blob.arch, text := blob.text, entries := [(entryName, 0)] }

/-- Look up the byte offset of exported entry symbol `name` in `img.text`. -/
@[expose] public def CodeImage.entry? (img : CodeImage) (name : String) : Option Nat :=
  (img.entries.find? (·.1 == name)).map (·.2)

/-- Decidable check that `entry` resolves to an in-bounds byte offset in `img.text`. -/
@[expose] public def CodeImage.hasValidEntry (img : CodeImage) (entry : String) : Bool :=
  match img.entry? entry with
  | some off => decide (off < img.text.size)
  | none => false

/-- Decidable check that `abi` uses at most 6 register arguments and every `.scratchPtr` /
`.scratchLen` references a valid scratch buffer `< abi.scratch.size`. -/
@[expose] public def NativeAbi.scratchWellFormed (abi : NativeAbi) : Bool :=
  decide (abi.args.size ≤ 6) &&
    abi.args.toList.all fun
      | .imm _ => true
      | .ptr _ => true
      | .len _ => true
      | .scratchPtr j => decide (j < abi.scratch.size)
      | .scratchLen j => decide (j < abi.scratch.size)

/-- Decidable check that `abi` uses at most 6 register arguments, every `.ptr` / `.len`
references an input buffer `< numInputs`, and every `.scratchPtr` / `.scratchLen` references
a mutable scratch buffer `< abi.scratch.size`. -/
@[expose] public def NativeAbi.wellFormed (abi : NativeAbi) (numInputs : Nat) : Bool :=
  decide (abi.args.size ≤ 6) &&
    abi.args.toList.all fun
      | .imm _ => true
      | .ptr i => decide (i < numInputs)
      | .len i => decide (i < numInputs)
      | .scratchPtr j => decide (j < abi.scratch.size)
      | .scratchLen j => decide (j < abi.scratch.size)

/-- Combine the structural ABI buffer-count guard `abi.wellFormed ins.size` with an additional
decidable input-domain predicate `extra`. -/
@[expose] public def NativeAbi.guardDom (abi : NativeAbi) (extra : NativeDom) : NativeDom :=
  fun ins => abi.wellFormed ins.size && extra ins

/-! ## 2. Target Semantics (`NativeSem`) & Domain-Gated Observation Foundation -/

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
  /-- Operational execution relation: `mayReturn img entry abi ins rc` holds when a conforming
  run of `(img, entry, abi)` on read-only inputs `ins` (with zero-initialized mutable scratch
  buffers `abi.scratch`) may terminate and return `rc` in the return register (`rax`/`x0`).
  Relational: nondeterministic runs may admit multiple distinct `rc` values for the same `ins`. -/
  mayReturn : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop
  /-- Domain-gated weakest precondition: for every input `ins` with `domOk ins = true`,
  `(img, entry, abi)` is memory- and ABI-safe, has at least one conforming run (`wp_total`),
  and every conforming run returns `rc` satisfying `Q ins rc` (`wp_sound`). -/
  wp : CodeImage → String → NativeAbi → NativeDom → NativePost → Prop
  /-- Postcondition monotonicity of `wp` on domain-valid inputs. -/
  wp_mono : ∀ {img entry abi domOk P Q},
    (∀ ins rc, domOk ins = true → P ins rc → Q ins rc) →
    wp img entry abi domOk P → wp img entry abi domOk Q
  /-- Soundness of `wp` with respect to `mayReturn` on domain-valid inputs. -/
  wp_sound : ∀ {img entry abi domOk Q ins rc},
    wp img entry abi domOk Q → domOk ins = true → mayReturn img entry abi ins rc → Q ins rc
  /-- Per-input totality on domain-valid inputs: every `ins` admitted by `domOk` admits at
  least one conforming operational run in `mayReturn`. -/
  wp_total : ∀ {img entry abi domOk Q ins},
    wp img entry abi domOk Q → domOk ins = true → ∃ rc, mayReturn img entry abi ins rc

/-- Canonical `NativeSem` induced by a safety predicate `safe` and a (possibly nondeterministic)
operational execution relation `exec img entry abi ins rc`.

Proving `wp img entry abi domOk Q` requires safety, per-input totality on `domOk`
(`∀ ins, domOk ins = true → ∃ rc, exec img entry abi ins rc`), and postcondition soundness on
`domOk` (`∀ ins rc, domOk ins = true → exec img entry abi ins rc → Q ins rc`). -/
@[expose] public def NativeSem.ofExec (arch : NativeArch)
    (safe : CodeImage → String → NativeAbi → NativeDom → Prop)
    (exec : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop) : NativeSem where
  arch := arch
  mayReturn := exec
  wp := fun img entry abi domOk Q =>
    safe img entry abi domOk ∧
    (∀ ins, domOk ins = true → ∃ rc, exec img entry abi ins rc) ∧
    (∀ ins rc, domOk ins = true → exec img entry abi ins rc → Q ins rc)
  wp_mono := fun himpl ⟨hs, htot, hq⟩ =>
    ⟨hs, htot, fun ins rc hdom hx => himpl ins rc hdom (hq ins rc hdom hx)⟩
  wp_sound := fun ⟨_, _, hq⟩ hdom hx => hq _ _ hdom hx
  wp_total := fun ⟨_, htot, _⟩ hdom => htot _ hdom

/-- Structural well-formedness of `(img, entry, abi)` against target semantics `sem`:
matching architecture, in-bounds entry offset, at most 6 register arguments, and in-bounds
scratch buffer references. -/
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

/-- Operational observation predicate: `rc` is a return value that a conforming native run of
`(img, entry, abi)` on read-only inputs `ins` (with zero-initialized mutable scratch buffers
`abi.scratch`) may return under `sem`.

Defined directly from the operational relation `sem.mayReturn` rather than impredicatively as
`∀ Q, Spec Q → Q`: immune to per-input `False`-equivalence on `domOk`-valid inputs and natively
compatible with nondeterministic executions. -/
@[expose] public def CodeImage.Returns (img : CodeImage) (sem : NativeSem)
    (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) : Prop :=
  sem.mayReturn img entry abi ins rc

/-! ## 3. Core Foundational Theorems (`<= std3`) -/

/-- `CodeImage.Returns` is definitionally the operational `sem.mayReturn` relation. -/
public theorem CodeImage.Returns_iff_mayReturn
    (img : CodeImage) (sem : NativeSem) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) :
    img.Returns sem entry abi ins rc ↔ sem.mayReturn img entry abi ins rc :=
  Iff.rfl

/-- Fundamental domain-gated WP soundness bridge: given a kernel-checked WP proof
`h : img.Spec sem domOk entry abi Q`, a domain-validity proof `hdom : domOk ins = true`, and
an operational observation `r : img.Returns sem entry abi ins rc`, derive `Q ins rc` in the
kernel. Because `hdom` is required, out-of-domain inputs can never enter this rule, and because
`mayReturn` is relational, this learns only `Q ins rc` (never uniqueness of `rc`). -/
public theorem CodeImage.post_of_returns
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi}
    {Q : NativePost} {ins : NativeInputs} {rc : BitVec 64}
    (h : img.Spec sem domOk entry abi Q)
    (hdom : domOk ins = true)
    (r : img.Returns sem entry abi ins rc) : Q ins rc :=
  sem.wp_sound h.2.2 hdom r

/-- Per-input adequacy / totality: every `domOk`-valid input of a `Spec`-verified procedure
admits at least one conforming operational return value `rc` satisfying `Q ins rc`. -/
public theorem CodeImage.exists_returns_of_spec
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {Q : NativePost} {ins : NativeInputs}
    (h : img.Spec sem domOk entry abi Q)
    (hdom : domOk ins = true) :
    ∃ rc, img.Returns sem entry abi ins rc ∧ Q ins rc := by
  rcases sem.wp_total h.2.2 hdom with ⟨rc, hmay⟩
  exact ⟨rc, hmay, sem.wp_sound h.2.2 hdom hmay⟩

/-- Per-input consistency (closes the `False`-equivalence hazard): for any input `ins` admitted
by `domOk`, `Spec ... (fun ins' _ => ins' ≠ ins)` is UNPROVABLE, so minting an observation on
any `domOk`-valid input can never derive `False` via a vacuous input-exclusion postcondition. -/
public theorem CodeImage.domOk_consistent
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs}
    (hdom : domOk ins = true) :
    ¬ img.Spec sem domOk entry abi (fun ins' _ => ins' ≠ ins) := by
  intro hbad
  rcases sem.wp_total hbad.2.2 hdom with ⟨rc, hmay⟩
  exact sem.wp_sound hbad.2.2 hdom hmay rfl

/-- Any `domOk`-valid input rules out a vacuous `Spec ... (fun _ _ => False)` proof. -/
public theorem CodeImage.domOk_not_spec_false
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {ins : NativeInputs}
    (hdom : domOk ins = true) :
    ¬ img.Spec sem domOk entry abi (fun _ _ => False) := by
  intro hfalse
  rcases sem.wp_total hfalse.2.2 hdom with ⟨rc, hmay⟩
  exact sem.wp_sound hfalse.2.2 hdom hmay

/-- Consistency / non-vacuity from a concrete domain-valid `Returns` observation. -/
public theorem CodeImage.not_spec_false_of_returns
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (hdom : domOk ins = true)
    (r : img.Returns sem entry abi ins rc) :
    ¬ img.Spec sem domOk entry abi (fun _ _ => False) :=
  fun hfalse => CodeImage.post_of_returns hfalse hdom r

/-- Nondeterminism compatibility: two distinct return values `rc₁` and `rc₂` may simultaneously
satisfy `Returns` for the same `domOk`-valid input `ins`, and `post_of_returns` yields
`Q ins rc₁ ∧ Q ins rc₂` without implying uniqueness. -/
public theorem CodeImage.nondet_returns_post
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi}
    {Q : NativePost} {ins : NativeInputs} {rc₁ rc₂ : BitVec 64}
    (hspec : img.Spec sem domOk entry abi Q)
    (hdom : domOk ins = true)
    (hret₁ : img.Returns sem entry abi ins rc₁)
    (hret₂ : img.Returns sem entry abi ins rc₂) :
    Q ins rc₁ ∧ Q ins rc₂ :=
  ⟨CodeImage.post_of_returns hspec hdom hret₁, CodeImage.post_of_returns hspec hdom hret₂⟩

/-- Postcondition monotonicity of `CodeImage.Spec` on domain-valid inputs. -/
public theorem CodeImage.Spec.mono
    {img : CodeImage} {sem : NativeSem} {domOk : NativeDom}
    {entry : String} {abi : NativeAbi} {P Q : NativePost}
    (himpl : ∀ ins rc, domOk ins = true → P ins rc → Q ins rc)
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
    {ins : NativeInputs} {rc : BitVec 64}
    (hmay : sem₂.mayReturn img entry abi ins rc → sem₁.mayReturn img entry abi ins rc)
    (hret : img.Returns sem₂ entry abi ins rc) :
    img.Returns sem₁ entry abi ins rc :=
  hmay hret

/-- Model soundness of `CodeImage.Returns`: any operational execution relation `exec` included
in `sem.mayReturn` validates `img.Returns sem entry abi ins rc`. -/
public theorem CodeImage.returns_of_exec
    {img : CodeImage} {sem : NativeSem} {entry : String} {abi : NativeAbi}
    {exec : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop}
    (hsub : ∀ ins rc, exec img entry abi ins rc → sem.mayReturn img entry abi ins rc)
    {ins : NativeInputs} {rc : BitVec 64}
    (hexec : exec img entry abi ins rc) :
    img.Returns sem entry abi ins rc :=
  hsub ins rc hexec

/-- Corollary for `NativeSem.ofExec`: every concrete `exec` witness yields `Returns`. -/
public theorem NativeSem.returns_of_ofExec
    {arch : NativeArch}
    {safe : CodeImage → String → NativeAbi → NativeDom → Prop}
    {exec : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (hexec : exec img entry abi ins rc) :
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins rc :=
  hexec

/-- Nondeterminism consistency for `NativeSem.ofExec`: when a relational `exec` admits two
distinct outputs `rc₁ ≠ rc₂` for the same `domOk`-valid input `ins`, both `Returns` facts
hold simultaneously alongside `Spec` and `Q ins rc₁ ∧ Q ins rc₂`. -/
public theorem NativeSem.ofExec_nondet_consistent
    {arch : NativeArch}
    {safe : CodeImage → String → NativeAbi → NativeDom → Prop}
    {exec : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop}
    {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {Q : NativePost} {ins : NativeInputs} {rc₁ rc₂ : BitVec 64}
    (hspec : img.Spec (NativeSem.ofExec arch safe exec) domOk entry abi Q)
    (hdom : domOk ins = true)
    (hne : rc₁ ≠ rc₂)
    (h₁ : exec img entry abi ins rc₁)
    (h₂ : exec img entry abi ins rc₂) :
    rc₁ ≠ rc₂ ∧
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins rc₁ ∧
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins rc₂ ∧
    Q ins rc₁ ∧ Q ins rc₂ :=
  ⟨hne, h₁, h₂,
    CodeImage.post_of_returns hspec hdom h₁,
    CodeImage.post_of_returns hspec hdom h₂⟩

/-- On any `domOk`-valid input of a `Spec`-verified `NativeSem.ofExec` semantics, operational
`Returns` coincides with the impredicative WP characterization `∀ Q, Spec ... Q → Q ins rc`,
while avoiding the out-of-domain `False`-equivalence hazard. -/
public theorem NativeSem.returns_iff_forall_spec_ofExec
    {arch : NativeArch}
    {safe : CodeImage → String → NativeAbi → NativeDom → Prop}
    {exec : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop}
    {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (hspec : img.Spec (NativeSem.ofExec arch safe exec) domOk entry abi (fun _ _ => True))
    (hdom : domOk ins = true) :
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins rc ↔
      ∀ Q, img.Spec (NativeSem.ofExec arch safe exec) domOk entry abi Q → Q ins rc := by
  constructor
  · intro hret Q hQ
    exact CodeImage.post_of_returns hQ hdom hret
  · intro hall
    exact hall (exec img entry abi)
      ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, fun _ _ _ hx => hx⟩

public theorem CodeImage.entry?_mem (img : CodeImage) (name : String) (off : Nat)
    (h : img.entry? name = some off) :
    (name, off) ∈ img.entries := by
  unfold CodeImage.entry? at h
  cases hf : img.entries.find? (·.1 == name) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hnm : e.1 = name := beq_iff_eq.mp hpred
    rcases e with ⟨enm, eoff⟩
    dsimp only at h hnm
    subst h; subst hnm
    exact hmem

public theorem CodeImage.entry?_ofBlob (blob : CodeBlob) (entryName : String) :
    (CodeImage.ofBlob blob entryName).entry? entryName = some 0 := by
  simp [CodeImage.ofBlob, CodeImage.entry?]

public theorem CodeImage.toBlob_ofBlob (blob : CodeBlob) (entryName : String) :
    (CodeImage.ofBlob blob entryName).toBlob = blob := rfl

public theorem CodeImage.hasValidEntry_iff (img : CodeImage) (entry : String) :
    img.hasValidEntry entry = true ↔ ∃ off, img.entry? entry = some off ∧ off < img.text.size := by
  unfold CodeImage.hasValidEntry
  cases h : img.entry? entry with
  | none => simp
  | some off => simp

public theorem NativeAbi.wellFormed_size_le {abi : NativeAbi} {numInputs : Nat}
    (hwf : abi.wellFormed numInputs = true) : abi.args.size ≤ 6 := by
  unfold NativeAbi.wellFormed at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1

public theorem NativeAbi.scratchWellFormed_size_le {abi : NativeAbi}
    (hwf : abi.scratchWellFormed = true) : abi.args.size ≤ 6 := by
  unfold NativeAbi.scratchWellFormed at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1

public theorem NativeAbi.scratchWellFormed_of_wellFormed {abi : NativeAbi} {numInputs : Nat}
    (hwf : abi.wellFormed numInputs = true) : abi.scratchWellFormed = true := by
  unfold NativeAbi.wellFormed at hwf
  unfold NativeAbi.scratchWellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf ⊢
  refine ⟨hwf.1, fun a ha => ?_⟩
  have harg := hwf.2 a ha
  cases a with
  | imm _ | ptr _ | len _ => rfl
  | scratchPtr _ | scratchLen _ => exact harg

public theorem NativeAbi.wellFormed_of_guardDom {abi : NativeAbi} {extra : NativeDom}
    {ins : NativeInputs} (h : abi.guardDom extra ins = true) :
    abi.wellFormed ins.size = true := by
  unfold NativeAbi.guardDom at h
  simp only [Bool.and_eq_true] at h
  exact h.1

public theorem NativeAbi.extra_of_guardDom {abi : NativeAbi} {extra : NativeDom}
    {ins : NativeInputs} (h : abi.guardDom extra ins = true) :
    extra ins = true := by
  unfold NativeAbi.guardDom at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-! ## 4. `VerifiedProc` Descriptor (P2–P4 `MetaM` `runAttested` Hook Surface) -/

/-- Self-contained descriptor for a verified native procedure, pairing its OS-neutral
`CodeImage`, architecture semantics `sem`, decidable input-domain guard `domOk`, entry symbol,
register/scratch calling convention `abi`, postcondition `post`, and kernel-checked domain-gated
WP soundness theorem `sound : image.Spec sem domOk entry abi post`.

Contract for P2–P4's `MetaM` `runAttested` observation-axiom hook:
1. Check `proc.sem` belongs to the closed set of trusted ISA semantics (x86-64 / AArch64 Kraken)
   and verify `proc.sound` in the kernel (`<= std3`, zero `sorryAx`/mvars) BEFORE `mmap`.
2. Verify `proc.domOk ins = true` in the kernel BEFORE executing or minting an observation axiom
   (guaranteeing `proc.abi.wellFormed ins.size = true` and `proc.domOk_consistent`, so minting
   can never cause per-input `False`-equivalence).
3. Allocate read-only buffers for `ins` and zero-initialized mutable scratch buffers for
   `proc.abi.scratch` (`Buf.zeros`), execute `proc.image` at `proc.entry`, observe `rc`, mint
   `proc.image.Returns proc.sem proc.entry proc.abi ins rc`, and derive `proc.post ins rc`
   via `VerifiedProc.post_of_returns`. -/
public structure VerifiedProc where
  sem : NativeSem
  image : CodeImage
  domOk : NativeDom
  entry : String
  abi : NativeAbi
  post : NativePost
  sound : image.Spec sem domOk entry abi post

/-- Derive `proc.post ins rc` in the kernel from `hdom : proc.domOk ins = true` and a
`Returns` observation for `proc`. -/
public theorem VerifiedProc.post_of_returns (proc : VerifiedProc)
    {ins : NativeInputs} {rc : BitVec 64}
    (hdom : proc.domOk ins = true)
    (r : proc.image.Returns proc.sem proc.entry proc.abi ins rc) :
    proc.post ins rc :=
  CodeImage.post_of_returns proc.sound hdom r

/-- Every `proc.domOk`-admitted input satisfies `proc.abi.wellFormed ins.size = true`. -/
public theorem VerifiedProc.abi_wellFormed_of_domOk (proc : VerifiedProc)
    {ins : NativeInputs} (hdom : proc.domOk ins = true) :
    proc.abi.wellFormed ins.size = true :=
  proc.sound.2.1 ins hdom

/-- Every `proc.domOk`-admitted input has at least one conforming return value satisfying
`proc.post`. -/
public theorem VerifiedProc.exists_returns_of_domOk (proc : VerifiedProc)
    {ins : NativeInputs} (hdom : proc.domOk ins = true) :
    ∃ rc, proc.image.Returns proc.sem proc.entry proc.abi ins rc ∧ proc.post ins rc :=
  CodeImage.exists_returns_of_spec proc.sound hdom

/-- Per-input consistency for `proc`: no `proc.domOk`-valid input can be ruled out by a vacuous
`Spec ... (fun ins' _ => ins' ≠ ins)` proof. -/
public theorem VerifiedProc.domOk_consistent (proc : VerifiedProc)
    {ins : NativeInputs} (hdom : proc.domOk ins = true) :
    ¬ proc.image.Spec proc.sem proc.domOk proc.entry proc.abi (fun ins' _ => ins' ≠ ins) :=
  CodeImage.domOk_consistent hdom

/-- Weaken a `VerifiedProc`'s postcondition along `himpl` on `proc.domOk`-valid inputs. -/
@[expose] public def VerifiedProc.weaken (proc : VerifiedProc) {Q : NativePost}
    (himpl : ∀ ins rc, proc.domOk ins = true → proc.post ins rc → Q ins rc) : VerifiedProc where
  sem := proc.sem
  image := proc.image
  domOk := proc.domOk
  entry := proc.entry
  abi := proc.abi
  post := Q
  sound := proc.sound.mono himpl

/-- Non-vacuity predicate for `proc`: there exists at least one `domOk`-valid conforming
observation `(ins, rc)` satisfying `Returns`. -/
@[expose] public def VerifiedProc.NonVacuous (proc : VerifiedProc) : Prop :=
  ∃ ins rc, proc.domOk ins = true ∧ proc.image.Returns proc.sem proc.entry proc.abi ins rc

/-- Any single `proc.domOk`-valid input witnesses `proc.NonVacuous` via `wp_total`. -/
public theorem VerifiedProc.nonVacuous_of_domOk (proc : VerifiedProc)
    {ins : NativeInputs} (hdom : proc.domOk ins = true) :
    proc.NonVacuous := by
  rcases proc.exists_returns_of_domOk hdom with ⟨rc, hret, _⟩
  exact ⟨ins, rc, hdom, hret⟩

/-- A non-vacuous `VerifiedProc` cannot satisfy the false postcondition. -/
public theorem VerifiedProc.not_vacuous_of_nonVacuous {proc : VerifiedProc}
    (hnv : proc.NonVacuous) :
    ¬ proc.image.Spec proc.sem proc.domOk proc.entry proc.abi (fun _ _ => False) := by
  rcases hnv with ⟨_, _, hdom, hret⟩
  exact CodeImage.not_spec_false_of_returns hdom hret

/-- A non-vacuous `VerifiedProc` admits a concrete domain-valid `(ins, rc)` pair satisfying
`proc.post`. -/
public theorem VerifiedProc.post_witness_of_nonVacuous {proc : VerifiedProc}
    (hnv : proc.NonVacuous) :
    ∃ ins rc, proc.domOk ins = true ∧ proc.post ins rc := by
  rcases hnv with ⟨ins, rc, hdom, hret⟩
  exact ⟨ins, rc, hdom, proc.post_of_returns hdom hret⟩

end LeanQbe.T.Native
