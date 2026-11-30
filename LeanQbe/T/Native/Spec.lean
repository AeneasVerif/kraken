module

/-!
# Arch-Free WP-Gated Observation Axiom Spec Foundation (`LeanQbe.T.Native.Spec`)

Pure, OS-neutral, architecture-free specification layer (`0` `@[extern]`, `0` custom axioms,
`<= std3`) decoupling verified native code blobs and their WP-gated observation semantics from
any OS loader (`LeanQbe.Native`) or executable format (ELF/Mach-O):

- `NativeArch`: target CPU architecture (`.x86_64 | .aarch64`).
- `NativeArg`: 6-register C ABI argument descriptor (`.imm | .ptr | .len`), matching
  `LeanQbe.Native.Arg`.
- `CodeBlob` / `CodeImage`: OS-neutral, position-independent executable machine-code bytes and
  named entry-point byte offsets (with offset-`0` `CodeImage.ofBlob` compatibility).
- `NativeSem`: architecture target semantics interface (`wp img entry abi Q` + monotonicity),
  parameterizing `CodeImage.Spec` by concrete ISA semantics (e.g., x86-64/AArch64 `Kraken` +
  `JitExecSpec` in P4).
- `CodeImage.Spec` / `CodeImage.Returns` / `CodeImage.post_of_returns`: WP-gated observation
  bridge where callers prove `img.Spec sem entry abi Q`, the runtime observes return register `rc`,
  and the kernel derives `Q ins rc` from `img.Returns sem entry abi ins rc` via `post_of_returns`.
- `VerifiedProc`: self-contained procedure descriptor ready for P4's `MetaM` `runAttested`
  observation-axiom hook, together with `VerifiedProc.NonVacuous` consistency helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

/-! ## 1. OS-Neutral Architecture, ABI, and Code Image Types -/

/-- Target CPU architecture for an OS-neutral native code blob. -/
public inductive NativeArch where
  | x86_64
  | aarch64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Register argument descriptor for the 6-argument C ABI (`a0..a5`). -/
public inductive NativeArg where
  | imm (v : UInt64)
  | ptr (buf : Nat)
  | len (buf : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Calling convention descriptor: up to six register arguments. -/
public abbrev NativeAbi := Array NativeArg

/-- Exact input byte buffers passed to a native invocation. -/
public abbrev NativeInputs := Array (List UInt8)

/-- Postcondition relating raw input byte buffers to the 64-bit return register (`rax`/`x0`). -/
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

/-- Decidable check that `abi` uses at most 6 register arguments and references only buffer
indices `< numBufs`. -/
@[expose] public def NativeAbi.wellFormed (abi : NativeAbi) (numBufs : Nat) : Bool :=
  decide (abi.size ≤ 6) &&
    abi.all fun
      | .imm _ => true
      | .ptr i => decide (i < numBufs)
      | .len i => decide (i < numBufs)

/-! ## 2. Target WP Semantics & WP-Gated Observation Foundation -/

/-- Architecture target semantics providing the weakest precondition `wp` for executing a
position-independent `CodeImage` at `entry` under calling convention `abi`.

An architecture instantiation establishes O1–O6 memory & stack safety, calling-convention
preservation, and return-register postcondition `Q` for every conforming execution. -/
public structure NativeSem where
  /-- Target CPU architecture modeled by this semantics. -/
  arch : NativeArch
  /-- Weakest precondition: every conforming run of `(img, entry, abi)` is memory-safe,
  respects the ABI calling convention, and returns `rc` satisfying `Q ins rc`. -/
  wp : CodeImage → String → NativeAbi → NativePost → Prop
  /-- Monotonicity of `wp` in the postcondition `Q`. -/
  wp_mono : ∀ {img entry abi P Q},
    (∀ ins rc, P ins rc → Q ins rc) → wp img entry abi P → wp img entry abi Q

/-- Canonical WP semantics induced by a safety predicate `safe` and a conforming operational
execution relation `exec img entry abi ins rc`. -/
@[expose] public def NativeSem.ofExec (arch : NativeArch)
    (safe : CodeImage → String → NativeAbi → Prop)
    (exec : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop) : NativeSem where
  arch := arch
  wp := fun img entry abi Q =>
    safe img entry abi ∧ ∀ ins rc, exec img entry abi ins rc → Q ins rc
  wp_mono := fun himpl ⟨hs, hq⟩ => ⟨hs, fun ins rc hx => himpl ins rc (hq ins rc hx)⟩

/-- Structural well-formedness of `(img, entry, abi)` against target semantics `sem`:
matching architecture, in-bounds entry offset, and at most 6 register arguments. -/
@[expose] public def CodeImage.WellFormed (img : CodeImage) (sem : NativeSem)
    (entry : String) (abi : NativeAbi) : Prop :=
  img.arch = sem.arch ∧
  (∃ off, img.entry? entry = some off ∧ off < img.text.size) ∧
  abi.size ≤ 6

/-- WP-gated specification: `(img, entry, abi)` is well-formed for `sem` and satisfies
`sem.wp img entry abi Q` (establishing memory safety, calling convention, and `Q`). -/
@[expose] public def CodeImage.Spec (img : CodeImage) (sem : NativeSem)
    (entry : String) (abi : NativeAbi) (Q : NativePost) : Prop :=
  img.WellFormed sem entry abi ∧ sem.wp img entry abi Q

/-- Observation predicate: `rc` is a return value observed from a conforming run of
`(img, entry, abi)` on inputs `ins`, so it satisfies every postcondition `Q` proved via
`img.Spec sem entry abi Q`. -/
@[expose] public def CodeImage.Returns (img : CodeImage) (sem : NativeSem)
    (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) : Prop :=
  ∀ Q, img.Spec sem entry abi Q → Q ins rc

/-! ## 3. Core Foundational Theorems (`<= std3`) -/

/-- Fundamental WP-gated soundness bridge: given a kernel-checked WP proof
`h : img.Spec sem entry abi Q` and an observation `r : img.Returns sem entry abi ins rc`,
derive `Q ins rc` in the kernel without re-checking the native execution. -/
public theorem CodeImage.post_of_returns
    {img : CodeImage} {sem : NativeSem} {entry : String} {abi : NativeAbi}
    {Q : NativePost} {ins : NativeInputs} {rc : BitVec 64}
    (h : img.Spec sem entry abi Q)
    (r : img.Returns sem entry abi ins rc) : Q ins rc :=
  r Q h

/-- Postcondition monotonicity of `CodeImage.Spec`. -/
public theorem CodeImage.Spec.mono
    {img : CodeImage} {sem : NativeSem} {entry : String} {abi : NativeAbi}
    {P Q : NativePost}
    (himpl : ∀ ins rc, P ins rc → Q ins rc)
    (hspec : img.Spec sem entry abi P) :
    img.Spec sem entry abi Q :=
  ⟨hspec.1, sem.wp_mono himpl hspec.2⟩

/-- Covariant transport of `CodeImage.Spec` along a semantics refinement (e.g., decoder
narrowing `M0DecodeRel → XedDecodeRel`). -/
public theorem CodeImage.Spec.mono_sem
    {img : CodeImage} {sem₁ sem₂ : NativeSem} {entry : String} {abi : NativeAbi}
    {Q : NativePost}
    (harch : sem₁.arch = sem₂.arch)
    (hwp : ∀ P, sem₁.wp img entry abi P → sem₂.wp img entry abi P)
    (hspec : img.Spec sem₁ entry abi Q) :
    img.Spec sem₂ entry abi Q :=
  ⟨⟨hspec.1.1.trans harch, hspec.1.2.1, hspec.1.2.2⟩, hwp Q hspec.2⟩

/-- Contravariant transport of `CodeImage.Returns` along a semantics refinement. -/
public theorem CodeImage.Returns.mono_sem
    {img : CodeImage} {sem₁ sem₂ : NativeSem} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (harch : sem₁.arch = sem₂.arch)
    (hwp : ∀ P, sem₁.wp img entry abi P → sem₂.wp img entry abi P)
    (hret : img.Returns sem₂ entry abi ins rc) :
    img.Returns sem₁ entry abi ins rc :=
  fun Q hspec => hret Q (hspec.mono_sem harch hwp)

/-- Model soundness of `CodeImage.Returns`: any operational execution relation `exec` that
respects `sem.wp` validates `img.Returns sem entry abi ins rc`. -/
public theorem CodeImage.returns_of_exec
    {img : CodeImage} {sem : NativeSem} {entry : String} {abi : NativeAbi}
    {exec : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop}
    (hsound : ∀ Q ins rc, sem.wp img entry abi Q → exec img entry abi ins rc → Q ins rc)
    {ins : NativeInputs} {rc : BitVec 64}
    (hexec : exec img entry abi ins rc) :
    img.Returns sem entry abi ins rc :=
  fun Q hspec => hsound Q ins rc hspec.2 hexec

/-- Corollary for `NativeSem.ofExec`: every concrete `exec` witness yields `Returns`. -/
public theorem NativeSem.returns_of_ofExec
    {arch : NativeArch}
    {safe : CodeImage → String → NativeAbi → Prop}
    {exec : CodeImage → String → NativeAbi → NativeInputs → BitVec 64 → Prop}
    {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (hexec : exec img entry abi ins rc) :
    img.Returns (NativeSem.ofExec arch safe exec) entry abi ins rc :=
  fun _ hspec => hspec.2.2 ins rc hexec

/-- Consistency / non-vacuity: the existence of any `Returns` observation rules out a vacuous
`Spec ... (fun _ _ => False)` proof. -/
public theorem CodeImage.not_spec_false_of_returns
    {img : CodeImage} {sem : NativeSem} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (r : img.Returns sem entry abi ins rc) :
    ¬ img.Spec sem entry abi (fun _ _ => False) :=
  fun hfalse => r (fun _ _ => False) hfalse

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

public theorem NativeAbi.wellFormed_size_le {abi : NativeAbi} {numBufs : Nat}
    (hwf : NativeAbi.wellFormed abi numBufs = true) : abi.size ≤ 6 := by
  unfold NativeAbi.wellFormed at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1

/-! ## 4. `VerifiedProc` Descriptor (P4 `MetaM` `runAttested` Hook Surface) -/

/-- Self-contained descriptor for a verified native procedure, pairing its OS-neutral
`CodeImage`, architecture semantics `sem`, entry symbol, register ABI, postcondition `post`,
and kernel-checked WP soundness theorem `sound : image.Spec sem entry abi post`.

Ready for P4's `MetaM` `runAttested` hook: execute `image` at `entry` via `LeanQbe.Native`,
observe `rc`, mint the observation axiom `image.Returns sem entry abi ins rc`, and derive
`post ins rc` in the kernel via `VerifiedProc.post_of_returns`. -/
public structure VerifiedProc where
  sem : NativeSem
  image : CodeImage
  entry : String
  abi : NativeAbi
  post : NativePost
  sound : image.Spec sem entry abi post

/-- Derive `proc.post ins rc` in the kernel from a `Returns` observation for `proc`. -/
public theorem VerifiedProc.post_of_returns (proc : VerifiedProc)
    {ins : NativeInputs} {rc : BitVec 64}
    (r : proc.image.Returns proc.sem proc.entry proc.abi ins rc) :
    proc.post ins rc :=
  CodeImage.post_of_returns proc.sound r

/-- Weaken a `VerifiedProc`'s postcondition along `himpl`. -/
@[expose] public def VerifiedProc.weaken (proc : VerifiedProc) {Q : NativePost}
    (himpl : ∀ ins rc, proc.post ins rc → Q ins rc) : VerifiedProc where
  sem := proc.sem
  image := proc.image
  entry := proc.entry
  abi := proc.abi
  post := Q
  sound := proc.sound.mono himpl

/-- Non-vacuity predicate for `proc`: there exists at least one conforming observation
`(ins, rc)` satisfying `Returns`, ruling out unsatisfiable preconditions. -/
@[expose] public def VerifiedProc.NonVacuous (proc : VerifiedProc) : Prop :=
  ∃ ins rc, proc.image.Returns proc.sem proc.entry proc.abi ins rc

/-- A non-vacuous `VerifiedProc` cannot satisfy the false postcondition. -/
public theorem VerifiedProc.not_vacuous_of_nonVacuous {proc : VerifiedProc}
    (hnv : proc.NonVacuous) :
    ¬ proc.image.Spec proc.sem proc.entry proc.abi (fun _ _ => False) := by
  rcases hnv with ⟨_, _, hret⟩
  exact CodeImage.not_spec_false_of_returns hret

/-- A non-vacuous `VerifiedProc` admits a concrete `(ins, rc)` pair satisfying `proc.post`. -/
public theorem VerifiedProc.post_witness_of_nonVacuous {proc : VerifiedProc}
    (hnv : proc.NonVacuous) :
    ∃ ins rc, proc.post ins rc := by
  rcases hnv with ⟨ins, rc, hret⟩
  exact ⟨ins, rc, proc.post_of_returns hret⟩

end LeanQbe.T.Native
