module

import LeanQbe.T.Native.Spec
meta import LeanQbe.T.Native.Spec

/-!
# Pure Unit Tests & Soundness Witnesses for `LeanQbe.T.Native.Spec` (`NativeSpecTest`)

Arch-free, pure Lean (`<= std3`, `0` `@[extern]`, `0` custom axioms) verification of the
domain-gated WP observation-axiom foundation:
1. Computable `#guard` checks on `CodeBlob`, `CodeImage`, `entry?`, `hasValidEntry`,
   `NativeAbi.wellFormed`, `NativeAbi.scratchWellFormed`, and `NativeAbi.guardDom` (including
   mutable scratch buffer separation from `NativeInputs`).
2. **100% byte-faithful** operational semantics (`miniX64Exec`) inspecting the exact x86-64 bytes:
   - `48 8d 47 01 c3` (`lea rax, [rdi + 1]; ret`) — increments `rdi` mod `2^64` (tested for both
     immediate arguments incl. `2^64 - 1` wraparound and `.len 0` alongside a 64 KiB mutable
     scratch buffer excluded from `NativeInputs`).
   - `31 c0 c3` (`xor eax, eax; ret`) — returns `0#64`.
3. **`domOk` out-of-domain guard & per-input consistency test**: proves `domOk_consistent` for
   in-domain inputs, and explicitly demonstrates why out-of-domain inputs (`domOk ins = false`)
   can satisfy `Spec ... (fun ins' _ => ins' ≠ ins)` and are blocked from `post_of_returns`.
4. **Nondeterminism soundness test**: 2-outcome relational `pageParityExec` for
   `48 89 f8 48 c1 e8 0c 83 e0 01 c3` (`mov rax, rdi; shr rax, 12; and eax, 1; ret`) where both
   `0#64` and `1#64` are simultaneously valid `Returns` outcomes on the same input under ASLR,
   confirming `post_of_returns` learns only `Q ins rc` (never uniqueness).
5. Refinement (`Spec.mono_sem`, `Returns.mono_sem`), `VerifiedProc.weaken`, `NonVacuous`, and
   `NativeSem.returns_iff_forall_spec_ofExec` witnesses.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativeSpecTest

open LeanQbe.T.Native

/-! ## 1. Pure Computable Checks & Mutable Scratch Separation -/

private def incBlob : CodeBlob :=
  { arch := .x86_64, text := ByteArray.mk #[0x48, 0x8d, 0x47, 0x01, 0xc3] }

/-- Two x86-64 entry points:
- `"inc"` at offset `0`: `48 8d 47 01 c3` (`lea rax, [rdi + 1]; ret`).
- `"zero"` at offset `5`: `31 c0 c3` (`xor eax, eax; ret`). -/
private def sampleImg : CodeImage :=
  { arch := .x86_64
    text := ByteArray.mk #[0x48, 0x8d, 0x47, 0x01, 0xc3, 0x31, 0xc0, 0xc3]
    entries := [("inc", 0), ("zero", 5)] }

/-- Immediate-only ABI: `rdi = 41`, no buffers. -/
private def incImm41Abi : NativeAbi := NativeAbi.ofArgs #[.imm 41]

/-- Immediate-only wraparound ABI: `rdi = 2^64 - 1`, no buffers. -/
private def incImmMaxAbi : NativeAbi := NativeAbi.ofArgs #[.imm (UInt64.ofNat (2 ^ 64 - 1))]

/-- Input-length ABI paired with a 64 KiB zero-initialized mutable scratch buffer (`Buf.zeros`),
keeping the 64 KiB arena completely out of `NativeInputs`:
- `rdi` (`a0`) = length of read-only input buffer `0`
- `rsi` (`a1`) = pointer to read-only input buffer `0`
- `rdx` (`a2`) = pointer to mutable scratch buffer `0` (65536 zero bytes)
- `rcx` (`a3`) = length of mutable scratch buffer `0` (65536). -/
private def incLenScratchAbi : NativeAbi :=
  { args := #[.len 0, .ptr 0, .scratchPtr 0, .scratchLen 0]
    scratch := #[65536] }

private def zeroAbi : NativeAbi := NativeAbi.ofArgs #[]

private def badScratchAbi : NativeAbi :=
  { args := #[.ptr 0, .scratchPtr 1]
    scratch := #[4096] }

private def overAbi : NativeAbi :=
  NativeAbi.ofArgs #[.imm 0, .imm 1, .imm 2, .imm 3, .imm 4, .imm 5, .imm 6]

#guard (CodeImage.ofBlob incBlob "inc").toBlob == incBlob
#guard (CodeImage.ofBlob incBlob "inc").entry? "inc" == some 0
#guard (CodeImage.ofBlob incBlob "inc").hasValidEntry "inc" == true
#guard sampleImg.entry? "inc" == some 0
#guard sampleImg.entry? "zero" == some 5
#guard sampleImg.entry? "missing" == none
#guard sampleImg.hasValidEntry "inc" == true
#guard sampleImg.hasValidEntry "zero" == true
#guard sampleImg.hasValidEntry "missing" == false
#guard ({ arch := .x86_64, text := ByteArray.empty, entries := [("bad", 0)] : CodeImage }
  ).hasValidEntry "bad" == false
#guard incImm41Abi.wellFormed 0 == true
#guard incLenScratchAbi.scratchWellFormed == true
#guard incLenScratchAbi.wellFormed 1 == true
#guard incLenScratchAbi.wellFormed 0 == false
#guard badScratchAbi.scratchWellFormed == false
#guard badScratchAbi.wellFormed 1 == false
#guard overAbi.scratchWellFormed == false
#guard overAbi.wellFormed 10 == false

/-! ## 2. Byte-Faithful Operational Model for `48 8d 47 01 c3` & `31 c0 c3` -/

/-- Bounds-checked slice of `len` bytes from `bs` starting at `off`. -/
private def sliceBytes? (bs : ByteArray) (off len : Nat) : Option (List UInt8) :=
  let rec go (i : Nat) (acc : List UInt8) : Option (List UInt8) :=
    match i with
    | 0 => some acc
    | k + 1 =>
      if h : off + k < bs.size then
        go k (bs[off + k] :: acc)
      else
        none
  go len []

/-- Exact value of first SysV x86-64 argument register `rdi` (`a0`) when determined by
non-pointer argument descriptors (`.imm`, `.len`, `.scratchLen`, or absent -> `0`). -/
private def arg0Val? (abi : NativeAbi) (ins : NativeInputs) : Option (BitVec 64) :=
  match abi.args.toList with
  | [] => some 0#64
  | .imm v :: _ => some v.toBitVec
  | .len i :: _ => (ins[i]?).map fun bs => BitVec.ofNat 64 bs.length
  | .scratchLen j :: _ => (abi.scratch[j]?).map fun sz => BitVec.ofNat 64 sz
  | .ptr _ :: _ => none
  | .scratchPtr _ :: _ => none

/-- Exact `x86-64` instruction bytes for `lea rax, [rdi + 1]; ret`. -/
private def incX64Bytes : List UInt8 := [0x48, 0x8d, 0x47, 0x01, 0xc3]

/-- Exact `x86-64` instruction bytes for `xor eax, eax; ret`. -/
private def zeroX64Bytes : List UInt8 := [0x31, 0xc0, 0xc3]

#guard sliceBytes? sampleImg.text 0 5 == some incX64Bytes
#guard sliceBytes? sampleImg.text 5 3 == some zeroX64Bytes

/-- Structural safety predicate for our byte-faithful mini x86-64 model: every `domOk`-valid
input satisfies `abi.wellFormed ins.size = true` and resolves cleanly for the entry bytes. -/
private def miniX64Safe (img : CodeImage) (entry : String) (abi : NativeAbi)
    (domOk : NativeDom) : Prop :=
  img.arch = .x86_64 ∧
  ∃ off, img.entry? entry = some off ∧
    ((sliceBytes? img.text off 5 = some incX64Bytes ∧
      ∀ ins, domOk ins = true → abi.wellFormed ins.size = true ∧ (arg0Val? abi ins).isSome) ∨
     (sliceBytes? img.text off 3 = some zeroX64Bytes ∧
      ∀ ins, domOk ins = true → abi.wellFormed ins.size = true))

/-- Byte-faithful operational semantics reading the actual machine bytes at `img.entry? entry`:
- `48 8d 47 01 c3` (`lea rax, [rdi + 1]; ret`) returns `rdi + 1 (mod 2^64)`.
- `31 c0 c3` (`xor eax, eax; ret`) returns `0#64`. -/
private def miniX64Exec (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) : Prop :=
  img.arch = .x86_64 ∧
  abi.wellFormed ins.size = true ∧
  ∃ off, img.entry? entry = some off ∧
    ((sliceBytes? img.text off 5 = some incX64Bytes ∧
      ∃ rdi, arg0Val? abi ins = some rdi ∧ rc = rdi + 1#64) ∨
     (sliceBytes? img.text off 3 = some zeroX64Bytes ∧
      rc = 0#64))

private def miniX64Sem : NativeSem :=
  NativeSem.ofExec .x86_64 miniX64Safe miniX64Exec

/-- Helper proving `sampleImg.WellFormed miniX64Sem` for `"inc"` on any scratch-valid `abi`. -/
private theorem sampleImg_wellFormed_inc (abi : NativeAbi)
    (hscr : abi.scratchWellFormed = true) :
    sampleImg.WellFormed miniX64Sem "inc" abi := by
  refine ⟨rfl, ⟨0, rfl, by decide⟩, hscr⟩

/-! ### 2a. Immediate Argument (`lea rax, [rdi + 1]; ret` on `41` and `2^64 - 1`) -/

private def emptyDom : NativeDom := fun ins => ins.isEmpty

private theorem incImm41Abi_wellFormed (n : Nat) : incImm41Abi.wellFormed n = true := by
  simp [incImm41Abi, NativeAbi.wellFormed, NativeAbi.ofArgs]

private theorem sampleImg_spec_incImm41 :
    sampleImg.Spec miniX64Sem emptyDom "inc" incImm41Abi (fun _ rc => rc = 42#64) := by
  refine ⟨sampleImg_wellFormed_inc incImm41Abi (by decide), ?_, ?_, ?_, ?_⟩
  · intro ins _; exact incImm41Abi_wellFormed ins.size
  · refine ⟨rfl, 0, rfl, Or.inl ⟨by decide, fun ins _ => ⟨incImm41Abi_wellFormed ins.size, rfl⟩⟩⟩
  · intro ins _
    exact ⟨42#64, rfl, incImm41Abi_wellFormed ins.size, 0, rfl,
      Or.inl ⟨by decide, 41#64, rfl, by decide⟩⟩
  · intro ins rc _ hex
    rcases hex with ⟨_, _, off, hoff, hinc | hzero⟩
    · have h0 : off = 0 := Option.some.inj hoff.symm
      subst h0
      rcases hinc.2 with ⟨rdi, hrdi, hrc⟩
      have hv : rdi = 41#64 := Option.some.inj hrdi.symm
      subst hv
      exact hrc
    · have h0 : off = 0 := Option.some.inj hoff.symm
      subst h0
      exact absurd hzero.1 (by decide)

private def incImm41Proc : VerifiedProc where
  sem := miniX64Sem
  image := sampleImg
  domOk := emptyDom
  entry := "inc"
  abi := incImm41Abi
  post := fun _ rc => rc = 42#64
  sound := sampleImg_spec_incImm41

theorem incImm41_returns_42 :
    sampleImg.Returns miniX64Sem "inc" incImm41Abi #[] 42#64 := by
  apply NativeSem.returns_of_ofExec
  exact ⟨rfl, by decide, 0, rfl, Or.inl ⟨by decide, 41#64, rfl, by decide⟩⟩

theorem incImm41_post_42 : incImm41Proc.post #[] 42#64 :=
  incImm41Proc.post_of_returns (by decide) incImm41_returns_42

/-- Wraparound mod `2^64`: `lea rax, [rdi + 1]; ret` on `rdi = 2^64 - 1` returns `0#64`. -/
theorem incImmMax_returns_0 :
    sampleImg.Returns miniX64Sem "inc" incImmMaxAbi #[] 0#64 := by
  apply NativeSem.returns_of_ofExec
  exact ⟨rfl, by decide, 0, rfl,
    Or.inl ⟨by decide, (UInt64.ofNat (2 ^ 64 - 1)).toBitVec, rfl, by decide⟩⟩

/-! ### 2b. Read-Only Input Length + 64 KiB Mutable Scratch Buffer (`incLenScratchAbi`) -/

private def oneInputDom : NativeDom :=
  incLenScratchAbi.guardDom (fun ins => decide (ins.size = 1))

private def incLenPost : NativePost :=
  fun ins rc => ∃ bs, ins = #[bs] ∧ rc = BitVec.ofNat 64 bs.length + 1#64

private theorem ins_eq_singleton_of_oneInputDom {ins : NativeInputs}
    (hdom : oneInputDom ins = true) :
    ∃ bs, ins = #[bs] := by
  have hsz : ins.size = 1 := by
    have hx := NativeAbi.extra_of_guardDom hdom
    simpa [decide_eq_true_eq] using hx
  cases ins with
  | mk l =>
    cases l with
    | nil => simp at hsz
    | cons a t =>
      cases t with
      | nil => exact ⟨a, rfl⟩
      | cons _ _ => simp at hsz

private theorem sampleImg_spec_incLen :
    sampleImg.Spec miniX64Sem oneInputDom "inc" incLenScratchAbi incLenPost := by
  refine ⟨sampleImg_wellFormed_inc incLenScratchAbi (by decide),
    fun _ h => NativeAbi.wellFormed_of_guardDom h, ?_, ?_, ?_⟩
  · refine ⟨rfl, 0, rfl, Or.inl ⟨by decide, fun ins hdom => ?_⟩⟩
    rcases ins_eq_singleton_of_oneInputDom hdom with ⟨bs, rfl⟩
    exact ⟨NativeAbi.wellFormed_of_guardDom hdom, by simp [arg0Val?, incLenScratchAbi]⟩
  · intro ins hdom
    rcases ins_eq_singleton_of_oneInputDom hdom with ⟨bs, rfl⟩
    refine ⟨BitVec.ofNat 64 bs.length + 1#64, rfl,
      NativeAbi.wellFormed_of_guardDom hdom, 0, rfl,
      Or.inl ⟨by decide, BitVec.ofNat 64 bs.length, ?_, rfl⟩⟩
    simp [arg0Val?, incLenScratchAbi]
  · intro ins rc hdom hex
    rcases ins_eq_singleton_of_oneInputDom hdom with ⟨bs, rfl⟩
    rcases hex with ⟨_, _, off, hoff, hinc | hzero⟩
    · have h0 : off = 0 := Option.some.inj hoff.symm
      subst h0
      rcases hinc.2 with ⟨rdi, hrdi, hrc⟩
      simp [arg0Val?, incLenScratchAbi] at hrdi
      exact ⟨bs, rfl, hrdi ▸ hrc⟩
    · have h0 : off = 0 := Option.some.inj hoff.symm
      subst h0
      exact absurd hzero.1 (by decide)

private def incLenProc : VerifiedProc where
  sem := miniX64Sem
  image := sampleImg
  domOk := oneInputDom
  entry := "inc"
  abi := incLenScratchAbi
  post := incLenPost
  sound := sampleImg_spec_incLen

/-- On 3-byte input `#[[10, 20, 12]]` (with 64 KiB scratch NOT in `ins`), `inc` returns `4#64`. -/
theorem incLen_returns_4 :
    sampleImg.Returns miniX64Sem "inc" incLenScratchAbi #[[10, 20, 12]] 4#64 := by
  apply NativeSem.returns_of_ofExec
  refine ⟨rfl, by decide, 0, rfl, Or.inl ⟨by decide, 3#64, ?_, by decide⟩⟩
  simp [arg0Val?, incLenScratchAbi]

theorem incLen_post_4 : incLenPost #[[10, 20, 12]] 4#64 :=
  incLenProc.post_of_returns (by decide) incLen_returns_4

theorem incLen_nonVacuous : incLenProc.NonVacuous :=
  incLenProc.nonVacuous_of_domOk (ins := #[[10, 20, 12]]) (by decide)

theorem incLen_not_vacuous :
    ¬ incLenProc.image.Spec incLenProc.sem incLenProc.domOk incLenProc.entry incLenProc.abi
        (fun _ _ => False) :=
  VerifiedProc.not_vacuous_of_nonVacuous incLen_nonVacuous

theorem incLen_post_witness :
    ∃ ins rc, incLenProc.domOk ins = true ∧ incLenProc.post ins rc :=
  VerifiedProc.post_witness_of_nonVacuous incLen_nonVacuous

/-- Second entry point `"zero"` at offset `5` (`31 c0 c3`, `xor eax, eax; ret`) returns `0#64`. -/
theorem zero_returns_0 :
    sampleImg.Returns miniX64Sem "zero" zeroAbi #[] 0#64 := by
  apply NativeSem.returns_of_ofExec
  exact ⟨rfl, by decide, 5, rfl, Or.inr ⟨by decide, rfl⟩⟩

/-! ## 3. `domOk` Out-of-Domain Guard & Per-Input Consistency Test -/

/-- Restricted input domain: single read-only buffer of length `≤ 4` bytes. -/
private def boundedLenDom : NativeDom :=
  incLenScratchAbi.guardDom fun ins =>
    match ins[0]? with
    | some bs => decide (ins.size = 1 ∧ bs.length ≤ 4)
    | none => false

private def inDomInput : NativeInputs := #[[10, 20, 12]]
private def outDomOversized : NativeInputs := #[[1, 2, 3, 4, 5]]
private def outDomEmpty : NativeInputs := #[]

#guard boundedLenDom inDomInput == true
#guard boundedLenDom outDomOversized == false
#guard boundedLenDom outDomEmpty == false

/-- In-domain consistency: for `inDomInput` (`boundedLenDom inDomInput = true`),
`Spec ... (fun ins' _ => ins' ≠ inDomInput)` is UNPROVABLE, closing the `False`-equivalence
hazard on every `domOk`-admitted input. -/
theorem boundedLenDom_inDom_consistent :
    ¬ sampleImg.Spec miniX64Sem boundedLenDom "inc" incLenScratchAbi
        (fun ins' _ => ins' ≠ inDomInput) :=
  CodeImage.domOk_consistent (by decide)

/-- Out-of-domain hazard demonstration: because `outDomOversized` has `boundedLenDom = false`,
`Spec ... boundedLenDom ... (fun ins' _ => ins' ≠ outDomOversized)` IS provable!
This is why `CodeImage.post_of_returns` MUST require `hdom : domOk ins = true` (and why the
`MetaM` hook MUST check `domOk ins = true` in the kernel before minting). -/
theorem boundedLenDom_excludes_outDomOversized :
    sampleImg.Spec miniX64Sem boundedLenDom "inc" incLenScratchAbi
      (fun ins' _ => ins' ≠ outDomOversized) := by
  have hsub : ∀ ins, boundedLenDom ins = true → oneInputDom ins = true := by
    intro ins hdom
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := NativeAbi.extra_of_guardDom hdom
    unfold oneInputDom NativeAbi.guardDom
    cases h0 : ins[0]? with
    | none => simp [h0] at hex
    | some bs =>
      simp only [h0, decide_eq_true_eq] at hex
      rw [hex.1] at hwf
      simp [hwf, hex.1]
  refine ⟨sampleImg_wellFormed_inc incLenScratchAbi (by decide),
    fun _ h => NativeAbi.wellFormed_of_guardDom h, ?_, ?_, ?_⟩
  · refine ⟨rfl, 0, rfl, Or.inl ⟨by decide, fun ins hdom => ?_⟩⟩
    rcases ins_eq_singleton_of_oneInputDom (hsub ins hdom) with ⟨bs, rfl⟩
    exact ⟨NativeAbi.wellFormed_of_guardDom hdom, by simp [arg0Val?, incLenScratchAbi]⟩
  · intro ins hdom
    rcases ins_eq_singleton_of_oneInputDom (hsub ins hdom) with ⟨bs, rfl⟩
    refine ⟨BitVec.ofNat 64 bs.length + 1#64, rfl,
      NativeAbi.wellFormed_of_guardDom hdom, 0, rfl,
      Or.inl ⟨by decide, BitVec.ofNat 64 bs.length, ?_, rfl⟩⟩
    simp [arg0Val?, incLenScratchAbi]
  · intro ins _ hdom _ heq
    subst heq
    exact absurd hdom (by decide)

/-! ## 4. Nondeterminism Soundness Test (2-Outcome Relational `exec`) -/

/-- Exact x86-64 bytes for `mov rax, rdi; shr rax, 12; and eax, 1; ret`:
returns the parity bit of the 4 KiB page index of `rdi`, which is genuinely nondeterministic
(`0#64` or `1#64`) under ASLR when `rdi = .ptr 0`. -/
private def pageParityBytes : List UInt8 :=
  [0x48, 0x89, 0xf8, 0x48, 0xc1, 0xe8, 0x0c, 0x83, 0xe0, 0x01, 0xc3]

private def nondetImg : CodeImage :=
  { arch := .x86_64
    text := ByteArray.mk pageParityBytes.toArray
    entries := [("page_parity", 0)] }

private def nondetAbi : NativeAbi :=
  { args := #[.ptr 0], scratch := #[4096] }

private def nondetDom : NativeDom :=
  nondetAbi.guardDom (fun ins => decide (ins.size = 1))

private def nondetSafe (img : CodeImage) (entry : String) (abi : NativeAbi)
    (domOk : NativeDom) : Prop :=
  img.arch = .x86_64 ∧
  abi.args[0]? = some (.ptr 0) ∧
  (∃ off, img.entry? entry = some off ∧ sliceBytes? img.text off 11 = some pageParityBytes) ∧
  (∀ ins, domOk ins = true → abi.wellFormed ins.size = true)

/-- Relational (nondeterministic) operational semantics: on every valid input, BOTH `0#64`
and `1#64` are reachable return values depending on the host's ASLR page address for `rdi`. -/
private def nondetExec (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) : Prop :=
  img.arch = .x86_64 ∧
  abi.args[0]? = some (.ptr 0) ∧
  abi.wellFormed ins.size = true ∧
  (∃ off, img.entry? entry = some off ∧ sliceBytes? img.text off 11 = some pageParityBytes) ∧
  (rc = 0#64 ∨ rc = 1#64)

private def nondetSem : NativeSem :=
  NativeSem.ofExec .x86_64 nondetSafe nondetExec

private def bitPost : NativePost := fun _ rc => rc = 0#64 ∨ rc = 1#64

private theorem nondetImg_spec_bit :
    nondetImg.Spec nondetSem nondetDom "page_parity" nondetAbi bitPost := by
  refine ⟨⟨rfl, ⟨0, rfl, by decide⟩, by decide⟩,
    fun _ h => NativeAbi.wellFormed_of_guardDom h, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, ⟨0, rfl, by decide⟩, fun _ h => NativeAbi.wellFormed_of_guardDom h⟩
  · intro ins hdom
    exact ⟨0#64, rfl, rfl, NativeAbi.wellFormed_of_guardDom hdom,
      ⟨0, rfl, by decide⟩, Or.inl rfl⟩
  · intro _ _ _ hex
    exact hex.2.2.2.2

private def nondetProc : VerifiedProc where
  sem := nondetSem
  image := nondetImg
  domOk := nondetDom
  entry := "page_parity"
  abi := nondetAbi
  post := bitPost
  sound := nondetImg_spec_bit

/-- Both `0#64` and `1#64` are simultaneously consistent `Returns` outcomes on `#[[1, 2]]`
without deriving `False` or `0#64 = 1#64`. -/
theorem nondet_both_outcomes_consistent :
    (0#64 : BitVec 64) ≠ 1#64 ∧
    nondetImg.Returns nondetSem "page_parity" nondetAbi #[[1, 2]] 0#64 ∧
    nondetImg.Returns nondetSem "page_parity" nondetAbi #[[1, 2]] 1#64 ∧
    bitPost #[[1, 2]] 0#64 ∧ bitPost #[[1, 2]] 1#64 :=
  NativeSem.ofExec_nondet_consistent nondetImg_spec_bit (by decide) (by decide)
    ⟨rfl, rfl, by decide, ⟨0, rfl, by decide⟩, Or.inl rfl⟩
    ⟨rfl, rfl, by decide, ⟨0, rfl, by decide⟩, Or.inr rfl⟩

/-- `Spec` cannot falsely claim deterministic output `0#64` for `nondetProc`. -/
theorem nondet_not_always_0 :
    ¬ nondetImg.Spec nondetSem nondetDom "page_parity" nondetAbi (fun _ rc => rc = 0#64) := by
  intro hdet
  have h1 : nondetImg.Returns nondetSem "page_parity" nondetAbi #[[1, 2]] 1#64 :=
    nondet_both_outcomes_consistent.2.2.1
  have heq : (1#64 : BitVec 64) = 0#64 := CodeImage.post_of_returns hdet (by decide) h1
  exact absurd heq (by decide)

/-- `Spec` cannot falsely claim deterministic output `1#64` for `nondetProc`. -/
theorem nondet_not_always_1 :
    ¬ nondetImg.Spec nondetSem nondetDom "page_parity" nondetAbi (fun _ rc => rc = 1#64) := by
  intro hdet
  have h0 : nondetImg.Returns nondetSem "page_parity" nondetAbi #[[1, 2]] 0#64 :=
    nondet_both_outcomes_consistent.2.1
  have heq : (0#64 : BitVec 64) = 1#64 := CodeImage.post_of_returns hdet (by decide) h0
  exact absurd heq (by decide)

/-! ## 5. Weakening, Refinement (`mono_sem`), & `returns_iff_forall_spec_ofExec` -/

theorem incLen_weakened_size :
    (incLenProc.weaken (Q := fun ins _ => ins.size = 1) (by
      intro ins _ _ ⟨bs, hins, _⟩
      simp [hins])).post #[[10, 20, 12]] 4#64 :=
  (incLenProc.weaken (Q := fun ins _ => ins.size = 1) (by
    intro ins _ _ ⟨bs, hins, _⟩
    simp [hins])).post_of_returns (by decide) incLen_returns_4

/-- Narrowing `nondetExec` to outcome `0#64` lifts `Spec` covariantly (`Spec.mono_sem`)
and transports `Returns` contravariantly (`Returns.mono_sem`). -/
private def narrowNondetExec (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) : Prop :=
  nondetExec img entry abi ins rc ∧ rc = 0#64

private def narrowNondetSem : NativeSem :=
  NativeSem.ofExec .x86_64 nondetSafe narrowNondetExec

private theorem nondet_to_narrow_wp (P : NativePost)
    (h : nondetSem.wp nondetImg "page_parity" nondetAbi nondetDom P) :
    narrowNondetSem.wp nondetImg "page_parity" nondetAbi nondetDom P := by
  refine ⟨h.1, ?_, fun ins rc hdom hx => h.2.2 ins rc hdom hx.1⟩
  intro ins hdom
  exact ⟨0#64, ⟨rfl, rfl, h.1.2.2.2 ins hdom, h.1.2.2.1, Or.inl rfl⟩, rfl⟩

theorem narrow_spec_of_mono_sem :
    nondetImg.Spec narrowNondetSem nondetDom "page_parity" nondetAbi bitPost :=
  CodeImage.Spec.mono_sem (sem₁ := nondetSem) (sem₂ := narrowNondetSem)
    rfl nondet_to_narrow_wp nondetImg_spec_bit

theorem wide_returns_of_narrow_mono_sem :
    nondetImg.Returns nondetSem "page_parity" nondetAbi #[[1, 2]] 0#64 := by
  have hnarrow :
      nondetImg.Returns narrowNondetSem "page_parity" nondetAbi #[[1, 2]] 0#64 :=
    ⟨⟨rfl, rfl, by decide, ⟨0, rfl, by decide⟩, Or.inl rfl⟩, rfl⟩
  exact CodeImage.Returns.mono_sem (sem₁ := nondetSem) (sem₂ := narrowNondetSem)
    (fun h => h.1) hnarrow

/-- On `domOk`-valid inputs, operational `Returns` coincides with `∀ Q, Spec ... Q → Q ins rc`. -/
theorem incLen_returns_iff_forall_spec (rc : BitVec 64) :
    sampleImg.Returns miniX64Sem "inc" incLenScratchAbi #[[10, 20, 12]] rc ↔
      ∀ Q, sampleImg.Spec miniX64Sem oneInputDom "inc" incLenScratchAbi Q →
        Q #[[10, 20, 12]] rc :=
  NativeSem.returns_iff_forall_spec_ofExec
    (sampleImg_spec_incLen.mono fun _ _ _ _ => trivial) (by decide)

#print axioms LeanQbe.T.Native.CodeImage.post_of_returns
#print axioms LeanQbe.T.Native.CodeImage.domOk_consistent
#print axioms LeanQbe.T.Native.VerifiedProc.post_of_returns
#print axioms LeanQbeTest.T.NativeSpecTest.incImm41_post_42
#print axioms LeanQbeTest.T.NativeSpecTest.incLen_post_4
#print axioms LeanQbeTest.T.NativeSpecTest.boundedLenDom_inDom_consistent
#print axioms LeanQbeTest.T.NativeSpecTest.boundedLenDom_excludes_outDomOversized
#print axioms LeanQbeTest.T.NativeSpecTest.nondet_both_outcomes_consistent
#print axioms LeanQbeTest.T.NativeSpecTest.wide_returns_of_narrow_mono_sem

end LeanQbeTest.T.NativeSpecTest
