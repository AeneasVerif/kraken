module

public import LeanQbeAttest
import LeanQbe.T.WPLemmas
meta import LeanQbeAttest

/-!
# Toy Unit, Images, Procedures and Test Harness for the Attestation Hook (`AttestToy`)

Shared by the test modules under `attest/Test/`. Everything is `@[expose] public`: the hook
reads procedures and realizations through kernel WHNF in the caller's environment, so the test
modules that import this one need the definitions' bodies. Nothing here is compiled-evaluated.

1. Toy unit (`toy_id(x) = x`, `toy_seven() = 7`), the toy pinned family `toySemOf`, and one
   generic realization builder (`toyReal`).
2. Images as `Nat` literals, with real machine code for x86-64 and AArch64: good code, a second
   good image, and a trapping image (`ud2` / `udf`) that kills the process if a rejected call
   ever reaches execution.
3. Six procedures over two entry points (`.len`, `.imm`, `.ptr`, `.scratchLen`, no argument,
   and a custom non-default domain).
4. Test harness: `expectRc`, `expectReject`, and the tactic `toy_attest`.
-/

set_option autoImplicit false

namespace AttestTest

@[expose] public section

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.Attest

/-! ## 1. Toy Unit, Toy Pinned Family, Generic Realization -/

/-- `toy_id(x) = x`. -/
def toyIdFn : Fn := ⟨"toy_id", [i64], [i64], fun _ _ xs => .ret (.var xs.1, ())⟩

/-- `toy_seven() = 7`. -/
def toySevenFn : Fn := ⟨"toy_seven", [], [i64], fun _ _ _ => .ret (.imm 7#64, ())⟩

def toyMod : Module := ⟨[toyIdFn, toySevenFn], [], []⟩

def toyEnv : Env := fun _ _ _ _ _ _ _ => False

theorem toyModOk : ModuleOk toyEnv toyMod :=
  Module.moduleOk_of_checkAcyclic (by decide)
    (fun fn hfn => by
      simp only [toyMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
      rcases hfn with rfl | rfl
      · exact fun V₁ V₂ _ _ (xs₁ : Tup V₁ [i64]) (xs₂ : Tup V₂ [i64]) =>
          .ret (.cons (.var (List.mem_cons_self : (⟨i64, xs₁.1, xs₂.1⟩ : (t : Ty) × _ × _) ∈ _))
            .nil)
      · exact fun _ _ _ _ _ _ => .ret (.cons (.imm _) .nil))
    (fun _ _ _ _ _ _ h => h.elim)

def toyUnit : QbeUnit := ⟨toyMod, toyEnv, toyModOk⟩

/-- What the two toy entry points compute from their register arguments. -/
def toyRun (entry : String) (args : List (BitVec 64)) (rc : BitVec 64) : Prop :=
  (entry = "toy_id" ∧ ∃ a, args = [a] ∧ rc = a) ∨
  (entry = "toy_seven" ∧ args = [] ∧ rc = 7#64)

/-- Toy machine for the image `img0`: a run of `entry` happens on ANY conforming arena (the
loader chooses where the buffers live). -/
def toyExec (img0 img : CodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (rc : BitVec 64) : Prop :=
  img = img0 ∧ ∃ (inBufs scrBufs : List (BitVec 64 × List UInt8)) (m : Mem 64),
    ArenaMatchesInputs inBufs ins ∧ ArenaMatchesScratch scrBufs abi.scratch ∧
    ArenaNoWrap inBufs ∧ ArenaNoWrap scrBufs ∧ (arenaMem inBufs ⋆ arenaMem scrBufs) m ∧
    toyRun entry (abi.args.toList.map (evalNativeArg inBufs scrBufs)) rc

/-- The toy "pinned family": the host parameter is the image the toy machine runs. The tests
pin this constant in place of `Amd64.Native.pinnedSem` / `Arm64.Native.pinnedSem`. -/
def toySemOf (img0 : CodeImage) : NativeSem :=
  NativeSem.ofExec img0.arch (fun _ _ _ _ => True) (toyExec img0)

/-- A second family, not definitionally equal to `toySemOf`: nothing is realized against it. -/
def otherSemOf (img0 : CodeImage) : NativeSem :=
  NativeSem.ofExec img0.arch (fun _ _ _ _ => True) (fun _ _ _ _ _ => False)

theorem toy_body_run {fn : Sym} {args : List NativeArg}
    {body : Func (nativeSig args) [i64]}
    (hmem : (⟨fn, nativeSig args, [i64], body⟩ : Fn) ∈ toyMod.fns)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) :
    (∃ rc, toyRun fn (args.map (evalNativeArg inBufs scrBufs)) rc) ∧
    ∀ (m : Mem 64) (Q : BitVec 64 → Prop),
      Func.wp toyEnv body (nativeArgs inBufs scrBufs args) m (fun rets _ => Q rets.1)
        (fun _ _ _ _ => False) →
      ∀ rc, toyRun fn (args.map (evalNativeArg inBufs scrBufs)) rc → Q rc := by
  match args, body, hmem with
  | [], body, hmem =>
    simp only [toyMod, toyIdFn, toySevenFn, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · cases h
    · cases h
      refine ⟨⟨7#64, Or.inr ⟨rfl, rfl, rfl⟩⟩, fun m Q hwp rc hrun => ?_⟩
      rcases hrun with ⟨h, _⟩ | ⟨_, _, rfl⟩
      · exact absurd h (by decide)
      · simpa [Func.wp, vals, Arg.val] using hwp
  | [a], body, hmem =>
    simp only [toyMod, toyIdFn, toySevenFn, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · cases h
      refine ⟨⟨_, Or.inl ⟨rfl, _, rfl, rfl⟩⟩, fun m Q hwp rc hrun => ?_⟩
      rcases hrun with ⟨_, a', ha', rfl⟩ | ⟨h, _⟩
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha'
        subst ha'
        simpa [Func.wp, vals, Arg.val, nativeArgs] using hwp
      · exact absurd h (by decide)
    · cases h
  | _ :: _ :: _, body, hmem =>
    simp only [toyMod, toyIdFn, toySevenFn, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> cases h

/-- The statement of `Realization.lift` for the toy family at image `img`. -/
abbrev LiftTy (img : CodeImage) (exports : List Sym) : Prop :=
  ∀ {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost},
    fn ∈ exports → QbeCallSpec toyUnit fn abi dom post → img.Spec (toySemOf img) dom fn abi post

/-- **Generic toy lift**: for any image with in-bounds entries for `exports`, every
`QbeCallSpec` of an exported toy function is a machine-level `CodeImage.Spec`. -/
theorem toy_lift {img : CodeImage} {exports : List Sym}
    (hentry : ∀ fn ∈ exports, ∃ off, img.entry? fn = some off ∧ off < img.text.size) :
    LiftTy img exports := by
  intro fn abi dom post hfn h
  have hscr := h.scratchWellFormed
  obtain ⟨body, hmem, _, harena, hwp⟩ := h
  refine ⟨⟨rfl, hentry fn hfn, hscr⟩,
    fun ins hd => NativeAbi.wellFormed_of_guardDom (harena ins hd), trivial,
    fun ins hd => ?_, fun ins rc hd hex => ?_⟩
  · obtain ⟨inBufs, scrBufs, m, hin, hsc, hnwi, hnws, hm⟩ :=
      exists_arena_of_nativeArenaDom (Nat.le_refl _) (harena ins hd)
    obtain ⟨rc, hrun⟩ := (toy_body_run hmem inBufs scrBufs).1
    exact ⟨rc, rfl, inBufs, scrBufs, m, hin, hsc, hnwi, hnws, hm, hrun⟩
  · obtain ⟨_, inBufs, scrBufs, m, hin, hsc, hnwi, hnws, hm, hrun⟩ := hex
    exact (toy_body_run hmem inBufs scrBufs).2 m (post ins)
      (hwp ins hd inBufs scrBufs hin hsc hnwi hnws m hm) rc hrun

/-- A toy realization from an image and a proof of its `lift` field (the negative tests pass
`sorryAx`, an axiom, a free variable or a metavariable here). -/
def realOfLift (img : CodeImage) (exports : List Sym) (lift : LiftTy img exports) :
    Realization toySemOf toyUnit :=
  ⟨img, img, exports, lift⟩

/-- A toy realization of a `Nat`-literal image, validated in the kernel by `checkValidNat`. -/
def toyReal (arch : NativeArch) (n len : Nat) (entries : List (String × Nat))
    (exports : List Sym) (h : CodeImage.checkValidNat n len entries exports = true) :
    Realization toySemOf toyUnit :=
  realOfLift (CodeImage.ofNat arch n entries) exports <| toy_lift fun _ hfn => by
    obtain ⟨off, hoff, hlt⟩ := CodeImage.checkValidNat_entry (arch := arch) h hfn
    exact ⟨off, hoff, (CodeImage.checkValidNat_spec (arch := arch) h).1 ▸ hlt⟩

/-! ## 2. Images -/

def toyEntries : List (String × Nat) := [("toy_id", 0), ("toy_seven", 4)]

def toyExports : List Sym := ["toy_id", "toy_seven"]

/-- x86-64: `toy_id` = `mov rax, rdi; ret`, `toy_seven` = `mov eax, 7; ret`. -/
def goodX64Text : Nat := 0x01c300000007b8c3f88948

/-- AArch64: `toy_id` = `ret`, `toy_seven` = `mov x0, #7; ret`. -/
def goodArm64Text : Nat := 0x01d65f03c0d28000e0d65f03c0

#guard (decodeByteArray goodX64Text).data ==
  #[0x48, 0x89, 0xf8, 0xc3, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]
#guard (decodeByteArray goodArm64Text).data ==
  #[0xc0, 0x03, 0x5f, 0xd6, 0xe0, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]

def goodX64 : Realization toySemOf toyUnit :=
  toyReal .x86_64 goodX64Text 10 toyEntries toyExports (by decide)

def goodArm64 : Realization toySemOf toyUnit :=
  toyReal .aarch64 goodArm64Text 12 toyEntries toyExports (by decide)

/-- The same code followed by one `nop`: different content, hence a different mapping. -/
def good2X64 : Realization toySemOf toyUnit :=
  toyReal .x86_64 0x0190c300000007b8c3f88948 11 toyEntries toyExports (by decide)

def good2Arm64 : Realization toySemOf toyUnit :=
  toyReal .aarch64 0x01d503201fd65f03c0d28000e0d65f03c0 16 toyEntries toyExports (by decide)

/-- x86-64 trap image: `ud2` at every entry. Executing it kills the process with `SIGILL`. -/
def trapX64Text : Nat := 0x010b0f0b0f0b0f0b0f0b0f

/-- AArch64 trap image: `udf #0` at every entry. -/
def trapArm64Text : Nat := 0x01000000000000000000000000

def trapX64 : Realization toySemOf toyUnit :=
  toyReal .x86_64 trapX64Text 10 toyEntries toyExports (by decide)

def trapArm64 : Realization toySemOf toyUnit :=
  toyReal .aarch64 trapArm64Text 12 toyEntries toyExports (by decide)

/-- Trap images exporting `toy_id` only. -/
def trapIdOnlyX64 : Realization toySemOf toyUnit :=
  toyReal .x86_64 trapX64Text 10 toyEntries ["toy_id"] (by decide)

def trapIdOnlyArm64 : Realization toySemOf toyUnit :=
  toyReal .aarch64 trapArm64Text 12 toyEntries ["toy_id"] (by decide)

/-- Trap images as `CodeImage` constants (for `realOfLift`). -/
def trapImgX64 : CodeImage := CodeImage.ofNat .x86_64 trapX64Text toyEntries

def trapImgArm64 : CodeImage := CodeImage.ofNat .aarch64 trapArm64Text toyEntries

/-- A trap image whose text is a `ByteArray` literal instead of `decodeByteArray n`. -/
def rawImgX64 : CodeImage := ⟨.x86_64, ⟨#[0x0f, 0x0b, 0x0f, 0x0b, 0x0f, 0x0b]⟩, toyEntries⟩

def rawImgArm64 : CodeImage := ⟨.aarch64, ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩, toyEntries⟩

theorem raw_entry {img : CodeImage} (hent : img.entries = toyEntries)
    (hsz : 4 < img.text.size) :
    ∀ fn ∈ toyExports, ∃ off, img.entry? fn = some off ∧ off < img.text.size := by
  intro fn hfn
  simp only [toyExports, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl
  · exact ⟨0, by simp [CodeImage.entry?, hent, toyEntries], by omega⟩
  · exact ⟨4, by simp [CodeImage.entry?, hent, toyEntries], hsz⟩

def rawX64 : Realization toySemOf toyUnit :=
  realOfLift rawImgX64 toyExports (toy_lift (raw_entry rfl (by decide)))

def rawArm64 : Realization toySemOf toyUnit :=
  realOfLift rawImgArm64 toyExports (toy_lift (raw_entry rfl (by decide)))

/-! ## 3. Six Procedures over Two Entry Points -/

theorem snd_getD_of_matches {inBufs : List (BitVec 64 × List UInt8)}
    {ins : NativeInputs} (h : ArenaMatchesInputs inBufs ins) {i : Nat} (hi : i < ins.size) :
    (inBufs.getD i (0#64, [])).2 = ins.getD i [] := by
  obtain ⟨hlen, hget⟩ := h
  have hi' : i < inBufs.length := hlen ▸ hi
  have h1 : inBufs.getD i (0#64, []) = inBufs[i] := by simp [List.getD, hi']
  have h2 : ins.getD i [] = ins[i] := by simp [Array.getD, hi]
  rw [h1, h2, hget i hi]

theorem scr_getD_of_matches {scrBufs : List (BitVec 64 × List UInt8)}
    {scratch : ScratchSpec} (h : ArenaMatchesScratch scrBufs scratch) {j : Nat}
    (hj : j < scratch.size) :
    (scrBufs.getD j (0#64, [])).2 = List.replicate scratch[j] 0 := by
  obtain ⟨hlen, hget⟩ := h
  have hj' : j < scrBufs.length := hlen ▸ hj
  have h1 : scrBufs.getD j (0#64, []) = scrBufs[j] := by simp [List.getD, hj']
  rw [h1, hget j hj]

theorem size_pos_of_dom {abi : NativeAbi} {ins : NativeInputs}
    (h0 : abi.args[0]? = some (.len 0) ∨ abi.args[0]? = some (.ptr 0))
    (hdom : nativeArenaDom abi maxNativeArenaBytes ins = true) : 0 < ins.size := by
  have hwf := NativeAbi.wellFormed_of_guardDom hdom
  simp only [NativeAbi.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
  have hmem : ∀ a, abi.args[0]? = some a → a ∈ abi.args.toList := fun a ha => by
    have := Array.mem_of_getElem? ha
    simpa using this
  rcases h0 with h0 | h0
  · simpa using hwf.2 _ (hmem _ h0)
  · simpa using hwf.2 _ (hmem _ h0)

/-- `toy_id` called with the byte length of input buffer `0`. -/
def toyLenAbi : NativeAbi := NativeAbi.ofArgs #[.len 0]

def toyLenPost : NativePost := fun ins rc => rc = BitVec.ofNat 64 (ins.getD 0 []).length

theorem toyLen_wp {ins : NativeInputs}
    (hdom : nativeArenaDom toyLenAbi maxNativeArenaBytes ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} (hin : ArenaMatchesInputs inBufs ins)
    (m : Mem 64) :
    Func.wp toyUnit.env toyIdFn.body (nativeArgs inBufs scrBufs toyLenAbi.args.toList) m
      (fun rets _ => toyLenPost ins rets.1) (fun _ _ _ _ => False) := by
  have hpos : 0 < ins.size := size_pos_of_dom (Or.inl rfl) hdom
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val, toyLenPost]
  exact congrArg (fun bs : List UInt8 => BitVec.ofNat 64 bs.length) (snd_getD_of_matches hin hpos)

theorem toyLen_spec :
    QbeCallSpec toyUnit "toy_id" toyLenAbi (nativeArenaDom toyLenAbi) toyLenPost :=
  ⟨toyIdFn.body, List.mem_cons_self, by decide, fun _ h => h,
    fun _ hdom _ _ hin _ _ _ m _ => toyLen_wp hdom hin m⟩

def toyLenProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyLenAbi, dom := nativeArenaDom toyLenAbi
    post := toyLenPost, spec := toyLen_spec }

/-- A custom domain (not the default `nativeArenaDom`): input `0` has even length. The hook
checks it by plain kernel reduction of `dom insE`. -/
def toyEvenDom : NativeDom := fun ins =>
  nativeArenaDom toyLenAbi maxNativeArenaBytes ins && (ins.getD 0 []).length % 2 == 0

theorem toyEven_spec : QbeCallSpec toyUnit "toy_id" toyLenAbi toyEvenDom toyLenPost :=
  ⟨toyIdFn.body, List.mem_cons_self, by decide,
    fun _ h => (Bool.and_eq_true _ _ ▸ h : _ ∧ _).1,
    fun _ hdom _ _ hin _ _ _ m _ => toyLen_wp (Bool.and_eq_true _ _ ▸ hdom : _ ∧ _).1 hin m⟩

def toyEvenProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyLenAbi, dom := toyEvenDom
    post := toyLenPost, spec := toyEven_spec }

/-- `toy_id` called with a 64-bit immediate. -/
def toyImmAbi : NativeAbi := NativeAbi.ofArgs #[.imm 0xdeadbeefcafef00d]

theorem toyImm_spec :
    QbeCallSpec toyUnit "toy_id" toyImmAbi (nativeArenaDom toyImmAbi)
      (fun _ rc => rc = 0xdeadbeefcafef00d#64) := by
  refine ⟨toyIdFn.body, List.mem_cons_self, by decide, fun _ h => h,
    fun ins _ inBufs scrBufs _ _ _ _ m _ => ?_⟩
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val]
  rfl

def toyImmProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyImmAbi, dom := nativeArenaDom toyImmAbi
    post := fun _ rc => rc = 0xdeadbeefcafef00d#64, spec := toyImm_spec }

/-- `toy_id` called with the ADDRESS of input buffer `0`: the result depends on where the loader
places the arena. All the contract can say is that the buffer does not wrap around. -/
def toyPtrAbi : NativeAbi := NativeAbi.ofArgs #[.ptr 0]

def toyPtrPost : NativePost := fun ins rc => rc.toNat + (ins.getD 0 []).length < 2 ^ 64

theorem toyPtr_spec :
    QbeCallSpec toyUnit "toy_id" toyPtrAbi (nativeArenaDom toyPtrAbi) toyPtrPost := by
  refine ⟨toyIdFn.body, List.mem_cons_self, by decide, fun _ h => h,
    fun ins hdom inBufs scrBufs hin _ hnw _ m _ => ?_⟩
  have hpos : 0 < ins.size := size_pos_of_dom (Or.inr rfl) hdom
  have hi' : 0 < inBufs.length := hin.1 ▸ hpos
  have h1 : inBufs.getD 0 (0#64, []) = inBufs[0] := by simp [List.getD, hi']
  have hsnd : inBufs[0].2 = ins.getD 0 [] := by
    rw [← h1]; exact snd_getD_of_matches hin hpos
  have hnw0 := hnw inBufs[0] (List.getElem_mem hi')
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val, toyPtrPost]
  show (inBufs.getD 0 (0#64, [])).1.toNat + (ins.getD 0 []).length < 2 ^ 64
  rw [h1, ← hsnd]
  exact hnw0

def toyPtrProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyPtrAbi, dom := nativeArenaDom toyPtrAbi
    post := toyPtrPost, spec := toyPtr_spec }

/-- `toy_id` called with the size of scratch buffer `1` (of two). With input buffers present,
the loader index of that buffer is offset by the number of inputs. -/
def toyScrAbi : NativeAbi := NativeAbi.ofArgs #[.scratchLen 1] #[64, 4096]

theorem toyScr_spec :
    QbeCallSpec toyUnit "toy_id" toyScrAbi (nativeArenaDom toyScrAbi)
      (fun _ rc => rc = 4096#64) := by
  refine ⟨toyIdFn.body, List.mem_cons_self, by decide, fun _ h => h,
    fun ins _ inBufs scrBufs _ hsc _ _ m _ => ?_⟩
  have h := scr_getD_of_matches hsc (j := 1) (by decide)
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val]
  show BitVec.ofNat 64 (scrBufs.getD 1 (0#64, [])).2.length = 4096#64
  rw [h, List.length_replicate]
  rfl

def toyScrProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyScrAbi, dom := nativeArenaDom toyScrAbi
    post := fun _ rc => rc = 4096#64, spec := toyScr_spec }

/-- `toy_seven` with no arguments and one 64-byte scratch buffer. -/
def toySevenAbi : NativeAbi := NativeAbi.ofArgs #[] #[64]

theorem toySeven_spec :
    QbeCallSpec toyUnit "toy_seven" toySevenAbi (nativeArenaDom toySevenAbi)
      (fun _ rc => rc = 7#64) := by
  refine ⟨toySevenFn.body, List.mem_cons_of_mem _ List.mem_cons_self, by decide, fun _ h => h,
    fun ins _ inBufs scrBufs _ _ _ _ m _ => ?_⟩
  simp [Func.wp, toySevenFn, vals, Arg.val]

def toySevenProc : NativeProc :=
  { unit := toyUnit, fn := "toy_seven", abi := toySevenAbi, dom := nativeArenaDom toySevenAbi
    post := fun _ rc => rc = 7#64, spec := toySeven_spec }

/-- `toyLenProc` over the re-packaged unit `toyUnit.withBodies`: no toy realization has this
unit in its type. -/
def toyOtherUnitProc : NativeProc :=
  { unit := toyUnit.withBodies, fn := "toy_id", abi := toyLenAbi
    dom := nativeArenaDom toyLenAbi, post := toyLenPost
    spec := QbeCallSpec.ofIn (U := toyUnit.withBodies) toyLen_spec.toIn }

/-! ## 4. Test Harness -/

/-- Tactic: `toy_attest P` / `toy_attest P [b₀, b₁, ..]` runs the procedure `P` natively (on no
input buffer / on one input buffer with the given bytes) and closes the goal
`P.post (sizedInputs ..) rc` with the minted observation. -/
syntax (name := toyAttest) "toy_attest " ident (" [" num,* "]")? : tactic

meta section

open Lean Meta Elab Tactic LeanQbe.Native

/-- The test pin table: `toySemOf` on every host. -/
def toyPins : Arch → Option Name := fun _ => some ``toySemOf

/-- The constant for the host architecture (x86-64 unless the host is AArch64). -/
def host (x64 arm64 : Name) : Expr :=
  mkConst (if hostArch? == some .aarch64 then arm64 else x64)

/-- The constant for the OTHER architecture. -/
def nonHost (x64 arm64 : Name) : Expr := host arm64 x64

def bytes (bs : List UInt8) : ByteArray := ⟨bs.toArray⟩

/-- Run a call that must succeed with return word `want`; kernel-check the returned proof and
its type `proc.post (sizedInputs ..) want`. Returns the proof's type. -/
def expectRc (tag : String) (want : UInt64) (proc real : Expr) (inputs : Array ByteArray) :
    MetaM Expr := do
  let (rc, h) ← runAttestedWith toyPins proc real inputs
  unless rc == want do throwError "{tag}: expected {want}, got {rc}"
  let ty ← match Kernel.check ((← getEnv).setExporting false) {} h with
    | .ok ty => pure ty
    | .error ex =>
      throwError "{tag}: proof rejected by the kernel: {ex.toMessageData (← getOptions)}"
  let (``NativeProc.post_of_returns, #[p, _, rcE, _]) := h.getAppFnArgs
    | throwError "{tag}: unexpected proof shape"
  unless p == proc && (← isDefEq rcE (toExpr (BitVec.ofNat 64 want.toNat))) do
    throwError "{tag}: proof is about the wrong procedure or return word"
  unless ty.getAppFn.isConstOf ``NativeProc.post do throwError "{tag}: unexpected type {ty}"
  return ty

/-- Run a call that must be REJECTED with a message containing `needle`, without loading (hence
without executing) anything. Counts the rejection in `count`. -/
def expectReject (count : IO.Ref Nat) (tag needle : String) (act : MetaM (UInt64 × Expr)) :
    MetaM Unit := do
  let before ← loadedImages
  let msg? ← try
      let (rc, _) ← act
      pure (Sum.inl rc)
    catch ex => pure (Sum.inr (← ex.toMessageData.toString))
  match msg? with
  | .inl rc => throwError "{tag}: NOT rejected (returned {rc})"
  | .inr msg =>
    unless (msg.splitOn needle).length > 1 do
      throwError "{tag}: rejected for an unintended reason:\n{msg}"
    unless (← loadedImages) == before do
      throwError "{tag}: CRITICAL: an image was loaded during a rejected call"
    count.modify (· + 1)

@[tactic toyAttest] def elabToyAttest : Tactic := fun stx => do
  let proc ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let inputs : Array ByteArray :=
    if stx[2].isNone then #[]
    else #[⟨stx[2][1].getSepArgs.map fun n => (n.isNatLit?.getD 0).toUInt8⟩]
  let (_, h) ← runAttestedWith toyPins (mkConst proc) (host ``goodX64 ``goodArm64) inputs
  let goal ← getMainGoal
  unless ← isDefEq (← goal.getType) (← inferType h) do
    throwError "toy_attest: observed{indentExpr (← inferType h)}\nwhich does not close the goal"
  goal.assign h

end

end

end AttestTest
