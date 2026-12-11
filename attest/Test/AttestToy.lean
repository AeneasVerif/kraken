module

public import LeanQbeAttest
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbeAttest

/-!
# Toy Unit, Images, Procedures and Test Harness for the Attestation Hook (`AttestToy`)

Shared by the test modules under `attest/Test/`. Everything is `@[expose] public`: the hook
reads procedures and realizations through kernel WHNF in the caller's environment, so the test
modules that import this one need the definitions' bodies. Nothing here is compiled-evaluated.

1. Toy unit (`toy_id(x) = x`, `toy_seven() = 7`, `toy_write(p, v)` stores `i64` `v` at `p` and
   returns `v`), the toy pinned semantics `toySemX64` / `toySemArm64`, and one generic realization
   builder (`toyReal`).
2. Images as `Nat` literals, with real machine code for x86-64 and AArch64: good code, a second
   good image, and a trapping image (`ud2` / `udf`) that kills the process if a rejected call
   ever reaches execution.
3. Procedures over three entry points (`.len`, `.imm`, `.ptr`, `.scratchLen`, `.scratchPtr`,
   `outs := #[(0, 8)]`, no argument, and a custom non-default domain).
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

/-- `toy_write(p, v)` stores the 64-bit word `v` at `p` and returns `v`. -/
def toyWriteFn : Fn :=
  ⟨"toy_write", [i64, i64], [i64],
    fun _ _ xs => .store (t := i64) (.var xs.2.1) (.var xs.1) (.ret (.var xs.2.1, ()))⟩

def toyMod : Module := ⟨[toyIdFn, toySevenFn, toyWriteFn], [], [], []⟩

def toyEnv : Env := fun _ _ _ _ _ _ _ => False

theorem toyModOk : ModuleOk toyEnv toyMod :=
  Module.moduleOk_of_checkAcyclic (by decide)
    (fun fn hfn => by
      simp only [toyMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
      rcases hfn with rfl | rfl | rfl
      · exact fun V₁ V₂ _ _ (xs₁ : Tup V₁ [i64]) (xs₂ : Tup V₂ [i64]) =>
          .ret (.cons (.var (List.mem_cons_self : (⟨i64, xs₁.1, xs₂.1⟩ : (t : Ty) × _ × _) ∈ _))
            .nil)
      · exact fun _ _ _ _ _ _ => .ret (.cons (.imm _) .nil)
      · exact fun V₁ V₂ _ _ (xs₁ : Tup V₁ [i64, i64]) (xs₂ : Tup V₂ [i64, i64]) =>
          .store
            (.var (List.mem_cons_of_mem _ List.mem_cons_self :
              (⟨i64, xs₁.2.1, xs₂.2.1⟩ : (t : Ty) × _ × _) ∈ _))
            (.var (List.mem_cons_self : (⟨i64, xs₁.1, xs₂.1⟩ : (t : Ty) × _ × _) ∈ _))
            (.ret (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self)) .nil)))
    (fun _ _ _ _ _ _ h => h.elim)

def toyUnit : QbeUnit := ⟨toyMod, toyEnv, toyModOk⟩

/-- What the toy entry points compute from their register arguments and initial memory. -/
def toyRun (entry : String) (args : List (BitVec 64)) (m : Mem 64)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  (entry = "toy_id" ∧ ∃ a, args = [a] ∧ rc = a ∧ m' = m) ∨
  (entry = "toy_seven" ∧ args = [] ∧ rc = 7#64 ∧ m' = m) ∨
  (entry = "toy_write" ∧ ∃ p v, args = [p, v] ∧ rc = v ∧
    storeOk m i64 p ∧ m' = storeMem m i64 p v)

/-- Toy machine for architecture `arch`: a run of `entry` happens on ANY conforming arena (the
loader chooses where the buffers live) and reads back declared scratch slices from final memory. -/
def toyExec (arch : NativeArch) (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (obs : NativeObs) : Prop :=
  img.arch = arch ∧ ∃ (inBufs scrBufs : List (BitVec 64 × List UInt8)) (m m' : Mem 64),
    ArenaMatchesInputs inBufs ins ∧ ArenaMatchesScratch scrBufs abi.scratch ∧
    ArenaNoWrap inBufs ∧ ArenaNoWrap scrBufs ∧ (arenaMem inBufs ⋆ arenaMem scrBufs) m ∧
    toyRun entry (abi.args.toList.map (evalNativeArg inBufs scrBufs)) m obs.rc m' ∧
    ArenaReadsOuts m' scrBufs abi.outs obs.outs

/-- The toy host-free semantics per architecture. The tests pin `toySemX64` / `toySemArm64` in
place of `Amd64.Native.byteSem` / `Arm64.Native.byteSem`. -/
def toySem (arch : NativeArch) : NativeSem :=
  NativeSem.ofExec arch (fun _ _ _ _ => True) (toyExec arch)

def toySemX64 : NativeSem := toySem .x86_64
def toySemArm64 : NativeSem := toySem .aarch64

/-- Second semantics, not definitionally equal to `toySem*`: nothing is realized against them. -/
def otherSemX64 : NativeSem :=
  NativeSem.ofExec .x86_64 (fun _ _ _ _ => True) (fun _ _ _ _ _ => False)

def otherSemArm64 : NativeSem :=
  NativeSem.ofExec .aarch64 (fun _ _ _ _ => True) (fun _ _ _ _ _ => False)

theorem toy_body_run {fn : Sym} {args : List NativeArg}
    {body : Func (nativeSig args) [i64]}
    (hmem : (⟨fn, nativeSig args, [i64], body⟩ : Fn) ∈ toyMod.fns)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (m : Mem 64) (Q : BitVec 64 → Mem 64 → Prop)
    (hwp : Func.wp toyEnv body (nativeArgs inBufs scrBufs args) m
      (fun rets m' => Q rets.1 m') (fun _ _ _ _ => False)) :
    (∃ rc m', toyRun fn (args.map (evalNativeArg inBufs scrBufs)) m rc m' ∧ Q rc m') ∧
    ∀ rc m', toyRun fn (args.map (evalNativeArg inBufs scrBufs)) m rc m' → Q rc m' := by
  match args, body, hmem with
  | [], body, hmem =>
    simp only [toyMod, toyIdFn, toySevenFn, toyWriteFn,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> cases h
    have hq : Q 7#64 m := by simpa [Func.wp, vals, Arg.val] using hwp
    refine ⟨⟨7#64, m, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), hq⟩, fun rc m' hrun => ?_⟩
    rcases hrun with ⟨h, _⟩ | ⟨_, _, rfl, rfl⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact hq
    · exact absurd h (by decide)
  | [a], body, hmem =>
    simp only [toyMod, toyIdFn, toySevenFn, toyWriteFn,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> cases h
    have hq : Q (evalNativeArg inBufs scrBufs a) m := by
      simpa [Func.wp, vals, Arg.val, nativeArgs] using hwp
    refine ⟨⟨_, m, Or.inl ⟨rfl, _, rfl, rfl, rfl⟩, hq⟩, fun rc m' hrun => ?_⟩
    rcases hrun with ⟨_, a', ha', rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha'
      subst ha'; exact hq
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  | [a, b], body, hmem =>
    simp only [toyMod, toyIdFn, toySevenFn, toyWriteFn,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> cases h
    simp only [Func.wp, wp_store, wp_ret, vals, Arg.val, nativeArgs] at hwp
    obtain ⟨hok, hq⟩ := hwp
    refine ⟨⟨_, _, Or.inr (Or.inr ⟨rfl, _, _, rfl, rfl, hok, rfl⟩), hq⟩, fun rc m' hrun => ?_⟩
    rcases hrun with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, p', v', hargs, rfl, _, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      exact hq
  | _ :: _ :: _ :: _, body, hmem =>
    simp only [toyMod, toyIdFn, toySevenFn, toyWriteFn,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> cases h

/-- The statement of `Realization.lift` for the toy semantics at image `img`. -/
abbrev LiftTy (img : CodeImage) (exports : List Sym) : Prop :=
  ∀ {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost},
    fn ∈ exports → QbeCallSpec toyUnit fn abi dom post →
      img.Spec (toySem img.arch) dom fn abi post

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
    fun ins hd => ?_, fun ins obs hd hex => ?_⟩
  · obtain ⟨inBufs, scrBufs, m, hin, hsc, hnwi, hnws, hm⟩ :=
      exists_arena_of_nativeArenaDom (Nat.le_refl _) (harena ins hd)
    have hwp' := hwp ins hd inBufs scrBufs hin hsc hnwi hnws m hm
    obtain ⟨rc, m', hrun, outs, hreads, _⟩ :=
      (toy_body_run hmem inBufs scrBufs m
        (fun rc m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rc, outs⟩)
        hwp').1
    exact ⟨⟨rc, outs⟩, rfl, inBufs, scrBufs, m, m', hin, hsc, hnwi, hnws, hm, hrun, hreads⟩
  · obtain ⟨_, inBufs, scrBufs, m, m', hin, hsc, hnwi, hnws, hm, hrun, hreads⟩ := hex
    have hwp' := hwp ins hd inBufs scrBufs hin hsc hnwi hnws m hm
    obtain ⟨outs', hreads', hp⟩ :=
      (toy_body_run hmem inBufs scrBufs m
        (fun rc m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rc, outs⟩)
        hwp').2 obs.rc m' hrun
    have heq : outs' = obs.outs := hreads'.unique hreads
    rcases obs with ⟨rc, outs⟩
    dsimp only at heq ⊢
    rwa [← heq]

/-- A toy realization from an image and a proof of its `lift` field (the negative tests pass
`sorryAx`, an axiom, a free variable or a metavariable here). -/
def realOfLift (img : CodeImage) (exports : List Sym) (lift : LiftTy img exports) :
    Realization (toySem img.arch) toyUnit :=
  ⟨img, exports, lift⟩

/-- A toy realization of a `Nat`-literal image, validated in the kernel by `checkValidNat`. -/
def toyReal (arch : NativeArch) (n len : Nat) (entries : List (String × Nat))
    (exports : List Sym) (h : CodeImage.checkValidNat n len entries exports = true) :
    Realization (toySem arch) toyUnit :=
  realOfLift (CodeImage.ofNat arch n entries) exports <| toy_lift fun _ hfn => by
    obtain ⟨off, hoff, hlt⟩ := CodeImage.checkValidNat_entry (arch := arch) h hfn
    exact ⟨off, hoff, (CodeImage.checkValidNat_spec (arch := arch) h).1 ▸ hlt⟩

/-! ## 2. Images -/

def toyEntries : List (String × Nat) :=
  [("toy_id", 0), ("toy_seven", 4), ("toy_write", 12)]

def toyExports : List Sym := ["toy_id", "toy_seven", "toy_write"]

/-- x86-64: `toy_id` (0), `toy_seven` (4) + 2 `nop`s, `toy_write` (`mov [rdi], rsi`, 12). -/
def goodX64Text : Nat := 0x01c3f089483789489090c300000007b8c3f88948

/-- AArch64: `toy_id` (0), `toy_seven` (4), `toy_write` (`str x1, [x0]; mov x0, x1; ret`, 12). -/
def goodArm64Text : Nat := 0x01d65f03c0aa0103e0f9000001d65f03c0d28000e0d65f03c0

#guard (decodeByteArray goodX64Text).data ==
  #[0x48, 0x89, 0xf8, 0xc3, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3, 0x90, 0x90,
    0x48, 0x89, 0x37, 0x48, 0x89, 0xf0, 0xc3]
#guard (decodeByteArray goodArm64Text).data ==
  #[0xc0, 0x03, 0x5f, 0xd6, 0xe0, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6,
    0x01, 0x00, 0x00, 0xf9, 0xe0, 0x03, 0x01, 0xaa, 0xc0, 0x03, 0x5f, 0xd6]

def goodX64 : Realization toySemX64 toyUnit :=
  toyReal .x86_64 goodX64Text 19 toyEntries toyExports (by decide)

def goodArm64 : Realization toySemArm64 toyUnit :=
  toyReal .aarch64 goodArm64Text 24 toyEntries toyExports (by decide)

/-- The same code followed by one `nop`: different content, hence a different mapping. -/
def good2X64 : Realization toySemX64 toyUnit :=
  toyReal .x86_64 0x0190c3f089483789489090c300000007b8c3f88948 20 toyEntries toyExports (by decide)

def good2Arm64 : Realization toySemArm64 toyUnit :=
  toyReal .aarch64 0x01d503201fd65f03c0aa0103e0f9000001d65f03c0d28000e0d65f03c0 28
    toyEntries toyExports (by decide)

/-- x86-64 trap image: `ud2` at every entry. Executing it kills the process with `SIGILL`. -/
def trapX64Text : Nat := 0x010b0f0b0f0b0f0b0f0b0f0b0f0b0f0b0f0b0f0b0f

/-- AArch64 trap image: `udf #0` at every entry. -/
def trapArm64Text : Nat := 0x01000000000000000000000000000000000000000000000000

def trapX64 : Realization toySemX64 toyUnit :=
  toyReal .x86_64 trapX64Text 20 toyEntries toyExports (by decide)

def trapArm64 : Realization toySemArm64 toyUnit :=
  toyReal .aarch64 trapArm64Text 24 toyEntries toyExports (by decide)

/-- Trap images exporting `toy_id` only. -/
def trapIdOnlyX64 : Realization toySemX64 toyUnit :=
  toyReal .x86_64 trapX64Text 20 toyEntries ["toy_id"] (by decide)

def trapIdOnlyArm64 : Realization toySemArm64 toyUnit :=
  toyReal .aarch64 trapArm64Text 24 toyEntries ["toy_id"] (by decide)

/-- Trap images as `CodeImage` constants (for `realOfLift`). -/
def trapImgX64 : CodeImage := CodeImage.ofNat .x86_64 trapX64Text toyEntries

def trapImgArm64 : CodeImage := CodeImage.ofNat .aarch64 trapArm64Text toyEntries

/-- A trap image whose text is a `ByteArray` literal instead of `decodeByteArray n`. -/
def rawImgX64 : CodeImage := ⟨.x86_64, ⟨#[0x0f, 0x0b, 0x0f, 0x0b, 0x0f, 0x0b, 0x0f, 0x0b,
  0x0f, 0x0b, 0x0f, 0x0b, 0x0f, 0x0b]⟩, toyEntries⟩

def rawImgArm64 : CodeImage := ⟨.aarch64, ⟨Array.replicate 16 0⟩, toyEntries⟩

theorem raw_entry {img : CodeImage} (hent : img.entries = toyEntries)
    (hsz : 12 < img.text.size) :
    ∀ fn ∈ toyExports, ∃ off, img.entry? fn = some off ∧ off < img.text.size := by
  intro fn hfn
  simp only [toyExports, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl
  · exact ⟨0, by simp [CodeImage.entry?, hent, toyEntries], by omega⟩
  · exact ⟨4, by simp [CodeImage.entry?, hent, toyEntries], by omega⟩
  · exact ⟨12, by simp [CodeImage.entry?, hent, toyEntries], hsz⟩

def rawX64 : Realization toySemX64 toyUnit :=
  realOfLift rawImgX64 toyExports (toy_lift (raw_entry rfl (by decide)))

def rawArm64 : Realization toySemArm64 toyUnit :=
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
  · simpa using hwf.2.1 _ (hmem _ h0)
  · simpa using hwf.2.1 _ (hmem _ h0)

/-- `toy_id` called with the byte length of input buffer `0`. -/
def toyLenAbi : NativeAbi := NativeAbi.ofArgs #[.len 0]

def toyLenPost : NativePost := fun ins obs => obs.rc = BitVec.ofNat 64 (ins.getD 0 []).length

theorem toyLen_wp {ins : NativeInputs}
    (hdom : nativeArenaDom toyLenAbi maxNativeArenaBytes ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} (hin : ArenaMatchesInputs inBufs ins)
    (m : Mem 64) :
    Func.wp toyUnit.env toyIdFn.body (nativeArgs inBufs scrBufs toyLenAbi.args.toList) m
      (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs toyLenAbi.outs outs ∧
        toyLenPost ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  have hpos : 0 < ins.size := size_pos_of_dom (Or.inl rfl) hdom
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val, toyLenPost]
  exact ⟨#[], ArenaReadsOuts.empty,
    congrArg (fun bs : List UInt8 => BitVec.ofNat 64 bs.length) (snd_getD_of_matches hin hpos)⟩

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
      (fun _ obs => obs.rc = 0xdeadbeefcafef00d#64) := by
  refine ⟨toyIdFn.body, List.mem_cons_self, by decide, fun _ h => h,
    fun ins _ inBufs scrBufs _ _ _ _ m _ => ?_⟩
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val]
  exact ⟨#[], ArenaReadsOuts.empty, rfl⟩

def toyImmProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyImmAbi, dom := nativeArenaDom toyImmAbi
    post := fun _ obs => obs.rc = 0xdeadbeefcafef00d#64, spec := toyImm_spec }

/-- `toy_id` called with the ADDRESS of input buffer `0`: the result depends on where the loader
places the arena. All the contract can say is that the buffer does not wrap around. -/
def toyPtrAbi : NativeAbi := NativeAbi.ofArgs #[.ptr 0]

def toyPtrPost : NativePost := fun ins obs => obs.rc.toNat + (ins.getD 0 []).length < 2 ^ 64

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
  refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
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
      (fun _ obs => obs.rc = 4096#64) := by
  refine ⟨toyIdFn.body, List.mem_cons_self, by decide, fun _ h => h,
    fun ins _ inBufs scrBufs _ hsc _ _ m _ => ?_⟩
  have h := scr_getD_of_matches hsc (j := 1) (by decide)
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val]
  refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
  show BitVec.ofNat 64 (scrBufs.getD 1 (0#64, [])).2.length = 4096#64
  rw [h, List.length_replicate]
  rfl

def toyScrProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyScrAbi, dom := nativeArenaDom toyScrAbi
    post := fun _ obs => obs.rc = 4096#64, spec := toyScr_spec }

/-- `toy_seven` with no arguments and one 64-byte scratch buffer. -/
def toySevenAbi : NativeAbi := NativeAbi.ofArgs #[] #[64]

theorem toySeven_spec :
    QbeCallSpec toyUnit "toy_seven" toySevenAbi (nativeArenaDom toySevenAbi)
      (fun _ obs => obs.rc = 7#64) := by
  refine ⟨toySevenFn.body, List.mem_cons_of_mem _ List.mem_cons_self, by decide, fun _ h => h,
    fun ins _ inBufs scrBufs _ _ _ _ m _ => ?_⟩
  simp only [Func.wp, toySevenFn, wp_ret, vals, Arg.val]
  exact ⟨#[], ArenaReadsOuts.empty, trivial⟩

def toySevenProc : NativeProc :=
  { unit := toyUnit, fn := "toy_seven", abi := toySevenAbi, dom := nativeArenaDom toySevenAbi
    post := fun _ obs => obs.rc = 7#64, spec := toySeven_spec }

/-- `toy_write(scratchPtr 0, imm v)` writing 8 little-endian bytes to scratch buffer `0` and
declaring `outs := #[(0, 8)]` to read them back. -/
def toyWriteAbi (v : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .imm v] #[8] #[(0, 8)]

def toyWritePost (v : UInt64) : NativePost := fun _ obs =>
  obs.rc = v.toBitVec ∧ obs.outs = #[Int.toBytes 8 v.toBitVec.toInt]

theorem toyWrite_spec (v : UInt64) :
    QbeCallSpec toyUnit "toy_write" (toyWriteAbi v) (nativeArenaDom (toyWriteAbi v))
      (toyWritePost v) := by
  refine ⟨toyWriteFn.body, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by simp [toyWriteAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed,
      NativeAbi.outsWellFormed],
    fun _ h => h, fun ins _ inBufs scrBufs _ hsc _ _ m hm => ?_⟩
  obtain ⟨hlenS, hgetS⟩ := hsc
  rcases scrBufs with _ | ⟨⟨p, bs⟩, _ | ⟨_, _⟩⟩
  · cases hlenS
  · have hbs : bs = List.replicate 8 0 :=
      hgetS 0 (by simp [toyWriteAbi, NativeAbi.ofArgs])
    subst hbs
    have hz : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 0 := by decide
    have hcell : (cell64 p 0#64 ⋆ arenaMem inBufs) m := by
      rw [sep_comm]
      simpa only [arenaMem, sep_emp, cell64, hz] using hm
    have hst := store_cell64 v.toBitVec hcell
    simp only [Func.wp, toyWriteFn, wp_store, wp_ret, vals, Arg.val, toyWriteAbi,
      NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD]
    change storeOk m i64 p ∧ ∃ outs, ArenaReadsOuts (storeMem m i64 p v.toBitVec)
      [(p, List.replicate 8 0)] #[(0, 8)] outs ∧
      (v.toBitVec = v.toBitVec ∧ outs = #[Int.toBytes 8 v.toBitVec.toInt])
    refine ⟨hst.1, #[Int.toBytes 8 v.toBitVec.toInt], ?_, rfl, rfl⟩
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hlen8 : (Int.toBytes 8 v.toBitVec.toInt).length = 8 := Int.toBytes_length 8 _
    have hld := loadBytes_sep_At (by rw [hlen8]; decide) hst.2
    rw [hlen8] at hld
    simpa [List.getD] using hld
  · cases hlenS

def toyWriteProc : NativeProc :=
  { unit := toyUnit, fn := "toy_write", abi := toyWriteAbi 0x1122334455667788,
    dom := nativeArenaDom (toyWriteAbi 0x1122334455667788),
    post := toyWritePost 0x1122334455667788,
    spec := toyWrite_spec 0x1122334455667788 }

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

/-- The test pin table: `toySemX64` on x86-64, `toySemArm64` on AArch64. -/
def toyPins : Arch → Option Name
  | .x86_64 => some ``toySemX64
  | .aarch64 => some ``toySemArm64

/-- The constant for the host architecture (x86-64 unless the host is AArch64). -/
def host (x64 arm64 : Name) : Expr :=
  mkConst (if hostArch? == some .aarch64 then arm64 else x64)

/-- The constant for the OTHER architecture. -/
def nonHost (x64 arm64 : Name) : Expr := host arm64 x64

def bytes (bs : List UInt8) : ByteArray := ⟨bs.toArray⟩

/-- Run a call that must succeed with return word `want` and read-back outputs `wantOuts`;
kernel-check the returned proof and its type `proc.post (sizedInputs ..) obs`.
Returns the proof's type. -/
def expectRc (tag : String) (want : UInt64) (proc real : Expr) (inputs : Array ByteArray)
    (wantOuts : Array ByteArray := #[]) : MetaM Expr := do
  let (res, h) ← runAttestedWith toyPins proc real inputs
  unless res.rc == want do throwError "{tag}: expected {want}, got {res.rc}"
  unless res.outputs == wantOuts do throwError "{tag}: unexpected outputs"
  let ty ← match Kernel.check ((← getEnv).setExporting false) {} h with
    | .ok ty => pure ty
    | .error ex =>
      throwError "{tag}: proof rejected by the kernel: {ex.toMessageData (← getOptions)}"
  let (``NativeProc.post_of_returns, #[p, _, obsE, _]) := h.getAppFnArgs
    | throwError "{tag}: unexpected proof shape"
  let rcE := mkApp (mkConst ``NativeObs.rc) obsE
  unless p == proc && (← isDefEq rcE (toExpr (BitVec.ofNat 64 want.toNat))) do
    throwError "{tag}: proof is about the wrong procedure or return word"
  unless ty.getAppFn.isConstOf ``NativeProc.post do throwError "{tag}: unexpected type {ty}"
  return ty

/-- Run a call that must be REJECTED with a message containing `needle`, without loading (hence
without executing) anything. Counts the rejection in `count`. -/
def expectReject (count : IO.Ref Nat) (tag needle : String) (act : MetaM (RunResult × Expr)) :
    MetaM Unit := do
  let before ← loadedImages
  let msg? ← try
      let (res, _) ← act
      pure (Sum.inl res.rc)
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
