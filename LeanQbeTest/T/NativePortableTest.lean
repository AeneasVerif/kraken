module

import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.Image
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Image

/-!
# End-to-End Tests for the Arch-Free Native Core (`NativePortableTest`)

Arch-free, pure Lean (`<= std3`, `0` `@[extern]`, `0` custom axioms):

1. `SizedBytes`: `#guard` roundtrips, kernel-evaluated validity (`decide`), and the limb view.
2. `CodeImage.ofNat`: a 3-byte two-entry image as one `Nat` literal, validated in the kernel by
   `checkValidNat`, with kernel-fast slice comparisons.
3. A toy `QbeUnit` (two functions, empty contract environment) and a toy machine semantics
   `toySem = NativeSem.ofExec ..` that is nondeterministic in where the loader places the arena.
4. `toyReal : Realization toySemOf toyUnit`: one realization, proved once and parametrically in
   ABI / domain / postcondition, serving three `NativeProc`s over two entry points.
5. End to end: machine run -> `Realization.returns` -> `NativeProc.Returns` ->
   `NativeProc.post_of_returns`, with the domain checked on `SizedBytes` literals by the
   length-only kernel evaluation; `Realization.consistent`; out-of-domain rejection.
6. Nondeterminism compatibility: two distinct return values are both `Returns` observations of
   the same procedure on the same input, and both satisfy the postcondition.
7. `#assert_std3` on every new headline theorem and on the `NativeProc` / `Realization` terms.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NativePortableTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

/-! ## 1. `SizedBytes` -/

#guard SizedBytes.ofList [] == ⟨0, 1⟩
#guard SizedBytes.ofList [1, 2, 3] == ⟨3, 0x01030201⟩
#guard SizedBytes.ofList [0, 0] == ⟨2, 0x010000⟩
#guard (SizedBytes.ofList [1, 2, 3]).toList == [1, 2, 3]
#guard (SizedBytes.ofList [0, 0, 0]).toList == [0, 0, 0]
#guard (SizedBytes.ofByteArray (ByteArray.mk #[9, 0, 7, 0])) == ⟨4, 0x0100070009⟩
#guard (SizedBytes.ofByteArray (ByteArray.mk #[9, 0, 7, 0])).toByteArray.data == #[9, 0, 7, 0]
#guard (SizedBytes.mk 3 0x01030201).valid
#guard !(SizedBytes.mk 2 0x01030201).valid
#guard !(SizedBytes.mk 4 0x01030201).valid
#guard !(SizedBytes.mk 0 0).valid
#guard (SizedBytes.mk 0 1).valid
-- An invalid literal still denotes exactly `len` bytes (total decoder).
#guard (SizedBytes.mk 2 0x01030201).toList == [1, 2]
#guard (SizedBytes.mk 5 0x01030201).toList == [1, 2, 3, 1, 0]
-- Limb view: `x` as `8 * k` little-endian bytes is the literal `x + 2 ^ (64 * k)`.
#guard SizedBytes.ofNat 8 0x1122334455667788 == ⟨8, 0x1122334455667788 + 2 ^ 64⟩
#guard (SizedBytes.ofNat 8 0x1122334455667788).toList ==
  [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]
#guard (SizedBytes.ofNat 16 5).toNat == 5
#guard (SizedBytes.ofNat 1 0x1ff).toNat == 0xff

/-- Validity is decided by the kernel with one native shift. -/
theorem sized_valid_kernel : (SizedBytes.mk 3 0x01030201).valid = true := by decide

theorem sized_invalid_kernel : (SizedBytes.mk 2 0x01030201).valid = false := by decide

/-- A 4 KiB all-`0xff` buffer: the kernel validates the literal without decoding a byte. -/
theorem sized_valid_4k : (SizedBytes.mk 4096 (2 ^ (8 * 4096 + 1) - 1)).valid = true := by
  decide +kernel

/-! ## 2. `CodeImage.ofNat` and `checkValidNat` -/

/-- `c3 90 c3` (`ret; nop; ret`) as a length-sentineled literal. -/
def toyText : Nat := 0x01c390c3

def toyEntries : List (String × Nat) := [("toy_id", 0), ("toy_seven", 2)]

/-- One loaded image with two entry points. -/
def toyImg : CodeImage := CodeImage.ofNat .x86_64 toyText toyEntries

#guard toyImg.text.data == #[0xc3, 0x90, 0xc3]
#guard toyImg.entry? "toy_seven" == some 2
#guard CodeImage.checkValidNat toyText 3 toyEntries ["toy_id", "toy_seven"]
#guard !CodeImage.checkValidNat toyText 2 toyEntries           -- wrong length
#guard !CodeImage.checkValidNat toyText 4 toyEntries           -- wrong length
#guard !CodeImage.checkValidNat toyText 3 []                   -- empty entry table
#guard !CodeImage.checkValidNat toyText 3 [("a", 3)]           -- out-of-bounds entry
#guard !CodeImage.checkValidNat toyText 3 [("a", 0), ("a", 1)] -- duplicate entry name
#guard !CodeImage.checkValidNat toyText 3 [("", 0)]            -- empty entry name
#guard !CodeImage.checkValidNat toyText 3 toyEntries ["nope"]  -- missing required entry
#guard !CodeImage.checkValidNat 1 0 toyEntries                 -- empty text
#guard natSlice toyText 1 2 == littleEndian [0x90, 0xc3]

/-- The structural validator runs in the kernel on the literal. -/
theorem toyImg_valid :
    CodeImage.checkValidNat toyText 3 toyEntries ["toy_id", "toy_seven"] = true := by decide

theorem toyImg_size : toyImg.text.size = 3 :=
  (CodeImage.checkValidNat_spec (arch := .x86_64) toyImg_valid).1

theorem toyImg_entry {fn : String} (hfn : fn ∈ ["toy_id", "toy_seven"]) :
    ∃ off, toyImg.entry? fn = some off ∧ off < toyImg.text.size := by
  obtain ⟨off, hoff, hlt⟩ := CodeImage.checkValidNat_entry (arch := .x86_64) toyImg_valid hfn
  exact ⟨off, hoff, toyImg_size ▸ hlt⟩

/-- Kernel-fast slice comparison: bytes `[1, 3)` of the text are `90 c3`. -/
theorem toyImg_slice : (toyImg.text.data.toList.drop 1).take 2 = [0x90, 0xc3] :=
  (CodeImage.ofNat_text_slice_eq_iff .x86_64 toyText toyEntries (off := 1) [0x90, 0xc3]
    (by rw [byteLen_of_shiftRight_eq_one (L := 3) (by decide)]; decide)).mpr (by decide)

/-! ## 3. A Toy `QbeUnit` and a Nondeterministic Toy Machine Semantics -/

/-- `toy_id(x) = x`. -/
def toyIdFn : Fn := ⟨"toy_id", [i64], [i64], fun _ _ xs => .ret (.var xs.1, ())⟩

/-- `toy_seven() = 7`. -/
def toySevenFn : Fn := ⟨"toy_seven", [], [i64], fun _ _ _ => .ret (.imm 7#64, ())⟩

def toyMod : Module := ⟨[toyIdFn, toySevenFn], [], []⟩

/-- No contracts are needed: `QbeCallSpec` speaks about function bodies directly. -/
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

/-- Toy machine: a run of `entry` happens on ANY conforming arena (the loader chooses where the
buffers live), so entry points that return pointers are genuinely nondeterministic. -/
def toyExec (img : CodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs)
    (obs : NativeObs) : Prop :=
  img = toyImg ∧ ∃ (inBufs scrBufs : List (BitVec 64 × List UInt8)) (m : Mem 64),
    ArenaMatchesInputs inBufs ins ∧ ArenaMatchesScratch scrBufs abi.scratch ∧
    ArenaNoWrap inBufs ∧ ArenaNoWrap scrBufs ∧ (arenaMem inBufs ⋆ arenaMem scrBufs) m ∧
    toyRun entry (abi.args.toList.map (evalNativeArg inBufs scrBufs)) obs.rc ∧
    ArenaReadsOuts m scrBufs abi.outs obs.outs

def toySem : NativeSem := NativeSem.ofExec .x86_64 (fun _ _ _ _ => True) toyExec

/-- The toy "pinned family": the type `Realization toySemOf toyUnit` names it, the host is data. -/
def toySemOf : Unit → NativeSem := fun _ => toySem

/-! ## 4. One Realization for the Whole Unit, Parametric in ABI / Domain / Postcondition -/

/-- The QBE bodies agree with the toy machine: whatever `Func.wp` guarantees about the return
word holds of every value `toyRun` computes, and `toyRun` always computes one. -/
private theorem toy_body_run {fn : Sym} {args : List NativeArg}
    {body : Func (nativeSig args) [i64]}
    (hmem : (⟨fn, nativeSig args, [i64], body⟩ : Fn) ∈ toyMod.fns)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) :
    (∃ rc, toyRun fn (args.map (evalNativeArg inBufs scrBufs)) rc) ∧
    ∀ (m : Mem 64) (Q : BitVec 64 → Mem 64 → Prop),
      Func.wp toyEnv body (nativeArgs inBufs scrBufs args) m (fun rets m' => Q rets.1 m')
        (fun _ _ _ _ => False) →
      ∀ rc, toyRun fn (args.map (evalNativeArg inBufs scrBufs)) rc → Q rc m := by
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

private theorem arenaMem_elem_sep :
    ∀ (bufs : List (BitVec 64 × List UInt8)) (j : Nat) (hj : j < bufs.length) (m : Mem 64),
      arenaMem bufs m → ∃ R, (Eq (bufs[j].2.At bufs[j].1) ⋆ R) m
  | [], j, hj, _, _ => absurd hj (by simp)
  | (p, bs) :: rest, 0, _, _, hm => ⟨arenaMem rest, hm⟩
  | (p, bs) :: rest, j + 1, hj, m, hm => by
    obtain ⟨m1, m2, hm12, hd, hm1, hrest⟩ := sep_iff.mp hm
    have hj' : j < rest.length := by simpa using hj
    obtain ⟨R, hr⟩ := arenaMem_elem_sep rest j hj' m2 hrest
    refine ⟨Eq (bs.At p) ⋆ R, ?_⟩
    have hm' : (Eq (bs.At p) ⋆ (Eq (rest[j].2.At rest[j].1) ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hm12, hd, hm1, hr⟩
    rw [sep_comm, sep_assoc] at hm'
    simpa [sep_comm] using hm'

private theorem arenaReadsOuts_of_arenaMem {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {abi : NativeAbi} {m : Mem 64}
    (houtsWf : abi.outsWellFormed = true)
    (hsc : ArenaMatchesScratch scrBufs abi.scratch)
    (hnws : ArenaNoWrap scrBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    ArenaReadsOuts m scrBufs abi.outs
      (abi.outs.map fun (j, len) => (scrBufs.getD j (0#64, [])).2.take len) := by
  refine ⟨by simp, fun k hk => ?_⟩
  obtain ⟨hj, hle⟩ := NativeAbi.outsWellFormed_bound houtsWf hk
  obtain ⟨hlenS, hgetS⟩ := hsc
  have hjL : abi.outs[k].1 < scrBufs.length := by omega
  have hscrk := hgetS abi.outs[k].1 hj
  have hlenBs : scrBufs[abi.outs[k].1].2.length = abi.scratch[abi.outs[k].1] := by
    rw [hscrk, List.length_replicate]
  have hnwj : scrBufs[abi.outs[k].1].1.toNat + scrBufs[abi.outs[k].1].2.length < 2 ^ 64 :=
    hnws _ (List.getElem_mem hjL)
  rw [sep_comm] at hm
  obtain ⟨mS, mI, hu, hd, hmS, _⟩ := sep_iff.mp hm
  obtain ⟨R, hmElem⟩ := arenaMem_elem_sep scrBufs abi.outs[k].1 hjL mS hmS
  have hmBig : (Eq (scrBufs[abi.outs[k].1].2.At scrBufs[abi.outs[k].1].1) ⋆ (R ⋆ Eq mI)) m := by
    rw [← sep_assoc]; exact sep_iff.mpr ⟨_, _, hu, hd, hmElem, rfl⟩
  let bs := scrBufs[abi.outs[k].1].2
  let len := abi.outs[k].2
  have hcat : bs = bs.take len ++ bs.drop len := (List.take_append_drop len bs).symm
  have htakeLen : (bs.take len).length = len := by
    dsimp only [bs, len]
    rw [List.length_take, Nat.min_eq_left (hlenBs.symm ▸ hle)]
  have hlenBound : (bs.take len).length + (bs.drop len).length ≤ 2 ^ 64 := by
    dsimp only [bs]
    rw [List.length_take, List.length_drop]
    omega
  have hsplit : Eq (bs.At scrBufs[abi.outs[k].1].1) =
      (Eq ((bs.take len).At scrBufs[abi.outs[k].1].1) ⋆
       Eq ((bs.drop len).At (scrBufs[abi.outs[k].1].1 + BitVec.ofNat 64 len))) := by
    have hAt : bs.At scrBufs[abi.outs[k].1].1 =
        (bs.take len ++ bs.drop len).At scrBufs[abi.outs[k].1].1 :=
      congrArg (·.At scrBufs[abi.outs[k].1].1) hcat
    rw [hAt]
    have e := Mem.At_append_sep (bs.take len) (bs.drop len) scrBufs[abi.outs[k].1].1 hlenBound
    rwa [htakeLen] at e
  have hmTake : (Eq ((bs.take len).At scrBufs[abi.outs[k].1].1) ⋆
      (Eq ((bs.drop len).At (scrBufs[abi.outs[k].1].1 + BitVec.ofNat 64 len)) ⋆
        (R ⋆ Eq mI))) m := by
    rw [← sep_assoc, ← hsplit]; exact hmBig
  have hld := loadBytes_sep_At (by simp [htakeLen]; omega) hmTake
  have hget : scrBufs.getD abi.outs[k].1 (0#64, []) = scrBufs[abi.outs[k].1] := by
    simp [List.getD, hjL]
  simp only [Array.getElem_map, hget]
  simpa [htakeLen] using hld

/-- **Generic lift at toy scale**: every `QbeCallSpec` of an exported toy function, for ANY
ABI, domain and postcondition, is a machine-level `CodeImage.Spec` of the loaded image. -/
theorem toy_lift {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ ["toy_id", "toy_seven"]) (h : QbeCallSpec toyUnit fn abi dom post) :
    toyImg.Spec toySem dom fn abi post := by
  have hscr := h.scratchWellFormed
  obtain ⟨body, hmem, _, harena, hwp⟩ := h
  refine ⟨⟨rfl, toyImg_entry hfn, hscr⟩,
    fun ins hd => NativeAbi.wellFormed_of_guardDom (harena ins hd), trivial,
    fun ins hd => ?_, fun ins obs hd hex => ?_⟩
  · obtain ⟨inBufs, scrBufs, m, hin, hsc, hnwi, hnws, hm⟩ :=
      exists_arena_of_nativeArenaDom (Nat.le_refl _) (harena ins hd)
    obtain ⟨rc, hrun⟩ := (toy_body_run hmem inBufs scrBufs).1
    have houtsWf := NativeAbi.outsWellFormed_of_scratchWellFormed hscr
    let outs := abi.outs.map fun (j, len) => (scrBufs.getD j (0#64, [])).2.take len
    have hreads := arenaReadsOuts_of_arenaMem houtsWf hsc hnws hm
    exact ⟨⟨rc, outs⟩, rfl, inBufs, scrBufs, m, hin, hsc, hnwi, hnws, hm, hrun, hreads⟩
  · obtain ⟨_, inBufs, scrBufs, m, hin, hsc, hnwi, hnws, hm, hrun, hreads⟩ := hex
    have hwp' : Func.wp toyEnv body (nativeArgs inBufs scrBufs abi.args.toList) m
        (fun rets m' => ∃ outs, ArenaReadsOuts m' scrBufs abi.outs outs ∧
          post ins ⟨rets.1, outs⟩) (fun _ _ _ _ => False) :=
      hwp ins hd inBufs scrBufs hin hsc hnwi hnws m hm
    exact (toy_body_run hmem inBufs scrBufs).2 m
      (fun rc m' => ∃ outs', ArenaReadsOuts m' scrBufs abi.outs outs' ∧ post ins ⟨rc, outs'⟩)
      hwp' obs.rc hrun |>.elim fun outs' ⟨hreads', hp⟩ => by
        have heq : outs' = obs.outs := hreads'.unique hreads
        rcases obs with ⟨rc, outs⟩
        dsimp only at heq ⊢
        rwa [← heq]

/-- One realization: one image, two exports, any number of procedures. -/
def toyReal : Realization toySemOf toyUnit where
  host := ()
  image := toyImg
  exports := ["toy_id", "toy_seven"]
  lift := toy_lift

/-! ## 5. Three Procedures over Two Entry Points -/

private theorem snd_getD_of_matches {inBufs : List (BitVec 64 × List UInt8)}
    {ins : NativeInputs} (h : ArenaMatchesInputs inBufs ins) {i : Nat} (hi : i < ins.size) :
    (inBufs.getD i (0#64, [])).2 = ins.getD i [] := by
  obtain ⟨hlen, hget⟩ := h
  have hi' : i < inBufs.length := hlen ▸ hi
  have h1 : inBufs.getD i (0#64, []) = inBufs[i] := by simp [List.getD, hi']
  have h2 : ins.getD i [] = ins[i] := by simp [Array.getD, hi]
  rw [h1, h2, hget i hi]

private theorem size_pos_of_dom {abi : NativeAbi} {ins : NativeInputs}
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

theorem toyLen_spec :
    QbeCallSpec toyUnit "toy_id" toyLenAbi (nativeArenaDom toyLenAbi) toyLenPost := by
  refine ⟨toyIdFn.body, List.mem_cons_self, by decide, fun _ h => h,
    fun ins hdom inBufs scrBufs hin _ _ _ m _ => ?_⟩
  have hpos : 0 < ins.size := size_pos_of_dom (Or.inl rfl) hdom
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val]
  exact ⟨#[], ArenaReadsOuts.empty,
    congrArg (fun bs : List UInt8 => BitVec.ofNat 64 bs.length) (snd_getD_of_matches hin hpos)⟩

def toyLenProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyLenAbi, dom := nativeArenaDom toyLenAbi
    post := toyLenPost, spec := toyLen_spec }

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
  simp only [Func.wp, toyIdFn, wp_ret, vals, Arg.val]
  refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
  show (inBufs.getD 0 (0#64, [])).1.toNat + (ins.getD 0 []).length < 2 ^ 64
  rw [h1, ← hsnd]
  exact hnw0

def toyPtrProc : NativeProc :=
  { unit := toyUnit, fn := "toy_id", abi := toyPtrAbi, dom := nativeArenaDom toyPtrAbi
    post := toyPtrPost, spec := toyPtr_spec }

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

/-! ## 6. End to End: Machine Run -> `Returns` -> Postcondition -/

/-- The toy machine can run `toy_id` on the one-buffer input `bs` placed at any non-wrapping
address `p`. With `toyLenAbi` it returns `bs.length`; with `toyPtrAbi` it returns `p`. -/
private theorem toy_arena_at (p : BitVec 64) (bs : List UInt8) (scratch : ScratchSpec)
    (hsc : scratch = #[]) (hp : p.toNat + bs.length < 2 ^ 64) :
    ∃ (scrBufs : List (BitVec 64 × List UInt8)) (m : Mem 64),
      ArenaMatchesInputs [(p, bs)] #[bs] ∧ ArenaMatchesScratch scrBufs scratch ∧
      ArenaNoWrap [(p, bs)] ∧ ArenaNoWrap scrBufs ∧ (arenaMem [(p, bs)] ⋆ arenaMem scrBufs) m := by
  subst hsc
  refine ⟨[], bs.At p, ⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun j hj => absurd hj (by simp)⟩,
    ?_, ?_, ?_⟩
  · have h0 : i = 0 := by simp at hi; omega
    subst h0; rfl
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb; exact hp
  · intro b hb
    cases hb
  · simp [arenaMem, sep_emp]

theorem toyLen_machine_run (p : BitVec 64) (bs : List UInt8)
    (hp : p.toNat + bs.length < 2 ^ 64) :
    toyImg.Returns toySem "toy_id" toyLenAbi #[bs] { rc := BitVec.ofNat 64 bs.length } := by
  obtain ⟨scrBufs, m, hin, hsc, hnwi, hnws, hm⟩ := toy_arena_at p bs toyLenAbi.scratch rfl hp
  exact ⟨rfl, [(p, bs)], scrBufs, m, hin, hsc, hnwi, hnws, hm,
    Or.inl ⟨rfl, _, rfl, rfl⟩, ArenaReadsOuts.empty⟩

theorem toyPtr_machine_run (p : BitVec 64) (bs : List UInt8)
    (hp : p.toNat + bs.length < 2 ^ 64) :
    toyImg.Returns toySem "toy_id" toyPtrAbi #[bs] { rc := p } := by
  obtain ⟨scrBufs, m, hin, hsc, hnwi, hnws, hm⟩ := toy_arena_at p bs toyPtrAbi.scratch rfl hp
  exact ⟨rfl, [(p, bs)], scrBufs, m, hin, hsc, hnwi, hnws, hm,
    Or.inl ⟨rfl, _, rfl, rfl⟩, ArenaReadsOuts.empty⟩

/-- The input the hook would build: one `SizedBytes` literal (`01 02 03`). -/
def toyInsLit : Array SizedBytes := #[⟨3, 0x01030201⟩]

theorem toyIns_eq : sizedInputs toyInsLit = #[[1, 2, 3]] := by
  simp [sizedInputs, toyInsLit, SizedBytes.toList, decodeBytesAux]

/-- **Kernel-fast domain check**: `dom` is decided on the `len` fields alone. -/
theorem toyLen_dom : toyLenProc.dom (sizedInputs toyInsLit) = true :=
  nativeArenaDom_of_sized (by decide)

/-- What the hook mints (here: proved from the toy machine run via `Realization.returns`). -/
theorem toyLen_returns : toyLenProc.Returns (sizedInputs toyInsLit) { rc := 3#64 } :=
  toyReal.returns (P := toyLenProc) (by decide) toyLen_dom
    (toyIns_eq ▸ toyLen_machine_run 0x1000#64 [1, 2, 3] (by decide))

/-- What the caller gets back: the postcondition at the observed value. -/
theorem toyLen_post : toyLenPost (sizedInputs toyInsLit) { rc := 3#64 } :=
  NativeProc.post_of_returns toyLen_returns

/-- `Realization.consistent`: no vacuous contract exists for the realized procedure. -/
theorem toyLen_consistent :
    ¬ QbeCallSpec toyUnit "toy_id" toyLenAbi (nativeArenaDom toyLenAbi) (fun _ _ => False) :=
  toyReal.consistent (P := toyLenProc) (by decide) toyLen_dom

/-- A wrong observation is refutable: `Returns` is not trivially true. -/
theorem toyLen_not_returns_4 : ¬ toyLenProc.Returns (sizedInputs toyInsLit) { rc := 4#64 } :=
  fun h => by
    have h' : toyLenPost (sizedInputs toyInsLit) { rc := 4#64 } := NativeProc.post_of_returns h
    rw [toyIns_eq] at h'
    exact absurd h' (by simp [toyLenPost])

/-- Out-of-domain inputs (here: no input buffer for `.len 0`) never enter the judgment. -/
theorem toyLen_out_of_dom (obs : NativeObs) : ¬ toyLenProc.Returns #[] obs :=
  fun h => absurd (NativeProc.dom_of_returns h) (by decide)

/-- Why the `dom` conjunct is needed: with an empty domain even the `False` postcondition has a
contract, so the impredicative part of `Returns` alone would be inconsistent there. -/
theorem empty_dom_spec_false :
    QbeCallSpec toyUnit "toy_id" toyLenAbi (fun _ => false) (fun _ _ => False) :=
  ⟨toyIdFn.body, List.mem_cons_self, by decide, fun _ h => absurd h (by simp),
    fun _ h => absurd h (by simp)⟩

/-- The second entry point of the same image, through the same realization. -/
theorem toySeven_total :
    ∃ obs, toyImg.Returns toySem "toy_seven" toySevenAbi #[] obs ∧
      toySevenProc.Returns #[] obs ∧ obs.rc = 7#64 :=
  toyReal.exists_returns (P := toySevenProc) (by decide) (by decide)

/-- Weakening the stated postcondition changes neither the observation judgment nor its proofs. -/
theorem toyLen_weaken_returns :
    (toyLenProc.weaken (post' := fun _ obs => obs.rc.toNat < 2 ^ 64)
      (fun _ obs _ _ => obs.rc.isLt)).Returns (sizedInputs toyInsLit) { rc := 3#64 } :=
  (NativeProc.returns_weaken_iff toyLenProc _ _ _).mpr toyLen_returns

/-- Compiler-facing bridge: a body-level contract is a contract of the sound environment
`toyUnit.bodyEnv` (`toIn`), and a contract stated in a unit's own environment is a `QbeCallSpec`
(`ofIn`), here for the re-packaged unit `toyUnit.withBodies`. -/
theorem toyLen_spec_withBodies :
    QbeCallSpec toyUnit.withBodies "toy_id" toyLenAbi (nativeArenaDom toyLenAbi) toyLenPost :=
  QbeCallSpec.ofIn (U := toyUnit.withBodies) toyLen_spec.toIn

/-! ## 7. Nondeterminism Compatibility -/

/-- Two runs of the same procedure on the same input return DIFFERENT values (the loader placed
the buffer at different addresses). Both are `Returns` observations, both satisfy the
postcondition, and nothing contradictory follows. -/
theorem toyPtr_nondet :
    toyPtrProc.Returns #[[1, 2, 3]] { rc := 0x1000#64 } ∧
      toyPtrProc.Returns #[[1, 2, 3]] { rc := 0x2000#64 } ∧
      ({ rc := 0x1000#64 } : NativeObs) ≠ { rc := 0x2000#64 } ∧
      toyPtrPost #[[1, 2, 3]] { rc := 0x1000#64 } ∧
      toyPtrPost #[[1, 2, 3]] { rc := 0x2000#64 } := by
  have hdom : toyPtrProc.dom #[[1, 2, 3]] = true := by decide
  have h1 := toyReal.returns (P := toyPtrProc) (by decide) hdom
    (toyPtr_machine_run 0x1000#64 [1, 2, 3] (by decide))
  have h2 := toyReal.returns (P := toyPtrProc) (by decide) hdom
    (toyPtr_machine_run 0x2000#64 [1, 2, 3] (by decide))
  exact ⟨h1, h2, (fun h => by cases h),
    NativeProc.post_of_returns h1, NativeProc.post_of_returns h2⟩

/-- `Returns` does not pin the return value: no contract of `toyPtrProc` can force `rc = 0x1000`. -/
theorem toyPtr_not_deterministic :
    ¬ QbeCallSpec toyUnit "toy_id" toyPtrAbi (nativeArenaDom toyPtrAbi)
      (fun _ obs => obs.rc = 0x1000#64) :=
  fun h => absurd (toyPtr_nondet.2.1.2 _ h) (by decide)

/-! ## 8. `std3` Audit of Every New Headline Theorem -/

-- `NatBytes.lean`: slices and `SizedBytes`
#assert_std3 LeanQbe.T.Native.littleEndian_decodeBytesAux_eq
#assert_std3 LeanQbe.T.Native.decodeBytesAux_mod
#assert_std3 LeanQbe.T.Native.decodeBytesAux_eq_iff
#assert_std3 LeanQbe.T.Native.drop_decodeBytesAux
#assert_std3 LeanQbe.T.Native.take_decodeBytesAux
#assert_std3 LeanQbe.T.Native.slice_decodeBytesAux
#assert_std3 LeanQbe.T.Native.slice_decodeBytesAux_eq_iff
#assert_std3 LeanQbe.T.Native.getElem_decodeBytesAux_eq
#assert_std3 LeanQbe.T.Native.SizedBytes.valid_iff
#assert_std3 LeanQbe.T.Native.SizedBytes.valid_iff_isEncodedBytes
#assert_std3 LeanQbe.T.Native.SizedBytes.toList_length
#assert_std3 LeanQbe.T.Native.SizedBytes.toList_eq_decodeBytes
#assert_std3 LeanQbe.T.Native.SizedBytes.getElem_toList
#assert_std3 LeanQbe.T.Native.SizedBytes.littleEndian_toList
#assert_std3 LeanQbe.T.Native.SizedBytes.ofList_valid
#assert_std3 LeanQbe.T.Native.SizedBytes.toList_ofList
#assert_std3 LeanQbe.T.Native.SizedBytes.ofList_toList
#assert_std3 LeanQbe.T.Native.SizedBytes.eq_of_toList_eq
#assert_std3 LeanQbe.T.Native.SizedBytes.n_eq_toNat_add
#assert_std3 LeanQbe.T.Native.SizedBytes.ofByteArray_eq_ofList
#assert_std3 LeanQbe.T.Native.SizedBytes.ofByteArray_valid
#assert_std3 LeanQbe.T.Native.SizedBytes.toList_ofByteArray
#assert_std3 LeanQbe.T.Native.SizedBytes.toByteArray_data_toList
#assert_std3 LeanQbe.T.Native.SizedBytes.toByteArray_ofByteArray
#assert_std3 LeanQbe.T.Native.SizedBytes.ofByteArray_toByteArray
#assert_std3 LeanQbe.T.Native.SizedBytes.toByteArray_eq_decodeByteArray
#assert_std3 LeanQbe.T.Native.SizedBytes.ofNat_valid
#assert_std3 LeanQbe.T.Native.SizedBytes.toNat_ofNat
-- `Image.lean`
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_arch
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_entries
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_entry?
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_text_toList
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_text_size
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_text_size_of_shiftRight
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_encodeByteArray
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_text_eq_toByteArray
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_text_getElem
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_text_slice
#assert_std3 LeanQbe.T.Native.CodeImage.ofNat_text_slice_eq_iff
#assert_std3 LeanQbe.T.Native.CodeImage.checkValidNat_spec
#assert_std3 LeanQbe.T.Native.CodeImage.checkValidNat_entry
#assert_std3 LeanQbe.T.Native.CodeImage.checkValidNat_hasValidEntry
-- `Portable.lean`
#assert_std3 LeanQbe.T.Native.NativeProc.post_of_returns
#assert_std3 LeanQbe.T.Native.NativeProc.dom_of_returns
#assert_std3 LeanQbe.T.Native.NativeProc.returns_weaken_iff
#assert_std3 LeanQbe.T.Native.Realization.returns
#assert_std3 LeanQbe.T.Native.Realization.consistent
#assert_std3 LeanQbe.T.Native.Realization.consistent_input
#assert_std3 LeanQbe.T.Native.Realization.exists_returns
#assert_std3 LeanQbe.T.Native.QbeCallSpec.arenaDom_of_dom
#assert_std3 LeanQbe.T.Native.QbeCallSpec.abi_wellFormed_of_dom
#assert_std3 LeanQbe.T.Native.QbeCallSpec.scratchWellFormed
#assert_std3 LeanQbe.T.Native.QbeCallSpec.mono
#assert_std3 LeanQbe.T.Native.QbeUnit.bodyEnv_ok
#assert_std3 LeanQbe.T.Native.QbeCallSpec.toIn
#assert_std3 LeanQbe.T.Native.QbeCallSpec.ofIn
#assert_std3 LeanQbe.T.Native.nativeArenaDom_sizedInputs
#assert_std3 LeanQbe.T.Native.nativeArenaDom_of_sized
#assert_std3 LeanQbe.T.Native.exists_arena_of_nativeArenaDom
-- This file: the terms the hook would guard, and the end-to-end theorems
#assert_std3 toyReal
#assert_std3 toyLenProc
#assert_std3 toyPtrProc
#assert_std3 toySevenProc
#assert_std3 sized_valid_4k
#assert_std3 toyImg_valid
#assert_std3 toyImg_slice
#assert_std3 toy_lift
#assert_std3 toyLen_dom
#assert_std3 toyLen_returns
#assert_std3 toyLen_post
#assert_std3 toyLen_consistent
#assert_std3 toyLen_not_returns_4
#assert_std3 toyLen_out_of_dom
#assert_std3 empty_dom_spec_false
#assert_std3 toySeven_total
#assert_std3 toyLen_weaken_returns
#assert_std3 toyLen_spec_withBodies
#assert_std3 toyPtr_nondet
#assert_std3 toyPtr_not_deterministic

end LeanQbeTest.T.NativePortableTest
