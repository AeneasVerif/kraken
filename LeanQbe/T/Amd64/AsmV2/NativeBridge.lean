module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.VerifiedImage
public import LeanQbe.T.Amd64.AsmV2.Sound
public import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import LeanQbe.T.Logic.MemLemmas
import Std.Data.HashMap.Lemmas

/-!
# SysV x86-64 External-ISA Native Execution Bridge (`Amd64.AsmV2.NativeBridge`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
bridge connecting `LeanQbe.T.Amd64.AsmV2.Sound` (`CodeBlob`, `XedKrakenDecodeRel` over `292` Intel
XED blocks, `CodeBlobRefinesProg`, `linkedCert_codeBlob_sound`, `linkedCertScc_codeBlob_sound`) to
`LeanQbe.T.Native.Spec` (`CodeImage`, `NativeSem`, `VerifiedProc`), zero ELF parsing:
1. Non-ELF `CodeBlob` → `CodeImage` builders (`assembleX64CodeImage`, `X64V2CodeLoaded`).
2. SysV x86-64 conforming-call predicates (`X64ConformingCall`, `x64_conformingCall_of_dom`).
3. Operational `X64Steps` trace semantics & totality (`x64_eventually_sound_at_ra`).
4. Sound `NativeSem` & `LinkedCert`/`LinkedCertScc` lifting (`x64V2_linkedCert*_native_spec`).
5. Zero-reproof `LratBytes` (`lratX64V2Proc`, accept/reject `Returns`, `lratX64V2Proc_nonVacuous`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2.NativeBridge

open Std Std.ExtHashMap Std.Sat
open Kraken
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Native
open LeanQbe.T.LinkRec
open LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.BenchmarkCertKit
open LeanQbe.T.Examples.LratBytes

/-! ## 1. Non-ELF `CodeBlob` → `CodeImage` Builders & `X64V2CodeLoaded` -/

/-- Build a validated, relocation-free x86-64 `CodeImage` directly from `prog` via `Amd64/AsmV2`
(`assembleX64With rc prog none`, grounded in 292 verbatim Intel XED blocks, zero ELF parsing). -/
@[expose] public def assembleX64CodeImage (rc : RelaxChoices) (globals : List String)
    (prog : _root_.Program) : Except String CodeImage := do
  if rc.alignLoopHeaders then
    throw "assembleX64CodeImage: loop-header alignment disabled in minimal v2"
  let blob ← assembleX64With rc prog none
  let (lbls, _) ← pass1Layout rc prog
  if !(blob.bytes.size < 2 ^ 63) then
    throw "assembleX64CodeImage: code image exceeds 2^63 bytes"
  let entries ← globals.mapM fun g =>
    match lbls[g]? with
    | some off => Except.ok (g, off)
    | none => Except.error s!"assembleX64CodeImage: missing entry symbol '{g}'"
  ({ arch := .x86_64, text := blob.bytes, entries : CodeImage }).checkValid globals

/-- Wrap an already-assembled `LeanQbe.T.Asm.CodeBlob` with validated entry offsets into a
`CodeImage` (no ELF parsing). -/
@[expose] public def codeImageOfX64CodeBlob (blob : LeanQbe.T.Asm.CodeBlob)
    (entries : List (String × Nat)) (reqEntries : List String := []) : Except String CodeImage := do
  if blob.arch != .x86_64 then
    throw "codeImageOfX64CodeBlob: expected x86_64 CodeBlob"
  if !blob.verifyDigest then
    throw "codeImageOfX64CodeBlob: invalid CodeBlob digest"
  if !(blob.bytes.size < 2 ^ 63) then
    throw "codeImageOfX64CodeBlob: code image exceeds 2^63 bytes"
  ({ arch := .x86_64, text := blob.bytes, entries : CodeImage }).checkValid reqEntries

private theorem mapM_entries_mem {lbls : Std.HashMap String Nat} :
    ∀ (gs : List String) (es : List (String × Nat)),
      gs.mapM (fun g => match lbls[g]? with
        | some off => Except.ok (g, off)
        | none => Except.error s!"assembleX64CodeImage: missing entry symbol '{g}'") = .ok es →
      ∀ e ∈ es, lbls[e.1]? = some e.2
  | [], es, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ hm; cases hm
  | g :: gs, es, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hget : lbls[g]? with
    | none => rw [hget] at h; cases h
    | some off =>
      rw [hget] at h; dsimp only at h
      cases htl : List.mapM (m := Except String) (fun g => match lbls[g]? with
          | some off => Except.ok (g, off)
          | none => Except.error s!"assembleX64CodeImage: missing entry symbol '{g}'") gs with
      | error _ => rw [htl] at h; cases h
      | ok tl =>
        rw [htl] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro e hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hget
        · exact mapM_entries_mem gs tl htl e hm'

public theorem assembleX64CodeImage_spec (rc : RelaxChoices) (globals : List String)
    (prog : _root_.Program) (img : CodeImage)
    (h : assembleX64CodeImage rc globals prog = .ok img) :
    ∃ (blob : LeanQbe.T.Asm.CodeBlob) (lbls : Std.HashMap String Nat) (totalSz : Nat),
      rc.alignLoopHeaders = false ∧
      assembleX64With rc prog none = .ok blob ∧
      pass1Layout rc prog = .ok (lbls, totalSz) ∧
      blob = LeanQbe.T.Asm.CodeBlob.mkChecked .x86_64 img.text ∧
      img.arch = .x86_64 ∧ 0 < img.text.size ∧ img.text.size < 2 ^ 63 ∧
      (∀ e ∈ img.entries, lbls[e.1]? = some e.2) ∧
      ∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off < img.text.size := by
  unfold assembleX64CodeImage at h; dsimp only [bind, Except.bind] at h
  by_cases hal : rc.alignLoopHeaders = true
  · simp [hal] at h
  · have halF : rc.alignLoopHeaders = false := Bool.eq_false_iff.mpr hal
    simp only [hal, Bool.false_eq_true, ↓reduceIte] at h
    cases ha : assembleX64With rc prog none with
    | error _ => rw [ha] at h; cases h
    | ok blob =>
      rw [ha] at h; dsimp only at h
      cases hp1 : pass1Layout rc prog with
      | error _ => rw [hp1] at h; cases h
      | ok p1 =>
        rcases p1 with ⟨lbls, totalSz⟩; rw [hp1] at h; dsimp only at h
        split at h
        · cases h
        · next hlt =>
          have hsz : blob.bytes.size < 2 ^ 63 := by simpa using hlt
          cases hm : List.mapM (m := Except String) (fun g => match lbls[g]? with
              | some off => Except.ok (g, off)
              | none => Except.error s!"assembleX64CodeImage: missing entry symbol '{g}'")
              globals with
          | error _ => rw [hm] at h; cases h
          | ok entries =>
            rw [hm] at h; dsimp only at h
            obtain ⟨heq, hpos, _, _, _, hcov⟩ := CodeImage.checkValid_spec _ _ _ h
            have href := assembleX64With_refines ha 0
            have hblobEq := LeanQbe.T.Asm.CodeBlob.eq_of_parts
              href.choose_spec.choose_spec.2.2.2.1
              (LeanQbe.T.Asm.CodeBlob.verifyDigest_mkChecked .x86_64 img.text)
              href.choose_spec.choose_spec.2.2.1 (congrArg CodeImage.text heq).symm
            refine ⟨blob, lbls, totalSz, halF, rfl, rfl, hblobEq,
              by rw [heq], by rwa [heq], by rwa [heq], ?_, fun g hg => by rw [heq]; exact hcov g hg⟩
            intro e he; have he' : e ∈ entries := by rw [heq] at he; exact he
            exact mapM_entries_mem globals entries hm e he'

private theorem v2_dirSize_eq_dirByteLen {rc : RelaxChoices} {prog : _root_.Program}
    {baseAddr : Int64} {lookup : String → Option Nat} {curPc i : Nat}
    {d : _root_.Directive} {bs : List UInt8} {brEm : Nat}
    (hgi : prog[i]? = some d) (hneLbl : ∀ l, d = .label l → l.isEmpty = false)
    (hemit : encodeDirectiveAt rc lookup curPc (brIdxAt prog i 0) d = .ok (bs, brEm)) :
    dirByteLen rc (brIdxAt prog i 0) d = .ok (bs.length, brEm) ∧
    @Kraken.Layout.size _root_.Instr ConstExpr
      (mkX64V2Layout rc prog baseAddr) d i = bs.length := by
  cases d with
  | label l =>
    unfold encodeDirectiveAt at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
    rcases hemit with ⟨rfl, rfl⟩; exact ⟨by simp [dirByteLen, hneLbl l rfl], rfl⟩
  | byteArray a =>
    unfold encodeDirectiveAt at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
    rcases hemit with ⟨rfl, rfl⟩
    have hlen : a.data.toList.length = a.size := Array.length_toList
    exact ⟨by dsimp only [dirByteLen]; rw [hlen], by dsimp only [Kraken.Layout.size]; omega⟩
  | word n e =>
    unfold encodeDirectiveAt at hemit; dsimp only at hemit
    cases hew : evalWordBytesX64 n e with
    | none => rw [hew] at hemit; cases hemit
    | some wbs =>
      rw [hew] at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
      rcases hemit with ⟨rfl, rfl⟩
      have hd : dirByteLen rc (brIdxAt prog i 0) (.word n e) =
          .ok (wbs.length, brIdxAt prog i 0) := by simp [dirByteLen, hew]
      dsimp only [evalWordBytesX64] at hew; split at hew
      · cases hew
      · cases hev : evalConstInt e with
        | error _ => rw [hev] at hew; cases hew
        | ok v =>
          rw [hev] at hew; simp only [Option.some.injEq] at hew
          have hwlen : wbs.length = n := by rw [← hew, Int.toBytes_length]
          exact ⟨hd, by dsimp only [Kraken.Layout.size]; omega⟩
  | instr ins =>
    have hst := (encodeDirectiveAt_instr_sound (lookup := lookup) (0 : Int64)
      (labels := fun sym => match lookup sym with
        | some tpc => (0 : Int64) + Int64.ofNat tpc | none => 0)
      (fun sym tpc h => by simp [h]) hemit).1
    have hne : bs.length ≠ 0 := by have := hst.2.1; omega
    refine ⟨hst.1, ?_⟩
    change v2InstrSize rc prog i = bs.length
    dsimp only [v2InstrSize]; rw [hgi]; dsimp only; rw [hst.1]; simp [hne]

private theorem pass1_labels_in_exe_aux (rc : RelaxChoices) (prog : _root_.Program)
    (baseAddr : Int64) (lbls : Std.HashMap String Nat) (totalSz : Nat) (out : ByteArray) :
    ∀ (rest : List _root_.Directive) (i brIdx : Nat) (map : Std.HashMap String Nat)
      (acc : ByteArray),
      let layout := mkX64V2Layout rc prog baseAddr
      let exe := Kraken.Layout.apply layout prog
      i ≤ prog.length → rest = prog.drop i → brIdx = brIdxAt prog i 0 →
      pass1Aux rc rest (exe.sizeBefore i) brIdx map = .ok (lbls, totalSz) →
      emitProgAux rc (fun s => lbls[s]?) rest (exe.sizeBefore i) brIdx acc = .ok out →
      (∀ sym tpc, map[sym]? = some tpc →
        ∃ k < i, prog[k]? = some (.label sym) ∧ exe.sizeBefore k = tpc) →
      ∀ sym tpc, lbls[sym]? = some tpc →
        ∃ k < prog.length, prog[k]? = some (.label sym) ∧ exe.sizeBefore k = tpc := by
  intro rest
  induction rest with
  | nil =>
    intro i brIdx map acc layout exe hi hdrop _ hp1 _ hmap sym tpc hs
    have heq : i = prog.length := Nat.le_antisymm hi (List.drop_eq_nil_iff.mp hdrop.symm)
    subst heq
    simp only [pass1Aux, Except.ok.injEq, Prod.mk.injEq] at hp1
    rcases hp1 with ⟨rfl, _⟩; exact hmap sym tpc hs
  | cons d rest' ih =>
    intro i brIdx map acc layout exe hi hdrop hbr hp1 hem hmap sym tpc hs
    have hi_lt : i < prog.length := by
      cases Nat.lt_or_ge i prog.length with
      | inl h => exact h
      | inr h =>
        have hnil : prog.drop i = [] := List.drop_of_length_le h
        rw [hnil] at hdrop; cases hdrop
    rw [List.drop_eq_getElem_cons hi_lt] at hdrop
    injection hdrop with hdi hdrop'
    have hgi : prog[i]? = some d := by rw [List.getElem?_eq_getElem hi_lt, hdi]
    unfold emitProgAux at hem; dsimp only [bind, Except.bind] at hem
    cases hemit : encodeDirectiveAt rc (fun s => lbls[s]?) (exe.sizeBefore i) brIdx d with
    | error _ => rw [hemit] at hem; cases hem
    | ok resEm =>
      rw [hemit] at hem; dsimp only at hem; rcases resEm with ⟨bs, brEm⟩
      unfold pass1Aux at hp1; dsimp only [bind, Except.bind] at hp1
      have hneLbl : ∀ l, d = .label l → l.isEmpty = false := by
        intro l hdl; subst hdl; dsimp only at hp1
        by_cases hemL : l.isEmpty = true
        · simp [hemL] at hp1
        · exact Bool.eq_false_iff.mpr hemL
      obtain ⟨hdir, hsz_eq⟩ :=
        v2_dirSize_eq_dirByteLen (baseAddr := baseAddr) hgi hneLbl (hbr ▸ hemit)
      have hdir' : dirByteLen rc brIdx d = .ok (bs.length, brEm) := hbr ▸ hdir
      have hbr' : brEm = brIdxAt prog (i + 1) 0 := by
        rw [brIdxAt_succ prog i 0 hi_lt, ← hdi, ← hbr]; exact dirByteLen_brIdx hdir'
      have hsb_succ : exe.sizeBefore (i + 1) = exe.sizeBefore i + bs.length := by
        have hs0 := Kraken.Executable.sizeBefore_succ exe
          (c := ⟨prog[i], @Kraken.Layout.size _root_.Instr ConstExpr layout prog[i] i⟩)
          (by rw [_root_.Layout.apply_getElem?, List.getElem?_eq_getElem hi_lt]; rfl)
        rw [hs0]; dsimp only; rw [← hdi, hsz_eq]
      have hmap_mono : ∀ s tp, map[s]? = some tp →
          ∃ k < i + 1, prog[k]? = some (.label s) ∧ exe.sizeBefore k = tp :=
        fun s tp hg => let ⟨k, hk, hgk, hof⟩ := hmap s tp hg; ⟨k, Nat.lt_succ_of_lt hk, hgk, hof⟩
      cases d with
      | label l =>
        have hemF := hneLbl l rfl; dsimp only at hp1
        by_cases hdup : map.contains l = true
        · simp [hemF, hdup] at hp1
        · simp only [hemF, hdup, Bool.false_eq_true, ↓reduceIte] at hp1
          rw [hdir'] at hp1; dsimp only at hp1
          have hmap' : ∀ s tp, (map.insert l (exe.sizeBefore i))[s]? = some tp →
              ∃ k < i + 1, prog[k]? = some (.label s) ∧ exe.sizeBefore k = tp := by
            intro s tp hget; rw [Std.HashMap.getElem?_insert] at hget
            by_cases hls : (l == s) = true
            · simp only [hls, ↓reduceIte, Option.some.injEq] at hget
              have hleq : l = s := beq_iff_eq.mp hls
              subst hleq; subst hget; exact ⟨i, Nat.lt_succ_self i, hgi, rfl⟩
            · simp only [hls, Bool.false_eq_true, ↓reduceIte] at hget; exact hmap_mono s tp hget
          rw [← hsb_succ] at hp1 hem
          exact ih (i + 1) brEm (map.insert l (exe.sizeBefore i)) (pushBytes acc bs)
            (Nat.succ_le_of_lt hi_lt) hdrop' hbr' hp1 hem hmap' sym tpc hs
      | byteArray _ | word _ _ | instr _ =>
        rw [hdir'] at hp1; dsimp only at hp1; rw [← hsb_succ] at hp1 hem
        exact ih (i + 1) brEm map (pushBytes acc bs) (Nat.succ_le_of_lt hi_lt) hdrop' hbr'
          hp1 hem hmap_mono sym tpc hs

private theorem pass1Layout_label_in_exe {rc : RelaxChoices} {prog : _root_.Program}
    {blob : LeanQbe.T.Asm.CodeBlob} {lbls : Std.HashMap String Nat} {totalSz : Nat}
    (ha : assembleX64With rc prog none = .ok blob) (hp1 : pass1Layout rc prog = .ok (lbls, totalSz))
    (baseAddr : Int64) :
    ∀ sym off, lbls[sym]? = some off →
      ∃ k < prog.length, prog[k]? = some (.label sym) ∧
        (Kraken.Layout.apply (mkX64V2Layout rc prog baseAddr) prog).sizeBefore k = off := by
  have ha0 := ha; unfold assembleX64With at ha0; dsimp only [bind, Except.bind] at ha0
  by_cases hal : rc.alignLoopHeaders = true
  · simp [hal] at ha0
  · simp only [hal, Bool.false_eq_true, ↓reduceIte, placeEntryZero, pure, Except.pure] at ha0
    rw [hp1] at ha0; dsimp only at ha0
    by_cases hlt : totalSz < 2 ^ 64
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha0
      cases hem : emitProgAux rc (fun s => lbls[s]?) prog 0 0
          (ByteArray.emptyWithCapacity totalSz) with
      | error _ => rw [hem] at ha0; cases ha0
      | ok out =>
        have hp1' : pass1Aux rc (prog.drop 0)
            ((Kraken.Layout.apply (mkX64V2Layout rc prog baseAddr) prog).sizeBefore 0)
            0 {} = .ok (lbls, totalSz) := by
          simpa [Kraken.Executable.sizeBefore, pass1Layout] using hp1
        have hem' : emitProgAux rc (fun s => lbls[s]?) (prog.drop 0)
            ((Kraken.Layout.apply (mkX64V2Layout rc prog baseAddr) prog).sizeBefore 0)
            0 (ByteArray.emptyWithCapacity totalSz) = .ok out := by
          simpa [Kraken.Executable.sizeBefore] using hem
        exact pass1_labels_in_exe_aux rc prog baseAddr lbls totalSz out (prog.drop 0) 0 0 {}
          (ByteArray.emptyWithCapacity totalSz) (Nat.zero_le _) rfl
          (by cases prog <;> rfl) hp1' hem' (fun _ _ h0 => by simp at h0)
    · simp [hlt] at ha0

/-- Host-loading predicate connecting a `LeanQbe.T.Native.CodeImage` directly to `Amd64/AsmV2`'s
`CodeBlobRefinesProg` (grounded in `XedKrakenDecodeRel` = 292 verbatim Intel XED blocks,
with zero ELF parsing and zero legacy `Amd64/Asm/*`). -/
public structure X64V2CodeLoaded
    (DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr)
    (img : CodeImage) (baseAddr : Int64) (h : _root_.Host) : Prop where
  arch_eq : img.arch = .x86_64
  blob_digest_ok : (LeanQbe.T.Asm.CodeBlob.mkChecked .x86_64 img.text).verifyDigest = true
  fits_addr : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  layout_start : @Kraken.Layout.start _ _ h.layout = baseAddr
  labels_unique : @_root_.Host.LabelsUnique h
  refines_prog : CodeBlobRefinesProg DecodeRel 15 evalWordBytesX64 x64LabelsOf
    h.prog h.layout (LeanQbe.T.Asm.CodeBlob.mkChecked .x86_64 img.text)
  entry_addr : ∀ e ∈ img.entries,
    ∃ k : Nat, h.prog[k]? = some (.label e.1) ∧
      Kraken.Executable.sizeBefore h.exe k = e.2 ∧
      (letI := h; Labels.label e.1 = baseAddr + Int64.ofNat e.2)

/-- Monotonicity of `X64V2CodeLoaded` along any decoder refinement `DecodeRel₁ → DecodeRel₂`. -/
public theorem X64V2CodeLoaded.mono
    {DecodeRel₁ DecodeRel₂ : LeanQbe.T.Asm.DecodeRelType _root_.Instr}
    (himpl : ∀ bs sz inst pc labels,
      DecodeRel₁ bs sz inst pc labels → DecodeRel₂ bs sz inst pc labels)
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded DecodeRel₁ img baseAddr h) :
    X64V2CodeLoaded DecodeRel₂ img baseAddr h where
  arch_eq := hload.arch_eq
  blob_digest_ok := hload.blob_digest_ok
  fits_addr := hload.fits_addr
  layout_start := hload.layout_start
  labels_unique := hload.labels_unique
  refines_prog := CodeBlobRefinesProg.mono himpl hload.refines_prog
  entry_addr := hload.entry_addr

/-- Every exported entry lookup `img.entry? entry = some off` resolves to exact address
`baseAddr + Int64.ofNat off` and is `x64Target.Defined` in `h`. -/
public theorem X64V2CodeLoaded.entry_label_eq
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded DecodeRel img baseAddr h)
    {entry : String} {off : Nat} (hent : img.entry? entry = some off) :
    (letI := h; Labels.label entry = baseAddr + Int64.ofNat off) ∧
    x64Target.Defined h entry := by
  have hmem := CodeImage.entry?_mem img entry off hent
  obtain ⟨k, hk, _, hlbl⟩ := hload.entry_addr (entry, off) hmem
  exact ⟨hlbl, k, hk⟩

/-- Construct a verified Kraken x86-64 `Host` family from any `assembleX64CodeImage` build. -/
@[instance_reducible] public noncomputable def x64V2HostOfBuild (rc : RelaxChoices)
    (globals : List String) (prog : _root_.Program) (img : CodeImage)
    (hbuild : assembleX64CodeImage rc globals prog = .ok img) (baseAddr : Int64) : _root_.Host :=
  let ha :=
    (assembleX64CodeImage_spec rc globals prog img hbuild).choose_spec.choose_spec.choose_spec.2.1
  have hsmall : (Kraken.Layout.apply (mkX64V2Layout rc prog baseAddr) prog).sizeBefore
      prog.length < 2 ^ 64 := by
    obtain ⟨_, _, hpl, _, _, _, ⟨hs, _⟩, _⟩ := assembleX64With_refines ha baseAddr
    rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
    · exact hs
    · cases hne
  mkX64V2Host prog (mkX64V2Layout rc prog baseAddr) hsmall

/-- Every `assembleX64CodeImage` build yields `X64V2CodeLoaded XedKrakenDecodeRel` (grounded
directly in 292 verbatim Intel XED blocks) at every non-wrapping `baseAddr`. -/
public theorem x64V2HostOfBuild_loaded (rc : RelaxChoices) (globals : List String)
    (prog : _root_.Program) (img : CodeImage)
    (hbuild : assembleX64CodeImage rc globals prog = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64V2HostOfBuild rc globals prog img hbuild baseAddr
    h.prog = prog ∧ h.layout = mkX64V2Layout rc prog baseAddr ∧
    X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h := by
  obtain ⟨blob, lbls, _, _, ha, hp1, hblobEq, harch, _, _, hentLbl, _⟩ :=
    assembleX64CodeImage_spec rc globals prog img hbuild
  obtain ⟨effProg, k₀, hpl, _, _, _, ⟨hs, hu⟩, href⟩ := assembleX64With_refines ha baseAddr
  rcases (placeEntryZero_sound hpl).2 with ⟨hk0, heff⟩ | ⟨_, hne, _⟩
  · subst hk0; subst heff
    refine ⟨rfl, rfl, {
      arch_eq := harch
      blob_digest_ok := LeanQbe.T.Asm.CodeBlob.verifyDigest_mkChecked .x86_64 img.text
      fits_addr := hfit
      layout_start := rfl
      labels_unique := hu
      refines_prog := hblobEq ▸ href
      entry_addr := fun e he => ?_ }⟩
    obtain ⟨k, _, hk, hoff⟩ := pass1Layout_label_in_exe ha hp1 baseAddr e.1 e.2 (hentLbl e he)
    let h := x64V2HostOfBuild rc globals effProg img hbuild baseAddr
    have hu' : @_root_.Host.LabelsUnique h := fun i j l hi hj => hu i j l hi hj
    have hlab : (letI := h; Labels.label e.1 = h.addrOf k) := by
      letI : _root_.Host := h; exact _root_.Host.label_eq_addrOf_of_unique hu' hk
    have haddr : h.addrOf k = baseAddr + Int64.ofNat e.2 := by
      change baseAddr + Int64.ofNat ((Kraken.Layout.apply (mkX64V2Layout rc effProg baseAddr)
        effProg).sizeBefore k) = _; rw [hoff]
    exact ⟨k, hk, hoff, hlab.trans haddr⟩
  · cases hne

/-! ## 2. SysV x86-64 Conforming Call & Return Frame Predicates (O1–O6) -/

/-- SysV x86-64 integer argument register `i ∈ {0..5}` (`rdi, rsi, rdx, rcx, r8, r9`). -/
@[expose] public def x64AbiReg : Fin 6 → Reg64
  | 0 => .rdi | 1 => .rsi | 2 => .rdx | 3 => .rcx | 4 => .r8 | 5 => .r9

/-- O4 SysV x86-64 register agreement for `abi` over `(inBufs, scrBufs)`. -/
@[expose] public def X64AbiArgsIn (abi : NativeAbi)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : MachineData) : Prop :=
  ∀ (i : Nat) (hi : i < abi.args.size) (h6 : i < 6),
    s.regs.get64 (x64AbiReg ⟨i, h6⟩) = evalNativeArg inBufs scrBufs abi.args[i]

/-- O3–O5 conforming SysV x86-64 call state matching `LeanQbe.Native.Code.call`, separating
read-only inputs (`inBufs`) from zero-initialized mutable scratch buffers (`scrBufs`). -/
public structure X64ConformingCall (img : CodeImage) (baseAddr : Int64) (abi : NativeAbi)
    (ins : NativeInputs) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop where
  matches_inputs : ArenaMatchesInputs inBufs ins
  matches_scratch : ArenaMatchesScratch scrBufs abi.scratch
  no_wrap_in : ArenaNoWrap inBufs
  no_wrap_scr : ArenaNoWrap scrBufs
  abi_wf : abi.wellFormed ins.size = true
  ra_outside : RaOutsideImage baseAddr img.text.size ra
  args_in : X64AbiArgsIn abi inBufs scrBufs s
  sp_align : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0
  mem_sep : s.dmem =⋆ (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
    (region (s.regs.get64 .rsp - BitVec.ofNat 64 bound) bound ⋆
      cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R

/-- SysV x86-64 return-state postcondition induced by `Q : BitVec 64 → Prop`: returns to `ra`,
preserves callee-saved registers and caller frame `R`, restores `rsp`, and satisfies `Q rax`. -/
@[expose] public def X64ReturnPost (s : MachineData) (ra : Int64) (bound : Nat)
    (R : Mem 64 → Prop) (Q : BitVec 64 → Prop) (st : MachineState) : Prop :=
  st.pc = ra ∧
  (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
  st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
  Q (st.data.regs.get64 .rax) ∧
  ∃ m', st.data.dmem =⋆ Eq m' ⋆
    region (s.regs.get64 .rsp - BitVec.ofNat 64 bound) (bound + 8) ⋆ R

/-- Shrink a conforming call's reserved stack region from `maxStack` down to any `bound ≤ maxStack`
by moving the unused low stack prefix into the caller frame `R`. -/
public theorem X64ConformingCall.shrink_bound
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R' := by
  let rsp := s.regs.get64 .rsp
  let P_arena := arenaMem inBufs ⋆ arenaMem scrBufs
  let P_lo := region (rsp - BitVec.ofNat 64 maxStack) (maxStack - bound)
  let P_hi := region (rsp - BitVec.ofNat 64 bound) bound
  let P_ra := cell64 rsp ra.toBitVec
  have hstep : (P_arena ⋆ ((P_lo ⋆ P_hi) ⋆ P_ra) ⋆ R) s.dmem :=
    sep_mono (fun _ hL => sep_mono_r (fun _ hS => sep_mono (fun _ hr =>
      region_split_bound rsp hble hM hr) hS) hL) hconf.mem_sep
  have hrearr : (P_arena ⋆ ((P_lo ⋆ P_hi) ⋆ P_ra) ⋆ R) =
      (P_arena ⋆ (P_hi ⋆ P_ra) ⋆ (P_lo ⋆ R)) := by
    calc (P_arena ⋆ ((P_lo ⋆ P_hi) ⋆ P_ra) ⋆ R)
      _ = (P_arena ⋆ (P_lo ⋆ (P_hi ⋆ P_ra)) ⋆ R) := by rw [sep_assoc P_lo P_hi P_ra]
      _ = ((P_arena ⋆ (P_hi ⋆ P_ra) ⋆ P_lo) ⋆ R) := by
            rw [sep_comm P_lo (P_hi ⋆ P_ra), sep_assoc P_arena (P_hi ⋆ P_ra) P_lo]
      _ = (P_arena ⋆ (P_hi ⋆ P_ra) ⋆ (P_lo ⋆ R)) := by rw [sep_assoc]
  refine ⟨P_lo ⋆ R, {
    matches_inputs := hconf.matches_inputs
    matches_scratch := hconf.matches_scratch
    no_wrap_in := hconf.no_wrap_in
    no_wrap_scr := hconf.no_wrap_scr
    abi_wf := hconf.abi_wf
    ra_outside := hconf.ra_outside
    args_in := hconf.args_in
    sp_align := hconf.sp_align
    mem_sep := sep_cast hstep hrearr
  }⟩

/-! ## 3. Operational Kraken x86-64 Trace Semantics (`X64Steps`) & Soundness/Totality -/

/-- Dual angelic/operational reachability of a single Kraken x86-64 `Effects` tree. -/
@[expose] public def x64EffectsReach (st' : MachineState) : Effects → Prop
  | .done a => st' = a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | @Effects.undefined α _ cont => ∃ v : α, x64EffectsReach st' (cont v)
  | .require_read_access _ cont => x64EffectsReach st' (cont ())
  | .require_write_access _ cont => x64EffectsReach st' (cont ())
  | .require_exec_access _ cont => x64EffectsReach st' (cont ())

public theorem x64EffectsReach_sound (eff : Effects) {P : MachineState → Prop}
    {st' : MachineState} (hall : eff.All P) (hr : x64EffectsReach st' eff) : P st' := by
  induction eff with
  | done a => cases hr; exact hall
  | unimplemented _ | gp_unaligned _ _ | divide_error
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact hr.elim
  | undefined _ ih => rcases hr with ⟨v, hv⟩; exact ih v (hall v) hv
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall hr

public theorem x64EffectsReach_exists (eff : Effects) {P : MachineState → Prop}
    (hall : eff.All P) : ∃ st', x64EffectsReach st' eff ∧ P st' := by
  induction eff with
  | done a => exact ⟨a, rfl, hall⟩
  | unimplemented _ | gp_unaligned _ _ | divide_error
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact hall.elim
  | @undefined α inst _ ih =>
    obtain ⟨st', hr, hp⟩ := ih (inst.from_hash 0) (hall (inst.from_hash 0))
    exact ⟨st', ⟨inst.from_hash 0, hr⟩, hp⟩
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall

/-- Operational single-step transition relation dual to `Kraken.X64.step1`. -/
@[expose] public def x64StepRel [Layout] (e : Executable) (s st' : MachineState) : Prop :=
  x64EffectsReach st' (Executable.step e s .done)

public theorem x64StepRel_sound [Layout] {e : Executable} {s st' : MachineState}
    {P : MachineState → Prop} (hstep : step1 e s P) (hr : x64StepRel e s st') : P st' :=
  x64EffectsReach_sound (Executable.step e s .done) hstep hr

public theorem x64StepRel_exists [Layout] {e : Executable} {s : MachineState}
    {P : MachineState → Prop} (hstep : step1 e s P) :
    ∃ st', x64StepRel e s st' ∧ P st' :=
  x64EffectsReach_exists (Executable.step e s .done) hstep

/-- Multi-step operational trace relation (`x64StepRel*`) on Kraken x86-64. -/
public inductive X64Steps [Layout] (e : Executable) : MachineState → MachineState → Prop where
  | refl (st : MachineState) : X64Steps e st st
  | step {st st₁ st₂ : MachineState} :
      x64StepRel e st st₁ → X64Steps e st₁ st₂ → X64Steps e st st₂

/-- Per-input operational totality: every `Eventually (step1 e) P st₀` proof produces at least one
concrete `X64Steps` trace ending in a state satisfying `P`. -/
public theorem x64_eventually_exists_steps [Layout] {e : Executable} {P : MachineState → Prop}
    {st₀ : MachineState} (hev : Eventually (step1 e) P st₀) :
    ∃ st', X64Steps e st₀ st' ∧ P st' := by
  induction hev with
  | done s hp => exact ⟨s, .refl s, hp⟩
  | step s _ hs _ ih =>
    obtain ⟨m, hr, hmid⟩ := x64StepRel_exists hs
    obtain ⟨st', hsteps, hp⟩ := ih m hmid
    exact ⟨st', .step hr hsteps, hp⟩

private theorem dropWhile_eq_nil_of_forall {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = true) → xs.dropWhile p = []
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [List.dropWhile_cons, hall x (List.mem_cons_self ..), ↓reduceIte]
    exact dropWhile_eq_nil_of_forall p xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem x64_directivesAtAddress_eq_nil_of_ra_outside
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded DecodeRel img baseAddr h)
    {ra : Int64} (hra : RaOutsideImage baseAddr img.text.size ra) :
    Kraken.Executable.directivesAtAddress (@Host.exe h) ra = [] := by
  let exe : Kraken.Executable _root_.Instr ConstExpr := @Host.exe h
  have hstart : Kraken.Executable.startAddr exe = baseAddr := hload.layout_start
  have htot : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length =
      img.text.size := by
    have hs := hload.refines_prog.1
    have hlen : (Kraken.Executable.program exe).length = h.prog.length := by
      simp [exe, Host.exe, Kraken.Layout.apply]
    rw [hlen]; exact hs.symm
  have hfit := hload.fits_addr
  have hall : ∀ x ∈ Kraken.Executable.withAddresses exe, decide (x.addr ≠ ra) = true := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
    have hget := Kraken.Executable.getElem?_withAddresses_mk
      (Kraken.Executable.program exe) (Kraken.Executable.startAddr exe) k
    rw [show (Kraken.Executable.withAddresses exe)[k]? = some x by
      rw [List.getElem?_eq_getElem hk, hxk]] at hget
    cases hp : (Kraken.Executable.program exe)[k]? with
    | none => rw [hp] at hget; cases hget
    | some c =>
      rw [hp] at hget; simp only [Option.map_some, Option.some.injEq] at hget
      have haddr : x.addr = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k) := by
        rw [hget]; change Kraken.Executable.startAddr exe +
          Int64.ofNat (Kraken.Executable.sizeBefore exe k) = _; rw [hstart]
      have hle : Kraken.Executable.sizeBefore exe k ≤ img.text.size := by
        rw [← htot]; exact Kraken.Executable.sizeBefore_le_total exe k
      have hnat : x.addr.toUInt64.toNat =
          baseAddr.toUInt64.toNat + Kraken.Executable.sizeBefore exe k := by
        rw [haddr]
        have haddNat :
            (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat =
            (baseAddr.toBitVec.toNat +
              (Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat) % 2 ^ 64 := by
          simp [Int64.toBitVec_add, BitVec.toNat_add]
        change (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat = _
        rw [haddNat, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
        have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
        omega
      refine decide_eq_true fun heq => ?_
      have hn := congrArg (fun v => v.toUInt64.toNat) heq
      rw [hnat] at hn; rcases hra with hlt | hgt <;> omega
  change (((Kraken.Executable.withAddresses exe).dropWhile (·.addr ≠ ra)).takeWhile
    (·.addr = ra)).map (·.toSized) = []
  rw [dropWhile_eq_nil_of_forall _ _ hall]; rfl

/-- When `ra` lies strictly outside `[baseAddr, baseAddr + img.text.size]` of an `X64V2CodeLoaded`
image, `x64StepRel` stutters at `pc = ra` (`x64StepRel e st st' ↔ st' = st`). -/
public theorem x64_stepRel_stutter_of_ra_outside
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host} {ra : Int64}
    (hload : X64V2CodeLoaded DecodeRel img baseAddr h)
    (hra : RaOutsideImage baseAddr img.text.size ra) :
    letI := h
    ∀ st st', st.pc = ra → (x64StepRel (@Host.exe h) st st' ↔ st' = st) := by
  letI : _root_.Host := h
  intro ⟨data, pc⟩ st' hpc; dsimp only at hpc; subst hpc
  unfold x64StepRel Executable.step
  rw [x64_directivesAtAddress_eq_nil_of_ra_outside hload hra]
  simp [Directives.interp, x64EffectsReach]

private theorem x64Steps_stutter_of_pc_eq [Layout] {e : Executable} {ra : Int64}
    (hstutter : ∀ st st', st.pc = ra → (x64StepRel e st st' ↔ st' = st))
    {st st' : MachineState} (hsteps : X64Steps e st st') (hpc : st.pc = ra) : st' = st := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih => obtain rfl := (hstutter _ _ hpc).mp hs; exact ih hpc

/-- Fundamental operational soundness of `Eventually (step1 e)` against `X64Steps`: every
operational trace reaching `st'.pc = ra` (where `x64StepRel` stutters outside the code image)
satisfies every `Eventually`-proved postcondition `P`. -/
public theorem x64_eventually_sound_at_ra [Layout] {e : Executable} {ra : Int64}
    (hstutter : ∀ st st', st.pc = ra → (x64StepRel e st st' ↔ st' = st))
    {P : MachineState → Prop} {st₀ st' : MachineState}
    (hev : Eventually (step1 e) (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : X64Steps e st₀ st') (hpc : st'.pc = ra) : P st' := by
  induction hev with
  | done s hp => rw [x64Steps_stutter_of_pc_eq hstutter hsteps hp.1]; exact hp.2
  | step _ _ hs _ ih =>
    cases hsteps with
    | refl => exact ih st' (x64StepRel_sound hs ((hstutter st' st' hpc).mpr rfl)) (.refl st')
    | step hsr hrest => exact ih _ (x64StepRel_sound hs hsr) hrest

/-- Split the `2048`-byte stack reservation of `x64InitMem 2048 ra bs` for ANY `b ≤ 2048` and ANY
payload `bs.length ≤ maxNativeArenaBytes` (`2^40` B). -/
public theorem x64_initMem_split_bound (ra : Int64) (bs : List UInt8) (b : Nat)
    (hb : b ≤ maxNativeStack) (hbs : bs.length ≤ maxNativeArenaBytes) :
    x64InitMem maxNativeStack ra bs =⋆
      Eq (bs.At 0x1000#64) ⋆
      (region (0x0ff8#64 - BitVec.ofNat 64 b) b ⋆ cell64 0x0ff8#64 ra.toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) := by
  let stkRem := (stackZeros maxNativeStack).take (maxNativeStack - b)
  let stkTop := (stackZeros maxNativeStack).drop (maxNativeStack - b)
  have hzs : (stackZeros maxNativeStack).length = maxNativeStack := stackZeros_length _
  have hcat : stackZeros maxNativeStack = stkRem ++ stkTop :=
    (List.take_append_drop (maxNativeStack - b) (stackZeros maxNativeStack)).symm
  have hremLen : stkRem.length = maxNativeStack - b := by simp [stkRem, hzs]
  have htopLen : stkTop.length = b := by simp [stkTop, hzs]; omega
  have hlenS : stkRem.length + stkTop.length ≤ 2 ^ 64 := by
    rw [hremLen, htopLen]; unfold maxNativeStack at *; omega
  have haddr := bv64_sub_add_sub 0x0ff8#64 hb
  have hsplit : Eq ((stackZeros maxNativeStack).At (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) =
      (Eq (stkRem.At (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) ⋆
       Eq (stkTop.At (0x0ff8#64 - BitVec.ofNat 64 b))) := by
    rw [hcat]
    have e := Mem.At_append_sep stkRem stkTop (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack) hlenS
    rwa [hremLen, haddr] at e
  let raBytes : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
  have hraLen : raBytes.length = 8 := Int.toBytes_length 8 _
  have hsp : (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack) + BitVec.ofNat 64 maxNativeStack =
      0x0ff8#64 := BitVec.sub_add_cancel _ _
  have h1000 : (0x0ff8#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x1000#64 := by decide
  have hlen1 : (stackZeros maxNativeStack).length + (raBytes ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hraLen]; unfold maxNativeStack maxNativeArenaBytes at *; omega
  have hlen2 : raBytes.length + bs.length ≤ 2 ^ 64 := by
    rw [hraLen]; unfold maxNativeArenaBytes at *; omega
  have h1 : Eq ((stackZeros maxNativeStack ++ (raBytes ++ bs)).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) =
      (Eq ((stackZeros maxNativeStack).At (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) ⋆
       Eq ((raBytes ++ bs).At 0x0ff8#64)) := by
    have e := Mem.At_append_sep (stackZeros maxNativeStack) (raBytes ++ bs)
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack) hlen1
    rwa [hzs, hsp] at e
  have h2 : Eq ((raBytes ++ bs).At 0x0ff8#64) =
      (Eq (raBytes.At 0x0ff8#64) ⋆ Eq (bs.At 0x1000#64)) := by
    have e := Mem.At_append_sep raBytes bs 0x0ff8#64 hlen2
    rwa [hraLen, h1000] at e
  let P_rem := Eq (stkRem.At (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack))
  let P_stk := Eq (stkTop.At (0x0ff8#64 - BitVec.ofNat 64 b))
  let P_ra := cell64 0x0ff8#64 ra.toBitVec
  let P_bs := Eq (bs.At 0x1000#64)
  have hrearr : ((P_rem ⋆ P_stk) ⋆ (P_ra ⋆ P_bs)) = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by
    calc ((P_rem ⋆ P_stk) ⋆ (P_ra ⋆ P_bs))
      _ = (P_rem ⋆ (P_stk ⋆ (P_ra ⋆ P_bs))) := by rw [sep_assoc]
      _ = (P_rem ⋆ ((P_stk ⋆ P_ra) ⋆ P_bs)) := by rw [sep_assoc]
      _ = (((P_stk ⋆ P_ra) ⋆ P_bs) ⋆ P_rem) := by rw [sep_comm]
      _ = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by rw [sep_comm (P_stk ⋆ P_ra) P_bs]
  have hEq : Eq (x64InitMem maxNativeStack ra bs) = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by
    change Eq (((stackZeros maxNativeStack ++ raBytes) ++ bs).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) = _
    rw [List.append_assoc, h1, h2, hsplit]; exact hrearr
  have hbase : ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) (x64InitMem maxNativeStack ra bs) := by rw [← hEq]
  exact sep_mono (fun _ hL => sep_mono_r
    (fun _ hM => sep_mono (fun _ hm => ⟨stkTop, htopLen, hm.symm⟩) hM) hL) hbase

/-- Universal SysV x86-64 conforming-call builder for ANY `img` (`text.size < 2^63` with valid
`entry`), ANY `abi`, and ANY `ins` satisfying `nativeArenaDom abi maxBytes ins = true`
(`maxBytes ≤ 2^40`). -/
public theorem x64_conformingCall_of_dom
    {img : CodeImage} {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.text.size)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    {ins : NativeInputs} (hdom : nativeArenaDom abi maxBytes ins = true) :
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R := by
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom; simpa using hx
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs 0x1000#64 inList
  let scrPtr0 : BitVec 64 := 0x1000#64 + BitVec.ofNat 64 inList.flatten.length
  let scrBufs := layoutBufs scrPtr0 scrList
  let payload : List UInt8 := (inList ++ scrList).flatten
  have hscrFlat : scrList.flatten.length = abi.scratch.toList.sum := by
    rw [list_flatten_length_eq_sum]; simp [scrList, List.map_map, Function.comp_def]
  have hinFlat : inList.flatten.length = (ins.toList.map List.length).sum :=
    list_flatten_length_eq_sum inList
  have hpayLen : payload.length ≤ maxNativeArenaBytes := by
    have hfl : payload.length = inList.flatten.length + scrList.flatten.length := by
      simp [payload, List.flatten_append, List.length_append]
    omega
  let argVal (i : Nat) : BitVec 64 :=
    if h : i < abi.args.size then evalNativeArg inBufs scrBufs abi.args[i] else 0#64
  let args0 : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
  let s := x64InitState (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack payload args0
  have hspEq : s.regs.get64 .rsp = 0x0ff8#64 :=
    x64Init.get_sp (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack payload args0
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At 0x1000#64) := by
    have h1 := layoutBufs_arenaMem 0x1000#64 (inList ++ scrList) (by
      change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  have hmemA : s.dmem =⋆ (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
        cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) := by
    rw [hspEq]
    exact sep_mono (fun _ hL => sep_mono (fun _ heq => heq ▸ hpayMem) hL)
      (x64_initMem_split_bound 0x1234 payload maxNativeStack (Nat.le_refl _) hpayLen)
  have hargsIn := x64Init.argsIn (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack payload
    (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ()) (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : x64Target.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm
  subst hlocsEq
  rcases htrel with _ | ⟨hrdi, _ | ⟨hrsi, _ | ⟨hrdx, _ | ⟨hrcx, _ | ⟨hr8, _ | ⟨hr9, _⟩⟩⟩⟩⟩⟩
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    change 0x400000 + img.text.size < 2 ^ 64; omega
  have hscrPtr0 : scrPtr0.toNat = 0x1000 + inList.flatten.length := by
    change (0x1000#64 + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold maxNativeArenaBytes at hmax; omega
  refine ⟨0x400000, off, inBufs, scrBufs, s, 0x1234,
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)),
    hfit0, hoffEq, hoffLt, {
      matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
        have h := layoutBufs_getElem_snd 0x1000#64 inList i (by simpa [inList] using hi)
        simpa [inBufs, inList] using h⟩
      matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
        have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
        simpa [scrBufs, scrList] using h⟩
      no_wrap_in := layoutBufs_noWrap 0x1000#64 inList (by
        change 0x1000 + inList.flatten.length < 2 ^ 64
        unfold maxNativeArenaBytes at hmax; omega)
      no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
        rw [hscrPtr0]; unfold maxNativeArenaBytes at hmax; omega)
      abi_wf := habiWf
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, h6 with
        | 0, _ => exact hrdi.2.trans (dite_eq_left hi)
        | 1, _ => exact hrsi.2.trans (dite_eq_left hi)
        | 2, _ => exact hrdx.2.trans (dite_eq_left hi)
        | 3, _ => exact hrcx.2.trans (dite_eq_left hi)
        | 4, _ => exact hr8.2.trans (dite_eq_left hi)
        | 5, _ => exact hr9.2.trans (dite_eq_left hi)
      sp_align := by rw [hspEq]; decide
      mem_sep := hmemA
    }⟩

/-! ## 4. Sound Operational `NativeSem` Instantiations & Generic Lifting -/

/-- Conforming call-site existence predicate for `img`, `entry`, `abi`, `domOk`, `maxStack`. -/
public abbrev X64V2HostConfEx (img : CodeImage) (entry : String) (abi : NativeAbi)
    (domOk : NativeDom) (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R

/-- Host-pinned operational SysV x86-64 `NativeSem` grounded in `X64V2CodeLoaded DecodeRel`
(e.g., `XedKrakenDecodeRel` = 292 verbatim Intel XED blocks) and `X64Steps`. -/
@[expose] public def x64V2HostNativeSem (DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr)
    (hostOf : Int64 → _root_.Host) (maxStack : Nat := maxNativeStack) : NativeSem where
  arch := .x86_64
  mayReturn := fun img entry abi ins rc =>
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      X64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr) ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
      (letI := hostOf baseAddr
       X64Steps (@Host.exe (hostOf baseAddr)) ⟨s, baseAddr + Int64.ofNat off⟩ st') ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = rc
  wp := fun img entry abi domOk Q =>
    ∃ bound, bound ≤ maxStack ∧ maxStack < 2 ^ 64 ∧
      X64V2HostConfEx img entry abi domOk maxStack ∧
      (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        X64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr) ∧
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
            letI := hostOf baseAddr
            Eventually (step1 (@Host.exe (hostOf baseAddr)))
              (X64ReturnPost s ra bound R (Q ins)) ⟨s, baseAddr + Int64.ofNat off⟩)
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨bound, hle, hM, hconfEx, hwp⟩
    refine ⟨bound, hle, hM, hconfEx, fun baseAddr hfit => ?_⟩
    obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
    refine ⟨hload, fun off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
    letI := hostOf baseAddr
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hrsp, hp, hmem⟩ => ⟨hpc, hcal, hrsp, himpl ins _ hdom hp, hmem⟩)
      (hcall off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins rc ⟨bound, hle, hM, _, hwp⟩ hdom hmay
    rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrax⟩
    obtain ⟨_, hcall⟩ := hwp baseAddr hfit
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    letI := hostOf baseAddr
    have hev : Eventually (step1 (@Host.exe (hostOf baseAddr)))
        (fun st => st.pc = ra ∧ Q ins (st.data.regs.get64 .rax))
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2.1⟩)
        (hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    have hq := x64_eventually_sound_at_ra
      (x64_stepRel_stutter_of_ra_outside hload hconfMax.ra_outside) hev hsteps hpc
    rwa [hrax] at hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨bound, hle, hM, hconfEx, hwp⟩ hdom
    obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    letI := hostOf baseAddr
    obtain ⟨st', hsteps, hpost⟩ := x64_eventually_exists_steps
      (hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    exact ⟨st'.data.regs.get64 .rax, baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpost.1, rfl⟩

/-- Host-universal conforming call-site existence predicate over `X64V2CodeLoaded DecodeRel`. -/
public abbrev X64V2NativeConfEx
    (DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr) (img : CodeImage) (entry : String)
    (abi : NativeAbi) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (h : _root_.Host) (off : Nat)
      (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      X64V2CodeLoaded DecodeRel img baseAddr h ∧ img.entry? entry = some off ∧
      off < img.text.size ∧ X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R

/-- Host-independent operational SysV x86-64 `NativeSem` universal over all `Kraken.X64.Host`
instances witnessing `X64V2CodeLoaded DecodeRel`. -/
@[expose] public def x64V2NativeSem (DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr)
    (maxStack : Nat := maxNativeStack) : NativeSem where
  arch := .x86_64
  mayReturn := fun img entry abi ins rc =>
    ∃ (baseAddr : Int64) (h : _root_.Host) (off : Nat)
      (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧ X64V2CodeLoaded DecodeRel img baseAddr h ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
      (letI := h; X64Steps (@Host.exe h) ⟨s, baseAddr + Int64.ofNat off⟩ st') ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = rc
  wp := fun img entry abi domOk Q =>
    ∃ bound, bound ≤ maxStack ∧ maxStack < 2 ^ 64 ∧
      X64V2NativeConfEx DecodeRel img entry abi domOk maxStack ∧
      (∀ (baseAddr : Int64) (h : _root_.Host),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        X64V2CodeLoaded DecodeRel img baseAddr h →
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
            letI := h
            Eventually (step1 (@Host.exe h))
              (X64ReturnPost s ra bound R (Q ins)) ⟨s, baseAddr + Int64.ofNat off⟩)
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨bound, hle, hM, hconfEx, hwp⟩
    refine ⟨bound, hle, hM, hconfEx, fun baseAddr h hfit hload off hent hoff ins hdom
        inBufs scrBufs s ra R hconf => ?_⟩
    letI := h
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hrsp, hp, hmem⟩ => ⟨hpc, hcal, hrsp, himpl ins _ hdom hp, hmem⟩)
      (hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins rc ⟨bound, hle, hM, _, hwp⟩ hdom hmay
    rcases hmay with ⟨baseAddr, h, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrax⟩
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    letI := h
    have hev : Eventually (step1 (@Host.exe h))
        (fun st => st.pc = ra ∧ Q ins (st.data.regs.get64 .rax))
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    have hq := x64_eventually_sound_at_ra
      (x64_stepRel_stutter_of_ra_outside hload hconfMax.ra_outside) hev hsteps hpc
    rwa [hrax] at hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨bound, hle, hM, hconfEx, hwp⟩ hdom
    obtain ⟨baseAddr, h, off, inBufs, scrBufs, s, ra, R, hfit, hload, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    letI := h
    obtain ⟨st', hsteps, hpost⟩ := x64_eventually_exists_steps
      (hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    exact ⟨st'.data.regs.get64 .rax, baseAddr, h, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpost.1, rfl⟩

/-- Any operational `Returns` witness on a verified `hostOf` lifts into host-free `x64V2NativeSem`
via `CodeImage.Returns.mono_sem`. -/
public theorem x64V2HostNativeSem_returns_to_x64V2NativeSem
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (hret : img.Returns (x64V2HostNativeSem DecodeRel hostOf maxStack) entry abi ins rc) :
    img.Returns (x64V2NativeSem DecodeRel maxStack) entry abi ins rc :=
  CodeImage.Returns.mono_sem (sem₁ := x64V2NativeSem DecodeRel maxStack)
    (sem₂ := x64V2HostNativeSem DecodeRel hostOf maxStack)
    (fun ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st', hfit, hload, hent, hoff, hconf,
        hsteps, hpc, hrax⟩ => ⟨baseAddr, hostOf baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconf, hsteps, hpc, hrax⟩) hret

/-- Any universal `x64V2NativeSem` specification refines any `X64V2CodeLoaded` `hostOf`. -/
public theorem x64V2NativeSem_refines_x64V2HostNativeSem
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {domOk : NativeDom} {entry : String}
    {abi : NativeAbi} {Q : NativePost}
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      X64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr))
    (hspec : img.Spec (x64V2NativeSem DecodeRel maxStack) domOk entry abi Q) :
    img.Spec (x64V2HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q := by
  refine CodeImage.Spec.mono_sem (sem₁ := x64V2NativeSem DecodeRel maxStack)
    (sem₂ := x64V2HostNativeSem DecodeRel hostOf maxStack) rfl ?_ hspec
  intro P ⟨bound, hle, hM, hconfEx, hwp⟩
  refine ⟨bound, hle, hM, fun ins hdom => ?_, fun baseAddr hfit =>
      ⟨hloadAll baseAddr hfit, hwp baseAddr (hostOf baseAddr) hfit (hloadAll baseAddr hfit)⟩⟩
  obtain ⟨baseAddr, _, off, inBufs, scrBufs, s, ra, R, hfit, _, hent, hoff, hconf⟩ :=
    hconfEx ins hdom
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconf⟩

/-- Decoder-narrowing monotonicity for `x64V2HostNativeSem`. -/
public theorem x64V2HostNativeSem_mono_decode
    {DecodeRel₁ DecodeRel₂ : LeanQbe.T.Asm.DecodeRelType _root_.Instr}
    (himpl : ∀ bs sz inst pc labels,
      DecodeRel₁ bs sz inst pc labels → DecodeRel₂ bs sz inst pc labels)
    {hostOf : Int64 → _root_.Host} {maxStack : Nat} {img : CodeImage}
    {domOk : NativeDom} {entry : String} {abi : NativeAbi} {Q : NativePost}
    (hspec : img.Spec (x64V2HostNativeSem DecodeRel₁ hostOf maxStack) domOk entry abi Q) :
    img.Spec (x64V2HostNativeSem DecodeRel₂ hostOf maxStack) domOk entry abi Q := by
  refine CodeImage.Spec.mono_sem (sem₁ := x64V2HostNativeSem DecodeRel₁ hostOf maxStack)
    (sem₂ := x64V2HostNativeSem DecodeRel₂ hostOf maxStack) rfl ?_ hspec
  intro P ⟨bound, hle, hM, hconfEx, hwp⟩
  exact ⟨bound, hle, hM, hconfEx, fun baseAddr hfit =>
    let ⟨hl, hc⟩ := hwp baseAddr hfit; ⟨hl.mono himpl, hc⟩⟩

/-- Generic `FnSpec` -> domain-gated `CodeImage.Spec` lifting theorem for a pinned `Host` family
`hostOf` loaded via `X64V2CodeLoaded`. -/
public theorem x64V2_hostSpec_of_fnSpec
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {as : List Ty} {spec : Spec as [i64]} {bound nX : Nat} {Q : NativePost}
    (hwf : img.WellFormed (x64V2HostNativeSem DecodeRel hostOf maxStack) entry abi)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hbound : bound ≤ maxStack) (hM : maxStack < 2 ^ 64)
    (hconfEx : X64V2HostConfEx img entry abi domOk maxStack)
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      X64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr) ∧
      x64Target.FnSpec (hostOf baseAddr) entry spec bound nX)
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val as, x64Target.ArgsIn args s ∧
          spec args m (fun rets _ => ∃ rc, rets = (rc, ()) ∧ Q ins rc) (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q := by
  refine ⟨hwf, hdomAbi, bound, hbound, hM, hconfEx, fun baseAddr hfit => ?_⟩
  obtain ⟨hload, hfn⟩ := hloadAll baseAddr hfit
  refine ⟨hload, fun off hent _ ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  obtain ⟨m, hm, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  obtain ⟨args, hargs, hspec⟩ := hpre baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
  letI : _root_.Host := hostOf baseAddr; rw [← hlbl]
  refine eventually_weaken _ _ _ _ ?_
    (x64_of_returns (hh := hostOf baseAddr) hfn hspec s ra R hargs hconf.sp_align hmEq)
  rintro st ⟨hpc, hcal, hrsp, _, m', ⟨rc, rfl, hq⟩, hrets, hmem'⟩
  have hrax : st.data.regs.get64 .rax = rc := x64Init.retsIn_singleton rc st.data hrets
  exact ⟨hpc, hcal, hrsp, hrax ▸ hq, m', hmem'⟩

/-- Operational observation constructor for `x64V2HostNativeSem`. -/
public theorem x64V2_returns_of_eventually
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (baseAddr₀ : Int64) (hfit₀ : baseAddr₀.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hload : X64V2CodeLoaded DecodeRel img baseAddr₀ (hostOf baseAddr₀))
    (off : Nat) (hent : img.entry? entry = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop)
    (hconf : X64ConformingCall img baseAddr₀ abi ins inBufs scrBufs s ra maxStack R)
    (hev : letI := hostOf baseAddr₀
      Eventually (step1 (@Host.exe (hostOf baseAddr₀)))
        (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = rc) ⟨s, baseAddr₀ + Int64.ofNat off⟩) :
    img.Returns (x64V2HostNativeSem DecodeRel hostOf maxStack) entry abi ins rc := by
  letI := hostOf baseAddr₀
  obtain ⟨st', hsteps, hpc, hrax⟩ := x64_eventually_exists_steps hev
  exact ⟨baseAddr₀, off, inBufs, scrBufs, s, ra, R, st', hfit₀, hload, hent, hoff, hconf,
    hsteps, hpc, hrax⟩

private theorem x64_fnSpec_cast_rs {h : _root_.Host} {nm : Sym} {as rs : List Ty}
    {bound nX : Nat} {S : Spec as rs} (heq : rs = [i64])
    (hs : x64Target.FnSpec h nm S bound nX) : x64Target.FnSpec h nm (heq ▸ S) bound nX := by
  subst heq; exact hs

private theorem x64_spec_cast_rs {as rs : List Ty} {S : Spec as rs} (heq : rs = [i64])
    {args : Tup Val as} {m : Mem 64} {Q : BitVec 64 → Prop}
    (hs : S args m (fun rets _ => ∃ rv : BitVec 64,
      rets = (heq ▸ (rv, ()) : Tup Val rs) ∧ Q rv) (fun _ _ _ _ => False)) :
    (heq ▸ S) args m (fun rets _ => ∃ rv : BitVec 64, rets = (rv, ()) ∧ Q rv)
      (fun _ _ _ _ => False) := by
  subst heq; exact hs

/-- Zero-reproof composition lifting any closed x86-64 `LinkedCert` assembled via `Amd64/AsmV2`
(`assembleX64CodeImage`) directly onto `CodeImage.Spec` grounded in `XedKrakenDecodeRel` (292
verbatim Intel XED blocks). -/
public theorem x64V2_linkedCert_native_spec
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {rc : RelaxChoices} {globals : List String} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals cert.code = .ok img)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns) (hg : f.name ∈ globals)
    {maxStack : Nat} (hbound : cert.bound f.name ≤ maxStack) (hM : maxStack < 2 ^ 64)
    {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    (hscrWf : abi.scratchWellFormed = true)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hconfEx : X64V2HostConfEx img f.name abi domOk maxStack)
    (hleg : x64LegalTarget.legalSig f.rs = [i64])
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra (cert.bound f.name) R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val (x64LegalTarget.legalSig f.as), x64Target.ArgsIn args s ∧
          legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)
            args m (fun rets _ => ∃ rv : BitVec 64,
              rets = (hleg ▸ (rv, ()) : Tup Val (x64LegalTarget.legalSig f.rs)) ∧ Q ins rv)
            (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem XedKrakenDecodeRel
        (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack)
      domOk f.name abi Q := by
  obtain ⟨_, _, _, _, _, _, _, harch, _, _, _, hcov⟩ :=
    assembleX64CodeImage_spec rc globals cert.code img hbuild
  have hwf : img.WellFormed (x64V2HostNativeSem XedKrakenDecodeRel
      (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack) f.name abi :=
    ⟨harch, hcov f.name hg, hscrWf⟩
  let specOrig : Spec (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs) :=
    legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
      (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)
  refine x64V2_hostSpec_of_fnSpec (as := x64LegalTarget.legalSig f.as) (spec := hleg ▸ specOrig)
    (nX := nX) hwf hdomAbi hbound hM hconfEx ?_ ?_
  · intro baseAddr hfit
    obtain ⟨hprog, _, hload⟩ :=
      x64V2HostOfBuild_loaded rc globals cert.code img hbuild baseAddr hfit
    have hc : cert.code.IsInfixAt
        (x64V2HostOfBuild rc globals cert.code img hbuild baseAddr).prog 0 := by
      rw [hprog]; exact List.prefix_refl _
    exact ⟨hload, x64_fnSpec_cast_rs hleg (cert.fnSpec _ Γ 0 hc
      (fun i j l hi hj => hload.labels_unique i j l hi hj) hacyc hwfFns hwp
      (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      (fun _ hx => nomatch hx) hf).2⟩
  · intro baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
    obtain ⟨args, hargs, hsp⟩ := hpre baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
    exact ⟨args, hargs, x64_spec_cast_rs hleg hsp⟩

private theorem mem_chunk_of_mem_scc {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {f : Fn} :
    ∀ {chunks : List (Chunk T lt exits nX)},
      f ∈ sccChunksFns chunks → ∃ c ∈ chunks, f ∈ c.fns
  | [], h => by simp [sccChunksFns] at h
  | c₀ :: cs, h => by
    dsimp only [sccChunksFns] at h
    rcases List.mem_append.mp h with h0 | hcs
    · exact ⟨c₀, List.mem_cons_self, h0⟩
    · obtain ⟨c', hc', hfc'⟩ := mem_chunk_of_mem_scc hcs
      exact ⟨c', List.mem_cons_of_mem _ hc', hfc'⟩

/-- Zero-reproof composition lifting any closed x86-64 `LinkedCertScc` assembled via
`Amd64/AsmV2` (`assembleX64CodeImage`) directly onto `CodeImage.Spec` grounded in
`XedKrakenDecodeRel`. -/
public theorem x64V2_linkedCertScc_native_spec
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {rc : RelaxChoices} {globals : List String} {img : CodeImage}
    (hbuild : assembleX64CodeImage rc globals cert.code = .ok img)
    (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    {f : Fn} (hf : f ∈ mod.fns) (hg : f.name ∈ globals)
    {maxStack : Nat} (hbound : cert.bound f.name ≤ maxStack) (hM : maxStack < 2 ^ 64)
    {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    (hscrWf : abi.scratchWellFormed = true)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hconfEx : X64V2HostConfEx img f.name abi domOk maxStack)
    (hleg : x64LegalTarget.legalSig f.rs = [i64])
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra (cert.bound f.name) R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val (x64LegalTarget.legalSig f.as), x64Target.ArgsIn args s ∧
          legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False))) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)
            args m (fun rets _ => ∃ rv : BitVec 64,
              rets = (hleg ▸ (rv, ()) : Tup Val (x64LegalTarget.legalSig f.rs)) ∧ Q ins rv)
            (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem XedKrakenDecodeRel
        (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack)
      domOk f.name abi Q := by
  obtain ⟨_, _, _, _, _, _, _, harch, _, _, _, hcov⟩ :=
    assembleX64CodeImage_spec rc globals cert.code img hbuild
  have hwf : img.WellFormed (x64V2HostNativeSem XedKrakenDecodeRel
      (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack) f.name abi :=
    ⟨harch, hcov f.name hg, hscrWf⟩
  let specOrig : Spec (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs) :=
    legalEnv x64LegalTarget (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False))) f.name
      (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)
  refine x64V2_hostSpec_of_fnSpec (as := x64LegalTarget.legalSig f.as) (spec := hleg ▸ specOrig)
    (nX := nX) hwf hdomAbi hbound hM hconfEx ?_ ?_
  · intro baseAddr hfit
    obtain ⟨hprog, _, hload⟩ :=
      x64V2HostOfBuild_loaded rc globals cert.code img hbuild baseAddr hfit
    refine ⟨hload, ?_⟩
    let h := x64V2HostOfBuild rc globals cert.code img hbuild baseAddr
    have hp := checkLinkSccList_parts cert.linkCheck
    have hnd :
        ((sccChunksFns cert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
      simpa using (List.nodup_append.mp hp.2.2.2.2.1).1
    have hc : (sccChunksCode cert.chunks).IsInfixAt (x64Target.mach.prog h) 0 := by
      change cert.code.IsInfixAt h.prog 0; rw [hprog]; exact List.prefix_refl _
    obtain ⟨c, hcin, hfcin⟩ := mem_chunk_of_mem_scc (cert.fns_eq ▸ hf)
    have hfn := (linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False)
      cert.chunks 0 hc (fun i j l hi hj => hload.labels_unique i j l hi hj) hp.1 cert.callsCheck hnd
      (fun g hg => hwfFns g (cert.fns_eq ▸ hg)) (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hp.2.1
      (fun _ hx => nomatch hx) c hcin f hfcin).2
    rw [← cert.bound_eq_chunk hcin (List.mem_map_of_mem hfcin)] at hfn
    exact x64_fnSpec_cast_rs hleg hfn
  · intro baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
    obtain ⟨args, hargs, hsp⟩ := hpre baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
    exact ⟨args, hargs, x64_spec_cast_rs hleg hsp⟩

/-! ## 5. Verified `LratBytes` (`lrat_check_bytes`) via `Amd64/AsmV2` (`XedKrakenDecodeRel`) -/

/-- SysV x86-64 C ABI for `lrat_check_bytes` with zeroed mutable scratch `#[workLen]`. -/
@[expose] public def lratAbi (workLen : Nat := 512) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable input domain for `lrat_check_bytes` (`cnf`, `prf`, combined size `≤ 2^40` B). -/
@[expose] public def lratDom (workLen : Nat := 512) : NativeDom :=
  nativeArenaDom (lratAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition: returns `0`/`1`, and `1` implies `ins[0]` parses to an unsat CNF. -/
@[expose] public def lratPost : NativePost := fun ins rc =>
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → (h : 0 < ins.size) → ∃ cnf, parseDimacs ins[0] = some cnf ∧ cnf.Unsat)

/-- Pure non-ELF x86-64 `CodeImage` builder for `LratBytes.lratCert` via `Amd64/AsmV2`. -/
@[expose] public noncomputable def lratBuildX64V2 : Except String CodeImage :=
  assembleX64CodeImage .allRel32 ["lrat_check_bytes"] LeanQbe.T.Amd64.LratBytes.lratCert.code

/-- Verified Kraken x86-64 `Host` family induced by `lratBuildX64V2 = .ok img`. -/
@[instance_reducible] public noncomputable def lratX64V2HostOf (img : CodeImage)
    (hbuild : lratBuildX64V2 = .ok img) (baseAddr : Int64) : _root_.Host :=
  x64V2HostOfBuild .allRel32 ["lrat_check_bytes"] LeanQbe.T.Amd64.LratBytes.lratCert.code img
    hbuild baseAddr

/-- `X64V2CodeLoaded XedKrakenDecodeRel` witness for `lratX64V2HostOf`. -/
public theorem lratX64V2HostOf_loaded (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    X64V2CodeLoaded XedKrakenDecodeRel img baseAddr (lratX64V2HostOf img hbuild baseAddr) :=
  (x64V2HostOfBuild_loaded .allRel32 ["lrat_check_bytes"]
    LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild baseAddr hfit).2.2

private theorem lratX64V2_bound_le :
    LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes" ≤ maxNativeStack :=
  LeanQbe.T.Amd64.LratBytes.compiled.bound_le "lrat_check_bytes"

/-- Zero-reproof domain-gated machine-level `CodeImage.Spec` for `lrat_check_bytes` on x86-64
grounded directly in `XedKrakenDecodeRel` (292 verbatim Intel XED blocks). -/
public theorem lratBuildX64V2_sound (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img)
    (workLen : Nat := 512) :
    img.Spec (x64V2HostNativeSem XedKrakenDecodeRel (lratX64V2HostOf img hbuild))
      (lratDom workLen) "lrat_check_bytes" (lratAbi workLen) lratPost := by
  obtain ⟨_, _, _, _, _, _, _, harch, _, hsz63, _, hcov⟩ :=
    assembleX64CodeImage_spec .allRel32 ["lrat_check_bytes"]
      LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild
  have hent := hcov "lrat_check_bytes" (by simp)
  have hwf : img.WellFormed
      (x64V2HostNativeSem XedKrakenDecodeRel (lratX64V2HostOf img hbuild))
      "lrat_check_bytes" (lratAbi workLen) :=
    ⟨harch, hent, by simp [NativeAbi.scratchWellFormed, lratAbi, NativeAbi.ofArgs]⟩
  apply x64V2_hostSpec_of_fnSpec (as := [i64, i64, i64, i64, i64, i64])
    hwf (fun _ hdom => NativeAbi.wellFormed_of_guardDom hdom)
    lratX64V2_bound_le (by decide)
    (fun ins hdom => x64_conformingCall_of_dom hsz63 hent (Nat.le_refl _) hdom)
  · intro baseAddr hfit
    obtain ⟨hprog, _, hload⟩ := x64V2HostOfBuild_loaded .allRel32 ["lrat_check_bytes"]
      LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild baseAddr hfit
    refine ⟨hload, ?_⟩
    have hc : LeanQbe.T.Amd64.LratBytes.compiled.code.IsInfixAt
        (lratX64V2HostOf img hbuild baseAddr).prog 0 := by
      dsimp only [lratX64V2HostOf]; rw [hprog]; exact List.prefix_refl _
    have hfn := (LeanQbe.T.Amd64.LratBytes.lrat_bytes_module_fnspec
      (hh := lratX64V2HostOf img hbuild baseAddr) 0 hc hload.labels_unique
      (f := ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩)
      (by simp [lratBytesModule, lratBytesFns])).2
    simpa [lratBytesEnv, mkLratBytesEnv] using hfn
  · intro baseAddr ins _ inBufs scrBufs s ra R hconf m hm
    have hwfAbi := hconf.abi_wf
    have hinsLen : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, lratAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hconf.matches_inputs with ⟨hinLen, hinEq⟩
    rcases hconf.matches_scratch with ⟨hscrLen, _⟩
    have hinLen2 : 2 ≤ inBufs.length := by omega
    have hscrLen1 : scrBufs.length = 1 := by simpa [lratAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
    · simp at hinLen2
    · simp at hinLen2
    · rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
      · simp at hscrLen1
      · rcases scrRest with _ | ⟨_, _⟩
        · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hconf.no_wrap_in (p0, b0) (by simp)
          have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hconf.no_wrap_in (p1, b1) (by simp)
          have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hconf.no_wrap_scr (p2, b2) (by simp)
          have h0 : s.regs.get64 .rdi = p0 := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 0 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h1 : s.regs.get64 .rsi = BitVec.ofNat 64 b0.length := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 1 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h2 : s.regs.get64 .rdx = p1 := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 2 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h3 : s.regs.get64 .rcx = BitVec.ofNat 64 b1.length := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 3 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h4 : s.regs.get64 .r8 = p2 := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 4 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h5 : s.regs.get64 .r9 = BitVec.ofNat 64 b2.length := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 5 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have hm' : ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆
              arenaMem inRest) m := by
            dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
            have hreg : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
                region p2 b2.length) m := sep_mono_r (fun _ hf => ⟨b2, rfl, hf.symm⟩) hm
            have hassoc : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
                region p2 b2.length) =
                ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆ arenaMem inRest) := by
              rw [sep_assoc (Eq (b0.At p0)), sep_assoc (Eq (b1.At p1)),
                  sep_comm (arenaMem inRest) (region p2 b2.length)]
              simp only [sep_assoc]
            exact sep_cast hreg hassoc
          have hargs : x64Target.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
              (p0, BitVec.ofNat 64 b0.length, p1, BitVec.ofNat 64 b1.length,
               p2, BitVec.ofNat 64 b2.length, ()) s :=
            x64BenchAbi.argsIn_6 h0 h1 h2 h3 h4 h5
          refine ⟨(p0, BitVec.ofNat 64 b0.length, p1, BitVec.ofNat 64 b1.length,
              p2, BitVec.ofNat 64 b2.length, ()), hargs, ?_⟩
          refine ⟨p0, p1, p2, b0, b1, b2.length, arenaMem inRest, rfl, hnw0, hnw1, hnw2, hm',
            fun r m' hr01 hunsat _ => ⟨r, rfl, hr01, fun h1' hpos => ?_⟩⟩
          have hb0 : b0 = ins[0] := hinEq 0 hpos
          rw [← hb0]; exact hunsat h1'
        · simp at hscrLen1

/-- Concrete `VerifiedProc` descriptor for x86-64 `lrat_check_bytes` assembled via `Amd64/AsmV2`
(`XedKrakenDecodeRel`). -/
@[expose] public noncomputable def lratX64V2Proc (img : CodeImage)
    (hbuild : lratBuildX64V2 = .ok img) (workLen : Nat := 512) : VerifiedProc where
  sem := x64V2HostNativeSem XedKrakenDecodeRel (lratX64V2HostOf img hbuild)
  image := img
  domOk := lratDom workLen
  entry := "lrat_check_bytes"
  abi := lratAbi workLen
  post := lratPost
  sound := lratBuildX64V2_sound img hbuild workLen

private def lratNvInBufs (cnfBytes prfBytes : List UInt8) : List (BitVec 64 × List UInt8) :=
  [(nvCnfPtr, cnfBytes), (nvPrfPtr cnfBytes, prfBytes)]

private def lratNvScrBufs (cnfBytes prfBytes : List UInt8) : List (BitVec 64 × List UInt8) :=
  [(nvWorkPtr cnfBytes prfBytes, List.replicate 512 0)]

private theorem lratNvBufs_arenaMem (cnfBytes prfBytes : List UInt8)
    (hcb : cnfBytes.length ≤ 3000) (hpb : prfBytes.length ≤ 3000) :
    (arenaMem (lratNvInBufs cnfBytes prfBytes) ⋆ arenaMem (lratNvScrBufs cnfBytes prfBytes))
      ((lratBytesPayload cnfBytes prfBytes).At 0x1000#64) := by
  have h512 : (List.replicate 512 (0 : UInt8)).length = 512 := List.length_replicate
  have h1 := Mem.At_append_sep (cnfBytes ++ prfBytes) (List.replicate 512 0) nvCnfPtr
    (by simp only [List.length_append, h512]; omega)
  rw [show nvCnfPtr + BitVec.ofNat 64 (cnfBytes ++ prfBytes).length =
      nvWorkPtr cnfBytes prfBytes by grind] at h1
  have h2 := Mem.At_append_sep cnfBytes prfBytes nvCnfPtr (by omega)
  have h0 : Eq (((cnfBytes ++ prfBytes) ++ List.replicate 512 0).At nvCnfPtr)
      ((lratBytesPayload cnfBytes prfBytes).At 0x1000#64) := rfl
  rw [h1, h2] at h0; dsimp only [lratNvInBufs, lratNvScrBufs, arenaMem]
  simpa only [Std.ExtHashMap.sep_emp] using h0

private theorem lratNv_init_mem (cnfBytes prfBytes : List UInt8) (b : Nat) (hb : b ≤ maxNativeStack)
    (hcb : cnfBytes.length ≤ 3000) (hpb : prfBytes.length ≤ 3000) :
    let s := x64InitState maxNativeStack (lratBytesPayload cnfBytes prfBytes)
      (lratBytesArgs cnfBytes prfBytes)
    s.regs.get64 .rsp = 0x0ff8#64 ∧
    (s.dmem =⋆ Eq ((lratBytesPayload cnfBytes prfBytes).At 0x1000#64) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
        cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack))) := by
  let s := x64InitState maxNativeStack (lratBytesPayload cnfBytes prfBytes)
    (lratBytesArgs cnfBytes prfBytes)
  have hspEq : s.regs.get64 .rsp = 0x0ff8#64 :=
    x64Init.get_sp maxNativeStack (lratBytesPayload cnfBytes prfBytes)
      (lratBytesArgs cnfBytes prfBytes)
  have hpayLen : (lratBytesPayload cnfBytes prfBytes).length ≤ maxNativeArenaBytes := by
    rw [lratBytesPayload_length]; unfold maxNativeArenaBytes; omega
  refine ⟨hspEq, ?_⟩; rw [hspEq]
  exact x64_initMem_split_bound 0x1234 (lratBytesPayload cnfBytes prfBytes) b hb hpayLen

private theorem lratNv_conforming (img : CodeImage) (cnfBytes prfBytes : List UInt8)
    (hcb : cnfBytes.length ≤ 3000) (hpb : prfBytes.length ≤ 3000) :
    ∃ R, X64ConformingCall img 0x400000 (lratAbi 512) #[cnfBytes, prfBytes]
      (lratNvInBufs cnfBytes prfBytes) (lratNvScrBufs cnfBytes prfBytes)
      (x64InitState maxNativeStack (lratBytesPayload cnfBytes prfBytes)
        (lratBytesArgs cnfBytes prfBytes)) 0x1234 maxNativeStack R := by
  let s := x64InitState maxNativeStack (lratBytesPayload cnfBytes prfBytes)
    (lratBytesArgs cnfBytes prfBytes)
  obtain ⟨hspEq, hsplit⟩ := lratNv_init_mem cnfBytes prfBytes maxNativeStack (Nat.le_refl _) hcb hpb
  have hmemA : s.dmem =⋆
      (arenaMem (lratNvInBufs cnfBytes prfBytes) ⋆ arenaMem (lratNvScrBufs cnfBytes prfBytes)) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
        cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) :=
    sep_mono (fun _ hL =>
      sep_mono (fun _ heq => heq ▸ lratNvBufs_arenaMem cnfBytes prfBytes hcb hpb) hL) hsplit
  have hargsIn := x64Init.argsIn maxNativeStack (lratBytesPayload cnfBytes prfBytes)
    (lratBytesArgs cnfBytes prfBytes) (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : x64Target.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨hrdi, _ | ⟨hrsi, _ | ⟨hrdx, _ | ⟨hrcx, _ | ⟨hr8, _ | ⟨hr9, _⟩⟩⟩⟩⟩⟩
  refine ⟨Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)),
    { matches_inputs := ⟨rfl, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by match j, hj with | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb; simp only [lratNvInBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;>
          simp only [nvPrfPtr, nvCnfPtr, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
      no_wrap_scr := by
        intro b hb; simp only [lratNvScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl; change (nvWorkPtr cnfBytes prfBytes).toNat + _ < 2 ^ 64
        simp only [nvWorkPtr, nvPrfPtr, nvCnfPtr, List.length_replicate,
          BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      abi_wf := by simp [NativeAbi.wellFormed, lratAbi, NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => exact hrdi.2 | 1, _, _ => exact hrsi.2 | 2, _, _ => exact hrdx.2
        | 3, _, _ => exact hrcx.2 | 4, _, _ => exact hr8.2
        | 5, _, _ =>
          change s.regs.get64 .r9 = BitVec.ofNat 64 (List.replicate 512 (0 : UInt8)).length
          rw [List.length_replicate]; exact hr9.2
      sp_align := by rw [hspEq]; decide
      mem_sep := hmemA }⟩

private theorem lratX64V2_nv_run_spec (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img)
    (mainSpec : Spec [i64, i64, i64, i64, i64, i64] [i64])
    (hsound : ∀ f ∈ lratBytesFns, ∀ args m Q X,
      mkLratBytesEnv mainSpec f.name f.as f.rs args m Q X →
      Func.spec (mkLratBytesEnv mainSpec) f.body args m Q X)
    (hnoex : ∀ args m Q X X', mainSpec args m Q X → mainSpec args m Q X')
    (cnfBytes prfBytes : List UInt8) (rc : BitVec 64)
    (hcb : cnfBytes.length ≤ 3000) (hpb : prfBytes.length ≤ 3000)
    (hspec : mainSpec (lratBytesArgs cnfBytes prfBytes)
      ((lratBytesPayload cnfBytes prfBytes).At 0x1000#64)
      (fun rs _ => rs = (rc, ())) (fun _ _ _ _ => False)) :
    (lratX64V2Proc img hbuild).image.Returns (lratX64V2Proc img hbuild).sem
      "lrat_check_bytes" (lratAbi 512) #[cnfBytes, prfBytes] rc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcov⟩ :=
    assembleX64CodeImage_spec .allRel32 ["lrat_check_bytes"]
      LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild
  obtain ⟨off, hent, hoff⟩ := hcov "lrat_check_bytes" (by simp)
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    change 0x400000 + img.text.size < 2 ^ 64; omega
  obtain ⟨hprog, _, hload⟩ := x64V2HostOfBuild_loaded .allRel32 ["lrat_check_bytes"]
    LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild 0x400000 hfit0
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  let h := lratX64V2HostOf img hbuild 0x400000
  have hc : LeanQbe.T.Amd64.LratBytes.compiled.code.IsInfixAt h.prog 0 := by
    dsimp only [h, lratX64V2HostOf]; rw [hprog]; exact List.prefix_refl _
  have hfn : x64Target.FnSpec h "lrat_check_bytes" mainSpec
      (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes") 0 := by
    simpa [mkLratBytesEnv] using
      (lrat_mk_module_fnspec_abi x64BenchAbi h LeanQbe.T.Amd64.LratBytes.compiled
        LeanQbe.T.Amd64.LratBytes.lratBytesFns_supportsSource mainSpec hsound hnoex
        0 hc hload.labels_unique
        (f := ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩)
        (by simp [lratBytesModule, lratBytesFns])).2
  let s := x64InitState maxNativeStack (lratBytesPayload cnfBytes prfBytes)
    (lratBytesArgs cnfBytes prfBytes)
  obtain ⟨hspEq, hmem⟩ := lratNv_init_mem cnfBytes prfBytes
    (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes") lratX64V2_bound_le hcb hpb
  have hargs : x64Target.ArgsIn (lratBytesArgs cnfBytes prfBytes) s :=
    x64Init.argsIn maxNativeStack (lratBytesPayload cnfBytes prfBytes)
      (lratBytesArgs cnfBytes prfBytes) (by decide)
  have hev : letI := lratX64V2HostOf img hbuild 0x400000
      Eventually (step1 (@Host.exe (lratX64V2HostOf img hbuild 0x400000)))
        (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = rc)
        ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ := by
    letI : _root_.Host := h; rw [← hlbl]
    refine eventually_weaken _ _ _ _ ?_
      (x64_of_returns (hh := h) hfn hspec s 0x1234 _ hargs (by rw [hspEq]; decide) hmem)
    rintro st ⟨hpc, _, _, _, _, rfl, hrets, _⟩
    exact ⟨hpc, x64Init.retsIn_singleton rc st.data hrets⟩
  obtain ⟨R, hconf⟩ := lratNv_conforming img cnfBytes prfBytes hcb hpb
  exact x64V2_returns_of_eventually (hostOf := lratX64V2HostOf img hbuild) 0x400000 hfit0 hload
    off hent hoff (lratNvInBufs cnfBytes prfBytes) (lratNvScrBufs cnfBytes prfBytes) s 0x1234 R
    hconf hev

/-- Operational Kraken x86-64 `X64Steps` `Returns` witness for accepting LRAT proof (`rc = 1`). -/
public theorem lratX64V2_returns_accept (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img) :
    (lratX64V2Proc img hbuild).image.Returns (lratX64V2Proc img hbuild).sem
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
  lratX64V2_nv_run_spec img hbuild lratCheckBytesAcceptSpec lratBytesAcceptEnv_sound
    (fun _ _ _ _ _ h => h) nvDimacsBytes nvLratAcceptBytes 1#64 (by simp) (by simp)
    ⟨nvCnfPtr, nvPrfPtr nvDimacsBytes, nvWorkPtr nvDimacsBytes nvLratAcceptBytes, emp,
      rfl, by simp [nvCnfPtr], by simp [nvPrfPtr, nvCnfPtr],
      by simp [nvWorkPtr, nvPrfPtr, nvCnfPtr],
      by rw [sep_emp]; exact lratBytesPayload_sep _ _ (by simp) (by simp), fun _ _ _ => rfl⟩

/-- Operational Kraken x86-64 `X64Steps` `Returns` witness for rejecting LRAT proof (`rc = 0`). -/
public theorem lratX64V2_returns_reject (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img) :
    (lratX64V2Proc img hbuild).image.Returns (lratX64V2Proc img hbuild).sem
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratRejectBytes] 0#64 :=
  lratX64V2_nv_run_spec img hbuild lratCheckBytesRejectSpec lratBytesRejectEnv_sound
    (fun _ _ _ _ _ h => h) nvDimacsBytes nvLratRejectBytes 0#64 (by simp) (by simp)
    ⟨nvCnfPtr, nvPrfPtr nvDimacsBytes, nvWorkPtr nvDimacsBytes nvLratRejectBytes, emp,
      rfl, by simp [nvCnfPtr], by simp [nvPrfPtr, nvCnfPtr],
      by simp [nvWorkPtr, nvPrfPtr, nvCnfPtr],
      by rw [sep_emp]; exact lratBytesPayload_sep _ _ (by simp) (by simp), fun _ _ => rfl⟩

private theorem lratDom_of_len_le {w : Nat} {a b : List UInt8}
    (ha : a.length ≤ 3000) (hb : b.length ≤ 3000) (hw : w ≤ 1000000) :
    lratDom w #[a, b] = true := by
  simp only [lratDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, lratAbi, NativeAbi.ofArgs], ?_⟩
  simp only [lratAbi, NativeAbi.ofArgs, maxNativeArenaBytes, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- Domain validity of the concrete non-vacuity LRAT input pair. -/
public theorem lratDom_nvAccept : lratDom 512 #[nvDimacsBytes, nvLratAcceptBytes] = true :=
  lratDom_of_len_le (by simp) (by simp) (by decide)

/-- Domain validity of the concrete rejecting LRAT input pair. -/
public theorem lratDom_nvReject : lratDom 512 #[nvDimacsBytes, nvLratRejectBytes] = true :=
  lratDom_of_len_le (by simp) (by simp) (by decide)

/-- Machine-level `NonVacuous` theorem for `lratX64V2Proc` (`<= std3`, `0` custom axioms). -/
public theorem lratX64V2Proc_nonVacuous (img : CodeImage) (hbuild : lratBuildX64V2 = .ok img) :
    (lratX64V2Proc img hbuild).NonVacuous :=
  ⟨#[nvDimacsBytes, nvLratAcceptBytes], 1#64, lratDom_nvAccept,
    lratX64V2_returns_accept img hbuild⟩

end LeanQbe.T.Amd64.AsmV2.NativeBridge
