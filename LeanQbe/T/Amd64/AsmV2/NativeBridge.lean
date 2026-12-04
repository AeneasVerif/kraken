module

public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Native.VerifiedImage
public import LeanQbe.T.Amd64.AsmV2.Sound
public import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import LeanQbe.T.Logic.MemLemmas
import Std.Data.HashMap.Lemmas

/-!
# SysV x86-64 External-ISA Native Execution Bridge (`Amd64.AsmV2.NativeBridge`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
bridge connecting `LeanQbe.T.Amd64.AsmV2.Sound` (`CodeBlob`, `XedKrakenDecodeRel` over `292` Intel
XED blocks, `CodeBlobRefinesProg`, `linkedCert_codeBlob_sound`, `linkedCertScc_codeBlob_sound`) to
`LeanQbe.T.Native.Spec` (`CodeImage`, `NativeSem`), zero ELF parsing:
1. Non-ELF `CodeBlob` → `CodeImage` builders (`assembleX64CodeImage`, `X64V2CodeLoaded`).
2. SysV x86-64 conforming-call predicates (`X64ConformingCall`, `x64_conformingCall_of_dom`).
3. Operational `X64Steps` trace semantics & totality (`x64_eventually_sound_at_ra`).
4. Sound `NativeSem` & `LinkedCert`/`LinkedCertScc` lifting (`x64V2_linkedCert*_native_spec`).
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

/-! ## 2. Kraken x86-64 Operational Step Relation & Stack-Region Init -/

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
  have htot : Kraken.Executable.sizeBefore (@Host.exe h)
      (Kraken.Executable.program (@Host.exe h)).length = img.text.size := by
    have hs := hload.refines_prog.1
    have hlen : (Kraken.Executable.program (@Host.exe h)).length = h.prog.length := by
      simp [Host.exe, Kraken.Layout.apply]
    rw [hlen]; exact hs.symm
  intro ⟨data, pc⟩ st' hpc; dsimp only at hpc; subst hpc
  unfold x64StepRel Executable.step
  rw [directivesAtAddress_eq_nil_of_ra_outside (@Host.exe h) baseAddr img.text.size
    hload.layout_start htot hload.fits_addr hra]
  simp [Directives.interp, x64EffectsReach]

/-- Split the `maxNativeStack`-byte stack reservation of `x64InitMemAt sp0 maxNativeStack ra bs`
for ANY `b ≤ maxNativeStack` and ANY payload `bs.length ≤ maxNativeArenaBytes` (`2^40` B). -/
public theorem x64_initMemAt_split_bound (sp0 : BitVec 64) (ra : Int64) (bs : List UInt8)
    (b : Nat) (hb : b ≤ maxNativeStack) (hbs : bs.length ≤ maxNativeArenaBytes)
    (hspLo : maxNativeStack ≤ sp0.toNat)
    (hspHi : sp0.toNat + 8 + maxNativeArenaBytes < 2 ^ 64) :
    x64InitMemAt sp0 maxNativeStack ra bs =⋆
      Eq (bs.At (sp0 + 8#64)) ⋆
      (region (sp0 - BitVec.ofNat 64 b) b ⋆ cell64 sp0 ra.toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (sp0 - BitVec.ofNat 64 maxNativeStack)) := by
  let stkRem := (stackZeros maxNativeStack).take (maxNativeStack - b)
  let stkTop := (stackZeros maxNativeStack).drop (maxNativeStack - b)
  have hzs : (stackZeros maxNativeStack).length = maxNativeStack := stackZeros_length _
  have hcat : stackZeros maxNativeStack = stkRem ++ stkTop :=
    (List.take_append_drop (maxNativeStack - b) (stackZeros maxNativeStack)).symm
  have hremLen : stkRem.length = maxNativeStack - b := by simp [stkRem, hzs]
  have htopLen : stkTop.length = b := by simp [stkTop, hzs]; omega
  have hlenS : stkRem.length + stkTop.length ≤ 2 ^ 64 := by
    rw [hremLen, htopLen]; unfold maxNativeStack at *; omega
  have haddr := bv64_sub_add_sub sp0 hb
  have hsplit : Eq ((stackZeros maxNativeStack).At (sp0 - BitVec.ofNat 64 maxNativeStack)) =
      (Eq (stkRem.At (sp0 - BitVec.ofNat 64 maxNativeStack)) ⋆
       Eq (stkTop.At (sp0 - BitVec.ofNat 64 b))) := by
    rw [hcat]
    have e := Mem.At_append_sep stkRem stkTop (sp0 - BitVec.ofNat 64 maxNativeStack) hlenS
    rwa [hremLen, haddr] at e
  let raBytes : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
  have hraLen : raBytes.length = 8 := Int.toBytes_length 8 _
  have hsp : (sp0 - BitVec.ofNat 64 maxNativeStack) + BitVec.ofNat 64 maxNativeStack =
      sp0 := BitVec.sub_add_cancel _ _
  have h1000 : sp0 + BitVec.ofNat 64 8 = sp0 + 8#64 := rfl
  have hlen1 : (stackZeros maxNativeStack).length + (raBytes ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hraLen]
    have _ := hspLo; have _ := hspHi
    unfold maxNativeStack maxNativeArenaBytes at *; omega
  have hlen2 : raBytes.length + bs.length ≤ 2 ^ 64 := by
    rw [hraLen]; unfold maxNativeArenaBytes at *; omega
  have h1 : Eq ((stackZeros maxNativeStack ++ (raBytes ++ bs)).At
      (sp0 - BitVec.ofNat 64 maxNativeStack)) =
      (Eq ((stackZeros maxNativeStack).At (sp0 - BitVec.ofNat 64 maxNativeStack)) ⋆
       Eq ((raBytes ++ bs).At sp0)) := by
    have e := Mem.At_append_sep (stackZeros maxNativeStack) (raBytes ++ bs)
      (sp0 - BitVec.ofNat 64 maxNativeStack) hlen1
    rwa [hzs, hsp] at e
  have h2 : Eq ((raBytes ++ bs).At sp0) =
      (Eq (raBytes.At sp0) ⋆ Eq (bs.At (sp0 + 8#64))) := by
    have e := Mem.At_append_sep raBytes bs sp0 hlen2
    rwa [hraLen, h1000] at e
  let P_rem := Eq (stkRem.At (sp0 - BitVec.ofNat 64 maxNativeStack))
  let P_stk := Eq (stkTop.At (sp0 - BitVec.ofNat 64 b))
  let P_ra := cell64 sp0 ra.toBitVec
  let P_bs := Eq (bs.At (sp0 + 8#64))
  have hrearr : ((P_rem ⋆ P_stk) ⋆ (P_ra ⋆ P_bs)) = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by
    calc ((P_rem ⋆ P_stk) ⋆ (P_ra ⋆ P_bs))
      _ = (P_rem ⋆ (P_stk ⋆ (P_ra ⋆ P_bs))) := by rw [sep_assoc]
      _ = (P_rem ⋆ ((P_stk ⋆ P_ra) ⋆ P_bs)) := by rw [sep_assoc]
      _ = (((P_stk ⋆ P_ra) ⋆ P_bs) ⋆ P_rem) := by rw [sep_comm]
      _ = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by rw [sep_comm (P_stk ⋆ P_ra) P_bs]
  have hEq : Eq (x64InitMemAt sp0 maxNativeStack ra bs) = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by
    change Eq (((stackZeros maxNativeStack ++ raBytes) ++ bs).At
      (sp0 - BitVec.ofNat 64 maxNativeStack)) = _
    rw [List.append_assoc, h1, h2, hsplit]; exact hrearr
  have hbase : ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) (x64InitMemAt sp0 maxNativeStack ra bs) := by
    rw [← hEq]
  exact sep_mono (fun _ hL => sep_mono_r
    (fun _ hM => sep_mono (fun _ hm => ⟨stkTop, htopLen, hm.symm⟩) hM) hL) hbase

/-! ## 3. `x64Machine : NativeMachine` & `x64LoadedOk` Instantiation -/

/-- SysV x86-64 `NativeMachine` instance over `x64BenchAbi`. -/
@[expose, reducible] public def x64Machine : NativeMachine where
  arch := .x86_64
  abi := x64BenchAbi
  addrEq := rfl
  stepRel := fun h => @x64StepRel h.layout (@Host.exe h)
  stepRel_sound := fun {h _ _ _} hstep hr => @x64StepRel_sound h.layout (@Host.exe h) _ _ _ hstep hr
  stepRel_exists := fun {h _ _} hstep => @x64StepRel_exists h.layout (@Host.exe h) _ _ hstep
  argsIn_0 := ⟨_, rfl, .nil⟩
  argsIn_4 {s _ _ _ _} h0 h1 h2 h3 :=
    ⟨_, rfl, .cons ⟨by decide, by simpa using show s.regs.get64 .rdi = _ from h0⟩
      (.cons ⟨by decide, by simpa using show s.regs.get64 .rsi = _ from h1⟩
        (.cons ⟨by decide, by simpa using show s.regs.get64 .rdx = _ from h2⟩
          (.cons ⟨by decide, by simpa using show s.regs.get64 .rcx = _ from h3⟩ .nil)))⟩
  shrink_entryFrame s ra bound maxStack hble hM _ hm := by
    let rsp := s.regs.get64 .rsp
    refine ⟨region (rsp - BitVec.ofNat 64 maxStack) (maxStack - bound), ?_⟩
    exact sep_cast (sep_mono (fun _ hr => region_split_bound rsp hble hM hr) hm) (sep_assoc _ _ _)
  arenaBase := 0x20010#64
  arenaBase_fit := by unfold maxNativeStack maxNativeArenaBytes; decide
  conforming_init img hsz63 payload hpayLen a0 a1 a2 a3 a4 a5 := by
    let s := x64InitStateAt 0x20008#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
      payload (a0, a1, a2, a3, a4, a5, ())
    have hspEq : s.regs.get64 .rsp = 0x20008#64 :=
      x64InitStateAt_get_sp 0x20008#64 (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack
        payload (a0, a1, a2, a3, a4, a5, ())
    have hsplit := x64_initMemAt_split_bound 0x20008#64 0x1234 payload maxNativeStack
      (Nat.le_refl _) hpayLen (by unfold maxNativeStack; decide)
      (by unfold maxNativeArenaBytes; decide)
    have hargsIn := x64InitStateAt_argsIn 0x20008#64 (as := [i64, i64, i64, i64, i64, i64])
      maxNativeStack payload (a0, a1, a2, a3, a4, a5, ()) (by decide)
    rcases hargsIn with ⟨locs, hlocs, htrel⟩
    have hassign : x64Target.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
        some (.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, ()) := rfl
    rw [hassign] at hlocs
    have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
    rcases htrel with _ | ⟨hrdi, _ | ⟨hrsi, _ | ⟨hrdx, _ | ⟨hrcx, _ | ⟨hr8, _ | ⟨hr9, _⟩⟩⟩⟩⟩⟩
    have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
      change 0x400000 + img.text.size < 2 ^ 64; omega
    refine ⟨0x400000, s, 0x1234,
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (0x20008#64 - BitVec.ofNat 64 maxNativeStack)),
      hfit0, Or.inl (by decide),
      by show (s.regs.get64 .rsp + 8#64).toNat % 16 = 0; rw [hspEq]; decide,
      ⟨hrdi.2, hrsi.2, hrdx.2, hrcx.2, hr8.2, hr9.2⟩, ?_⟩
    show (Eq (payload.At 0x20010#64) ⋆
        (region (s.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
          cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
        Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
          (0x20008#64 - BitVec.ofNat 64 maxNativeStack))) s.dmem
    rw [hspEq]; exact hsplit

/-- `LoadedOk x64Machine (X64V2CodeLoaded DecodeRel)`. -/
public theorem x64LoadedOk (DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr) :
    LoadedOk x64Machine (X64V2CodeLoaded DecodeRel) where
  arch_eq h := h.arch_eq
  labels_unique h i j l hi hj := h.labels_unique i j l hi hj
  entry_label_eq h hent := h.entry_label_eq hent
  stutter_of_ra_outside h hra := x64_stepRel_stutter_of_ra_outside h hra

/-! ## 4. Backwards-Compatible Aliases & Thin Lifting Wrappers -/

public abbrev X64ConformingCall := ConformingCall x64Machine

public abbrev X64ReturnPost (s : MachineData) (ra : Int64) (bound : Nat)
    (R : Mem 64 → Prop) (scrBufs : List (BitVec 64 × List UInt8))
    (outsSpec : Array (Nat × Nat)) (Q : NativeObs → Prop) : MachineState → Prop :=
  ReturnPost x64Machine s ra bound R scrBufs outsSpec Q

public abbrev X64Steps (h : _root_.Host) : MachineState → MachineState → Prop :=
  Steps x64Machine.stepRel h

public abbrev X64V2HostConfEx := HostConfEx x64Machine

public abbrev X64V2NativeConfEx (DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr) :=
  UniversalConfEx x64Machine (X64V2CodeLoaded DecodeRel)

@[expose] public def x64V2HostNativeSem
    (DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr)
    (hostOf : Int64 → _root_.Host) (maxStack : Nat := maxNativeStack) : NativeSem :=
  x64Machine.hostNativeSem (X64V2CodeLoaded DecodeRel) (x64LoadedOk DecodeRel) hostOf maxStack

@[expose] public def x64V2NativeSem
    (DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr)
    (maxStack : Nat := maxNativeStack) : NativeSem :=
  x64Machine.universalNativeSem (X64V2CodeLoaded DecodeRel) (x64LoadedOk DecodeRel) maxStack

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
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R :=
  conformingCall_of_dom x64Machine hsz63 hent hmax hdom

public theorem x64V2HostNativeSem_returns_to_x64V2NativeSem
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (hret : img.Returns (x64V2HostNativeSem DecodeRel hostOf maxStack) entry abi ins obs) :
    img.Returns (x64V2NativeSem DecodeRel maxStack) entry abi ins obs :=
  x64Machine.hostNativeSem_returns_to_universal hret

public theorem x64V2NativeSem_refines_x64V2HostNativeSem
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {domOk : NativeDom} {entry : String}
    {abi : NativeAbi} {Q : NativePost}
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      X64V2CodeLoaded DecodeRel img baseAddr (hostOf baseAddr))
    (hspec : img.Spec (x64V2NativeSem DecodeRel maxStack) domOk entry abi Q) :
    img.Spec (x64V2HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q :=
  x64Machine.universalNativeSem_refines_host hloadAll hspec

public theorem x64V2HostNativeSem_mono_decode
    {DecodeRel₁ DecodeRel₂ : LeanQbe.T.Asm.DecodeRelType _root_.Instr}
    (himpl : ∀ bs sz inst pc labels,
      DecodeRel₁ bs sz inst pc labels → DecodeRel₂ bs sz inst pc labels)
    {hostOf : Int64 → _root_.Host} {maxStack : Nat} {img : CodeImage}
    {domOk : NativeDom} {entry : String} {abi : NativeAbi} {Q : NativePost}
    (hspec : img.Spec (x64V2HostNativeSem DecodeRel₁ hostOf maxStack) domOk entry abi Q) :
    img.Spec (x64V2HostNativeSem DecodeRel₂ hostOf maxStack) domOk entry abi Q :=
  x64Machine.hostNativeSem_mono_loaded (fun _ _ _ hload => hload.mono himpl) hspec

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
          spec args m (fun rets m' => ∃ rc outs, rets = (rc, ()) ∧
            ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rc, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q :=
  x64Machine.hostSpec_of_fnSpec hwf hdomAbi hbound hM hconfEx hloadAll hpre

public theorem x64V2_returns_of_eventually
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr} {hostOf : Int64 → _root_.Host}
    {maxStack : Nat} {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (baseAddr₀ : Int64) (hfit₀ : baseAddr₀.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hload : X64V2CodeLoaded DecodeRel img baseAddr₀ (hostOf baseAddr₀))
    (off : Nat) (hent : img.entry? entry = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop)
    (hconf : X64ConformingCall img baseAddr₀ abi ins inBufs scrBufs s ra maxStack R)
    (hev : letI := hostOf baseAddr₀
      Eventually (step1 (@Host.exe (hostOf baseAddr₀)))
        (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = obs.rc ∧
          ArenaReadsOuts st.data.dmem scrBufs abi.outs obs.outs)
        ⟨s, baseAddr₀ + Int64.ofNat off⟩) :
    img.Returns (x64V2HostNativeSem DecodeRel hostOf maxStack) entry abi ins obs :=
  x64Machine.returns_of_eventually baseAddr₀ hfit₀ hload off hent hoff inBufs scrBufs s ra R
    hconf hev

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
            args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
              rets = (hleg ▸ (rv, ()) : Tup Val (x64LegalTarget.legalSig f.rs)) ∧
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rv, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem XedKrakenDecodeRel
        (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack)
      domOk f.name abi Q := by
  obtain ⟨_, _, _, _, _, _, _, harch, _, _, _, hcov⟩ :=
    assembleX64CodeImage_spec rc globals cert.code img hbuild
  have hwf : img.WellFormed (x64V2HostNativeSem XedKrakenDecodeRel
      (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack) f.name abi :=
    ⟨harch, hcov f.name hg, hscrWf⟩
  refine x64Machine.linkedCert_native_spec cert (fun baseAddr hfit => by
    obtain ⟨hprog, _, hload⟩ :=
      x64V2HostOfBuild_loaded rc globals cert.code img hbuild baseAddr hfit
    exact ⟨hload, by
      dsimp only [x64Machine, x64BenchAbi, x64Target]; rw [hprog]; exact List.prefix_refl _⟩)
    Γ hacyc hwfFns hwp hf hbound hM hwf hdomAbi hconfEx hleg hpre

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
            args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
              rets = (hleg ▸ (rv, ()) : Tup Val (x64LegalTarget.legalSig f.rs)) ∧
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rv, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (x64V2HostNativeSem XedKrakenDecodeRel
        (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack)
      domOk f.name abi Q := by
  obtain ⟨_, _, _, _, _, _, _, harch, _, _, _, hcov⟩ :=
    assembleX64CodeImage_spec rc globals cert.code img hbuild
  have hwf : img.WellFormed (x64V2HostNativeSem XedKrakenDecodeRel
      (x64V2HostOfBuild rc globals cert.code img hbuild) maxStack) f.name abi :=
    ⟨harch, hcov f.name hg, hscrWf⟩
  refine x64Machine.linkedCertScc_native_spec cert (fun baseAddr hfit => by
    obtain ⟨hprog, _, hload⟩ :=
      x64V2HostOfBuild_loaded rc globals cert.code img hbuild baseAddr hfit
    exact ⟨hload, by
      dsimp only [x64Machine, x64BenchAbi, x64Target]; rw [hprog]; exact List.prefix_refl _⟩)
    hwfFns hf hbound hM hwf hdomAbi hconfEx hleg hpre

end LeanQbe.T.Amd64.AsmV2.NativeBridge
