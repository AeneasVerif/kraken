module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.VerifiedImage
public import LeanQbe.T.Asm.CodeBlob
public import LeanQbe.T.Amd64.AsmV2.Sound
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.LinkRec
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import Std.Data.HashMap.Lemmas

/-!
# SysV x86-64 `CodeImage` Builder, `CodeBlobRefinesProg` & `LinkedCert` Bridge (`CodeImageBridge`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
code-loading and certificate bridge from `LeanQbe.T.Amd64.AsmV2.Sound` (`CodeBlob`,
`XedKrakenDecodeRel` over `292` Intel XED blocks, `CodeBlobRefinesProg`) to:
1. Closed `LinkedCert` & `LinkedCertScc` end-to-end lifting onto `Host.ofLayout` (`FnSpec`) and
   `CodeBlob` bytes (`linkedCert_codeBlob_sound`, `linkedCertScc_codeBlob_sound`).
2. Non-ELF `CodeBlob` → `CodeImage` builders (`assembleX64CodeImage`, `codeImageOfX64CodeBlob`,
   `assembleX64CodeImage_spec`) and `X64V2CodeLoaded` / `x64V2HostOfBuild` /
   `x64V2HostOfBuild_loaded` (zero ELF parsing, mirroring `Arm64/AsmV2/CodeImageBridge`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open Std
open Kraken (Labels)
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.LinkRec
open LeanQbe.T.Amd64

/-! ## 1. End-to-End `LinkedCert` & `LinkedCertScc` Composition -/

private theorem mem_chunk_of_mem_scc_v2 {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {f : Fn} :
    ∀ {chunks : List (Chunk T lt exits nX)},
      f ∈ sccChunksFns chunks → ∃ c ∈ chunks, f ∈ c.fns
  | [], h => by simp [sccChunksFns] at h
  | c₀ :: cs, h => by
    dsimp only [sccChunksFns] at h
    rcases List.mem_append.mp h with h0 | hcs
    · exact ⟨c₀, List.mem_cons_self, h0⟩
    · obtain ⟨c', hc', hfc'⟩ := mem_chunk_of_mem_scc_v2 hcs
      exact ⟨c', List.mem_cons_of_mem _ hc', hfc'⟩

/-- Zero-reproof composition upgrading any closed x64 `LinkedCert` onto `CodeBlob` +
verbatim Intel XED `DecodeRel` + `Host.ofLayout` `FnSpec` for EVERY `baseAddr : Int64`
(including `baseAddr = 0` for offset-0 `CodeBlob`). -/
public theorem linkedCert_codeBlob_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {rc : RelaxChoices} {entry? : Option String} {blob : CodeBlob}
    (hasm : assembleX64With rc cert.code entry? = .ok blob) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ (effProg : _root_.Program) (k₀ : Nat) (h : _root_.Host),
      h.prog = effProg ∧
      h.layout.toSpec = mkX64V2Layout rc effProg baseAddr ∧
      cert.code.IsInfixAt h.prog k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg h.layout.toSpec blob ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨effProg, k₀, _, hinf, har, hdig, ⟨hsz, hu⟩, href⟩ :=
    assembleX64With_refines hasm baseAddr
  let layout := mkX64V2Layout rc effProg baseAddr
  let h : _root_.Host := mkX64V2Host effProg layout hsz
  have huT : x64Target.LabelsUnique h := fun i j l hi hj => hu i j l hi hj
  refine ⟨effProg, k₀, h, rfl, rfl, hinf, har, hdig, hu, href, fun f hf => ?_⟩
  exact cert.fnSpec h Γ k₀ hinf huT hacyc hwf hwp
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) hf

/-- Zero-reproof composition upgrading any mixed acyclic + cyclic budget-SCC x64
`LinkedCertScc` onto `CodeBlob` + verbatim Intel XED `DecodeRel` + `Host.ofLayout` `FnSpec`. -/
public theorem linkedCertScc_codeBlob_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {rc : RelaxChoices} {entry? : Option String} {blob : CodeBlob}
    (hasm : assembleX64With rc cert.code entry? = .ok blob) (baseAddr : Int64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ (effProg : _root_.Program) (k₀ : Nat) (h : _root_.Host),
      h.prog = effProg ∧
      h.layout.toSpec = mkX64V2Layout rc effProg baseAddr ∧
      cert.code.IsInfixAt h.prog k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg h.layout.toSpec blob ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨effProg, k₀, _, hinf, har, hdig, ⟨hsz, hu⟩, href⟩ :=
    assembleX64With_refines hasm baseAddr
  let layout := mkX64V2Layout rc effProg baseAddr
  let h : _root_.Host := mkX64V2Host effProg layout hsz
  have huT : x64Target.LabelsUnique h := fun i j l hi hj => hu i j l hi hj
  refine ⟨effProg, k₀, h, rfl, rfl, hinf, har, hdig, hu, href, fun f hf => ?_⟩
  have hp := checkLinkSccList_parts cert.linkCheck
  have hnd_fns := (List.nodup_append.mp hp.2.2.2.2.1).1
  have hnd :
      ((sccChunksFns cert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
    simpa using hnd_fns
  have hc : (sccChunksCode cert.chunks).IsInfixAt (x64Target.mach.prog h) k₀ := hinf
  obtain ⟨c, hcin, hfcin⟩ := mem_chunk_of_mem_scc_v2 (cert.fns_eq ▸ hf)
  have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False)
    cert.chunks k₀ hc huT hp.1 cert.callsCheck hnd
    (fun g hg => hwf g (cert.fns_eq ▸ hg))
    (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hp.2.1
    (fun _ hx => nomatch hx) c hcin f hfcin
  rw [cert.bound_eq_chunk hcin (List.mem_map_of_mem hfcin)]
  exact hres

/-! ## 2. Non-ELF `CodeBlob` → `CodeImage` Builders & `X64V2CodeLoaded` -/

namespace NativeBridge

open LeanQbe.T.Native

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
    (mkX64V2Layout rc prog baseAddr).size d i = bs.length := by
  cases d with
  | label l =>
    unfold encodeDirectiveAt at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
    rcases hemit with ⟨rfl, rfl⟩; exact ⟨by simp [dirByteLen, hneLbl l rfl], rfl⟩
  | byteArray a =>
    unfold encodeDirectiveAt at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
    rcases hemit with ⟨rfl, rfl⟩
    have hlen : a.data.toList.length = a.size := Array.length_toList
    exact ⟨by dsimp only [dirByteLen]; rw [hlen], by dsimp only [Kraken.LayoutSpec.size]; omega⟩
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
          exact ⟨hd, by dsimp only [Kraken.LayoutSpec.size]; omega⟩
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
      let exe := layout.apply prog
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
          (c := ⟨prog[i], layout.size prog[i] i⟩)
          (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hi_lt]; rfl)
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
        ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore k = off := by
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
            (((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore 0)
            0 {} = .ok (lbls, totalSz) := by
          simpa [Kraken.Executable.sizeBefore, pass1Layout] using hp1
        have hem' : emitProgAux rc (fun s => lbls[s]?) (prog.drop 0)
            (((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore 0)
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
  layout_start : h.layout.start = baseAddr
  labels_unique : @_root_.Host.LabelsUnique h
  refines_prog : CodeBlobRefinesProg DecodeRel 15 evalWordBytesX64 x64LabelsOf
    h.prog h.layout.toSpec (LeanQbe.T.Asm.CodeBlob.mkChecked .x86_64 img.text)
  entry_addr : ∀ e ∈ img.entries,
    ∃ k : Nat, h.prog[k]? = some (.label e.1) ∧
      Kraken.Executable.sizeBefore h.exe k = e.2 ∧
      (letI := h; Labels.label! e.1 = baseAddr + Int64.ofNat e.2)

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
    (letI := h; Labels.label! entry = baseAddr + Int64.ofNat off) ∧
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
  have hsmall : ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore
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
    h.prog = prog ∧ h.layout.toSpec = mkX64V2Layout rc prog baseAddr ∧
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
    have hlab : (letI := h; Labels.label! e.1 = h.addrOf k) := by
      letI : _root_.Host := h; exact _root_.Host.label!_eq_addrOf_of_unique hu' hk
    have haddr : h.addrOf k = baseAddr + Int64.ofNat e.2 := by
      change baseAddr + Int64.ofNat (((mkX64V2Layout rc effProg baseAddr).apply
        effProg).sizeBefore k) = _; rw [hoff]
    exact ⟨k, hk, hoff, hlab.trans haddr⟩
  · cases hne

/-! ## 3. 8-Byte Trampoline Table Stride Verification (`x64_tablesOk_of_codeImage`) -/

/-- Kernel-reducible check that `d` is the non-empty relative trampoline jump `x64JmpD f`. -/
@[expose] public def isTableJmpDir (f : Sym) : _root_.Directive → Bool
  | .instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label l) .after_current_instruction)))) =>
    !f.isEmpty && l == f
  | _ => false

/-- Kernel-reducible check that `d` is the 3-byte trampoline-slot pad `x64NopD 3`. -/
@[expose] public def isTableNopDir : _root_.Directive → Bool
  | .instr (.regular .W64 .W64 (.nop 3)) => true
  | _ => false

/-- Check that `ds` begins with `targets.length` contiguous 8-byte trampoline slots
`[x64JmpD f_j, x64NopD 3]` where every `x64JmpD f_j` is pinned non-short in `rc` at branch
index `brIdx + j`. -/
@[expose] public def checkTableSlotsAt (rc : RelaxChoices) :
    Nat → List _root_.Directive → List Sym → Bool
  | _, _, [] => true
  | brIdx, d0 :: d1 :: rest, f :: fs =>
    isTableJmpDir f d0 && isTableNopDir d1 && !rc.isShortBranch brIdx &&
      checkTableSlotsAt rc (brIdx + 1) rest fs
  | _, _, _ :: _ => false

/-- Scan `ds` tracking branch index `brIdx` until `.label tbl.name`, then verify all
trampoline slots of `tbl` are present and pinned non-short in `rc`. -/
@[expose] public def checkTableInProgAux (rc : RelaxChoices) (tbl : CallTable) :
    Nat → List _root_.Directive → Bool
  | _, [] => false
  | brIdx, d :: rest =>
    match d with
    | .label l =>
      if l == tbl.name then checkTableSlotsAt rc brIdx rest tbl.targets
      else checkTableInProgAux rc tbl brIdx rest
    | _ => checkTableInProgAux rc tbl (brIdxStep d brIdx) rest

/-- Check that `tbl` sits at its label in `prog` with every trampoline slot pinned to 8 bytes
(`5B jmp rel32 + 3B nop 3`) under `rc`. -/
@[expose] public def checkTableInProg (rc : RelaxChoices) (prog : _root_.Program)
    (tbl : CallTable) : Bool :=
  checkTableInProgAux rc tbl 0 prog

/-- Check that every `tbl ∈ tables` sits in `prog` with every trampoline slot pinned to 8 bytes
(`5B jmp rel32 + 3B nop 3`) under `rc`. -/
@[expose] public def checkTableStrides (rc : RelaxChoices) (prog : _root_.Program)
    (tables : List CallTable) : Bool :=
  tables.all (checkTableInProg rc prog)

private theorem isTableJmpDir_sound {f : Sym} {d : _root_.Directive}
    (h : isTableJmpDir f d = true) : f.isEmpty = false ∧ d = x64JmpD f := by
  cases d with
  | instr ins =>
    cases ins with
    | regular a o op =>
      cases a with
      | W64 =>
        cases o with
        | W64 =>
          cases op with
          | jmp tgt =>
            cases tgt with
            | rel c =>
              cases c with
              | sub c1 c2 =>
                cases c1 with
                | label l =>
                  cases c2 with
                  | after_current_instruction =>
                    simp only [isTableJmpDir, Bool.and_eq_true, Bool.not_eq_true',
                      beq_iff_eq] at h
                    rcases h with ⟨hne, rfl⟩
                    exact ⟨hne, rfl⟩
                  | _ => cases h
                | _ => cases h
              | _ => cases h
            | _ => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | avx _ _ _ => cases h
  | _ => cases h

private theorem isTableNopDir_sound {d : _root_.Directive}
    (h : isTableNopDir d = true) : d = x64NopD 3 := by
  cases d with
  | instr ins =>
    cases ins with
    | regular a o op =>
      cases a with
      | W64 =>
        cases o with
        | W64 =>
          cases op with
          | nop n =>
            match n with
            | 3 => rfl
            | 0 | 1 | 2 | _ + 4 => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | avx _ _ _ => cases h
  | _ => cases h

private theorem v2InstrSize_x64JmpD {rc : RelaxChoices} {prog : _root_.Program} {i : Nat}
    {f : Sym} (hgi : prog[i]? = some (x64JmpD f)) (hne : f.isEmpty = false)
    (hns : rc.isShortBranch (brIdxAt prog i 0) = false) :
    v2InstrSize rc prog i = 5 := by
  unfold v2InstrSize
  rw [hgi]
  dsimp only [x64JmpD, x64JmpI, insI, dirByteLen, isRelBranchInstr, extractRelLabel?]
  simp [hne, hns, bind, Except.bind]

private theorem v2InstrSize_x64NopD3 {rc : RelaxChoices} {prog : _root_.Program} {i : Nat}
    (hgi : prog[i]? = some (x64NopD 3)) :
    v2InstrSize rc prog i = 3 := by
  unfold v2InstrSize
  rw [hgi]
  rfl

private theorem drop_cons_inv {α : Type} {xs : List α} {k : Nat} {a : α} {rest : List α}
    (h : a :: rest = xs.drop k) :
    k < xs.length ∧ xs[k]? = some a ∧ rest = xs.drop (k + 1) := by
  have hk : k < xs.length := by
    cases Nat.lt_or_ge k xs.length with
    | inl hlt => exact hlt
    | inr hge => rw [List.drop_of_length_le hge] at h; cases h
  rw [List.drop_eq_getElem_cons hk] at h
  injection h with h1 h2
  exact ⟨hk, by rw [List.getElem?_eq_getElem hk, h1], h2⟩

private theorem checkTableSlotsAt_sound (rc : RelaxChoices) (prog : _root_.Program) :
    ∀ (ts : List Sym) (ds : List _root_.Directive) (k br : Nat),
      ds = prog.drop k → br = brIdxAt prog k 0 →
      checkTableSlotsAt rc br ds ts = true →
      ∀ (j : Nat) (hj : j < ts.length),
        let f := ts[j]
        f.isEmpty = false ∧
        prog[k + 2 * j]? = some (x64JmpD f) ∧
        prog[k + 2 * j + 1]? = some (x64NopD 3) ∧
        rc.isShortBranch (brIdxAt prog (k + 2 * j) 0) = false
  | [], _, _, _, _, _, _, _, hj => by simp at hj
  | f :: fs, [], _, _, _, _, hchk, _, _ => by cases hchk
  | f :: fs, [_], _, _, _, _, hchk, _, _ => by cases hchk
  | f :: fs, d0 :: d1 :: rest, k, br, hdrop, hbr, hchk, j, hj => by
    simp only [checkTableSlotsAt, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨hjmp_b, hnop_b⟩, hns_b⟩, hrest_b⟩ := hchk
    obtain ⟨hne, rfl⟩ := isTableJmpDir_sound hjmp_b
    obtain rfl := isTableNopDir_sound hnop_b
    obtain ⟨hk0, hg0, hdrop1⟩ := drop_cons_inv hdrop
    obtain ⟨hk1, hg1, hdrop2⟩ := drop_cons_inv hdrop1
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
      exact ⟨hne, hg0, hg1, hbr ▸ hns_b⟩
    | succ j' =>
      have hj' : j' < fs.length := by simp at hj; omega
      have hbr1 : brIdxAt prog (k + 1) 0 = br + 1 := by
        rw [brIdxAt_succ prog k 0 hk0, ← hbr]
        have heq0 : prog[k] = x64JmpD f := by
          have := List.getElem?_eq_getElem hk0
          rw [this] at hg0
          exact Option.some.inj hg0
        rw [heq0]
        simp [brIdxStep, x64JmpD, x64JmpI, insI, isRelBranchInstr, extractRelLabel?, hne]
      have hbr2 : brIdxAt prog (k + 2) 0 = br + 1 := by
        rw [show k + 2 = (k + 1) + 1 by omega, brIdxAt_succ prog (k + 1) 0 hk1, hbr1]
        have heq1 : prog[k + 1] = x64NopD 3 := by
          have := List.getElem?_eq_getElem hk1
          rw [this] at hg1
          exact Option.some.inj hg1
        rw [heq1]
        rfl
      have ih := checkTableSlotsAt_sound rc prog fs rest (k + 2) (br + 1)
        hdrop2 hbr2.symm hrest_b j' hj'
      simpa [show k + 2 * (j' + 1) = (k + 2) + 2 * j' by omega,
        show k + 2 * (j' + 1) + 1 = (k + 2) + 2 * j' + 1 by omega] using ih

private theorem checkTableInProgAux_sound (rc : RelaxChoices) (prog : _root_.Program)
    (tbl : CallTable) :
    ∀ (ds : List _root_.Directive) (k br : Nat),
      ds = prog.drop k → br = brIdxAt prog k 0 →
      checkTableInProgAux rc tbl br ds = true →
      ∃ idx : Nat, prog[idx]? = some (.label tbl.name) ∧
        ∀ (j : Nat) (hj : j < tbl.targets.length),
          let f := tbl.targets[j]
          f.isEmpty = false ∧
          prog[idx + 1 + 2 * j]? = some (x64JmpD f) ∧
          prog[idx + 1 + 2 * j + 1]? = some (x64NopD 3) ∧
          rc.isShortBranch (brIdxAt prog (idx + 1 + 2 * j) 0) = false
  | [], _, _, _, _, hchk => by cases hchk
  | d :: rest, k, br, hdrop, hbr, hchk => by
    obtain ⟨hk, hgk, hdrop'⟩ := drop_cons_inv hdrop
    have hbr_succ : brIdxAt prog (k + 1) 0 = brIdxStep d br := by
      rw [brIdxAt_succ prog k 0 hk, ← hbr]
      have heq : prog[k] = d := by
        have := List.getElem?_eq_getElem hk
        rw [this] at hgk
        exact Option.some.inj hgk
      rw [heq]
    cases d with
    | label l =>
      dsimp only [checkTableInProgAux] at hchk
      by_cases hlm : (l == tbl.name) = true
      · simp only [hlm, ↓reduceIte] at hchk
        have hleq : l = tbl.name := beq_iff_eq.mp hlm
        subst hleq
        refine ⟨k, hgk, ?_⟩
        exact checkTableSlotsAt_sound rc prog tbl.targets rest (k + 1) br
          hdrop' (by simpa [brIdxStep] using hbr_succ.symm) hchk
      · simp only [hlm, Bool.false_eq_true, ↓reduceIte] at hchk
        exact checkTableInProgAux_sound rc prog tbl rest (k + 1) br
          hdrop' (by simpa [brIdxStep] using hbr_succ.symm) hchk
    | byteArray _ | word _ _ | instr _ =>
      dsimp only [checkTableInProgAux] at hchk
      exact checkTableInProgAux_sound rc prog tbl rest (k + 1) (brIdxStep _ br)
        hdrop' hbr_succ.symm hchk

/-- Soundness of `checkTableStrides` on any `mkX64V2Layout` host (`<= std3`):
if `checkTableStrides rc prog tables = true`, every trampoline slot has size `5 + 3 = 8` bytes,
yielding `x64Target.TablesOk h tables`. -/
public theorem x64_tablesOk_of_v2Layout {rc : RelaxChoices} {prog : _root_.Program}
    {baseAddr : Int64} {h : _root_.Host} {tables : List CallTable}
    (hprog : h.prog = prog) (hlay : h.layout.toSpec = mkX64V2Layout rc prog baseAddr)
    (hu : @_root_.Host.LabelsUnique h)
    (hchk : checkTableStrides rc prog tables = true) :
    x64Target.TablesOk h tables := by
  refine x64_tablesOk_of_slot_step h tables hu fun tbl htbl => ?_
  have htbl_chk : checkTableInProg rc prog tbl = true :=
    List.all_eq_true.mp hchk tbl htbl
  obtain ⟨k, hk, hslots⟩ := checkTableInProgAux_sound rc prog tbl prog 0 0
    (by simp) (by cases prog <;> rfl) htbl_chk
  refine ⟨k, by rwa [hprog], fun j hj => ?_⟩
  obtain ⟨hne, hjmp, hnop, hns⟩ := hslots j hj
  have hjmp' : h.prog[k + 1 + 2 * j]? = some (x64JmpD tbl.targets[j]) := by rwa [hprog]
  have hnop' : h.prog[k + 1 + 2 * j + 1]? = some (x64NopD 3) := by rwa [hprog]
  refine ⟨hjmp', hnop', ?_⟩
  have hs1 : h.layout.size (k + 1 + 2 * j) = 5 := by
    rw [← Kraken.Layout.toLayout_toSpec h.layout, Kraken.LayoutSpec.toLayout_size _ hjmp', hlay]
    exact v2InstrSize_x64JmpD hjmp hne hns
  have hs2 : h.layout.size (k + 1 + 2 * j + 1) = 3 := by
    rw [← Kraken.Layout.toLayout_toSpec h.layout, Kraken.LayoutSpec.toLayout_size _ hnop', hlay]
    exact v2InstrSize_x64NopD3 hnop
  omega

/-- Code-image trampoline-table soundness (`<= std3`, Pitfall 3):
given `X64V2CodeLoaded DecodeRel img baseAddr h` (from `x64V2HostOfBuild_loaded` or
`x64_native_image` / `checkImage_loaded`) and `checkTableStrides rc prog tables = true`,
every table in `tables` satisfies `x64Target.TablesOk h tables` at exact 8-byte stride
(`5B jmp rel32 + 3B nop 3`). -/
public theorem x64_tablesOk_of_codeImage
    {DecodeRel : LeanQbe.T.Asm.DecodeRelType _root_.Instr}
    {rc : RelaxChoices} {prog : _root_.Program} {img : CodeImage}
    {baseAddr : Int64} {h : _root_.Host} {tables : List CallTable}
    (hload : X64V2CodeLoaded DecodeRel img baseAddr h)
    (hprog : h.prog = prog) (hlay : h.layout.toSpec = mkX64V2Layout rc prog baseAddr)
    (hchk : checkTableStrides rc prog tables = true) :
    x64Target.TablesOk h tables :=
  x64_tablesOk_of_v2Layout hprog hlay hload.labels_unique hchk

/-- Direct `x64V2HostOfBuild` wrapper for `x64_tablesOk_of_codeImage` (`<= std3`). -/
public theorem x64_tablesOk_of_build (rc : RelaxChoices) (globals : List String)
    (prog : _root_.Program) (img : CodeImage)
    (hbuild : assembleX64CodeImage rc globals prog = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (tables : List CallTable) (hchk : checkTableStrides rc prog tables = true) :
    x64Target.TablesOk (x64V2HostOfBuild rc globals prog img hbuild baseAddr) tables := by
  obtain ⟨hprog, hlay, hload⟩ := x64V2HostOfBuild_loaded rc globals prog img hbuild baseAddr hfit
  exact x64_tablesOk_of_codeImage hload hprog hlay hchk

private theorem flatMap_x64TableSlot_getElem?_bridge :
    ∀ (ts : List Sym) (j : Nat) (hj : j < ts.length),
      (ts.flatMap x64TableSlot)[2 * j]? = some (x64JmpD ts[j]) ∧
      (ts.flatMap x64TableSlot)[2 * j + 1]? = some (x64NopD 3)
  | [], _, hj => by simp at hj
  | f :: rest, 0, _ => by
    simp [x64TableSlot, emitClean, x64JmpD, x64NopD]
  | f :: rest, j + 1, hj => by
    have hj' : j < rest.length := by simp at hj; omega
    have ih := flatMap_x64TableSlot_getElem?_bridge rest j hj'
    simpa [List.flatMap_cons, x64TableSlot, emitClean,
      show 2 * (j + 1) = (2 * j) + 2 by omega,
      show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using ih

/-- Symbolic pinning bridge (`<= std3`): connects any `mkX64V2Layout` host whose trampoline
`[x64JmpD f, x64NopD 3]` slots are pinned non-short in `rc` (e.g. from
`ElfLowerSound.lowerDirectives_closed_sound_pinned`) to `x64Target.TablesOk h tables` without
evaluating `checkTableStrides` on concrete code. -/
public theorem x64_tablesOk_of_pinned_v2Layout {rc : RelaxChoices} {prog : _root_.Program}
    {baseAddr : Int64} {h : _root_.Host} {tables : List CallTable}
    (hprog : h.prog = prog) (hlay : h.layout.toSpec = mkX64V2Layout rc prog baseAddr)
    (hu : @_root_.Host.LabelsUnique h)
    (hpin : ∀ (i : Nat) (f : Sym),
      prog[i]? = some (x64JmpD f) → prog[i + 1]? = some (x64NopD 3) →
      rc.isShortBranch (brIdxAt prog i 0) = false)
    (htbls : ∀ tbl ∈ tables,
      (∀ f ∈ tbl.targets, f.isEmpty = false) ∧
      ∃ k, (x64EmitTable tbl).IsInfixAt prog k) :
    x64Target.TablesOk h tables := by
  refine x64_tablesOk_of_slot_step h tables hu fun tbl htbl => ?_
  obtain ⟨hneAll, k, tail, htail⟩ := htbls tbl htbl
  have hget : ∀ m, m < (x64EmitTable tbl).length →
      prog[k + m]? = (x64EmitTable tbl)[m]? := fun m hm => by
    rw [← List.getElem?_drop, ← htail, List.getElem?_append_left hm]
  have hk : prog[k]? = some (.label tbl.name) := by
    have h0 := hget 0 (by simp [x64EmitTable])
    simpa [x64EmitTable] using h0
  refine ⟨k, by rwa [hprog], fun j hj => ?_⟩
  obtain ⟨hjmp_t, hnop_t⟩ := flatMap_x64TableSlot_getElem?_bridge tbl.targets j hj
  have hlen_t : (tbl.targets.flatMap x64TableSlot).length = 2 * tbl.targets.length := by
    induction tbl.targets with
    | nil => rfl
    | cons _ rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      change 2 + 2 * rest.length = 2 * (rest.length + 1)
      omega
  have hjmp : prog[k + 1 + 2 * j]? = some (x64JmpD tbl.targets[j]) := by
    have h1 := hget (1 + 2 * j) (by
      simp only [x64EmitTable, List.length_cons, hlen_t]; omega)
    rw [show k + (1 + 2 * j) = k + 1 + 2 * j by omega] at h1
    simpa [x64EmitTable, show 1 + 2 * j = (2 * j) + 1 by omega, hjmp_t] using h1
  have hnop : prog[k + 1 + 2 * j + 1]? = some (x64NopD 3) := by
    have h2 := hget (1 + 2 * j + 1) (by
      simp only [x64EmitTable, List.length_cons, hlen_t]; omega)
    rw [show k + (1 + 2 * j + 1) = k + 1 + 2 * j + 1 by omega] at h2
    simpa [x64EmitTable, show 1 + 2 * j + 1 = (2 * j + 1) + 1 by omega, hnop_t] using h2
  have hne : tbl.targets[j].isEmpty = false := hneAll _ (List.getElem_mem hj)
  have hns := hpin (k + 1 + 2 * j) tbl.targets[j] hjmp hnop
  have hjmp' : h.prog[k + 1 + 2 * j]? = some (x64JmpD tbl.targets[j]) := by rwa [hprog]
  have hnop' : h.prog[k + 1 + 2 * j + 1]? = some (x64NopD 3) := by rwa [hprog]
  refine ⟨hjmp', hnop', ?_⟩
  have hs1 : h.layout.size (k + 1 + 2 * j) = 5 := by
    rw [← Kraken.Layout.toLayout_toSpec h.layout, Kraken.LayoutSpec.toLayout_size _ hjmp', hlay]
    exact v2InstrSize_x64JmpD hjmp hne hns
  have hs2 : h.layout.size (k + 1 + 2 * j + 1) = 3 := by
    rw [← Kraken.Layout.toLayout_toSpec h.layout, Kraken.LayoutSpec.toLayout_size _ hnop', hlay]
    exact v2InstrSize_x64NopD3 hnop
  omega

end NativeBridge

public section
export NativeBridge (
  isTableJmpDir isTableNopDir checkTableSlotsAt checkTableInProgAux
  checkTableInProg checkTableStrides
  x64_tablesOk_of_v2Layout x64_tablesOk_of_codeImage
  x64_tablesOk_of_build x64_tablesOk_of_pinned_v2Layout
)
end

end LeanQbe.T.Amd64.AsmV2
