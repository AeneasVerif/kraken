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
open Kraken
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
      h.layout = mkX64V2Layout rc effProg baseAddr ∧
      cert.code.IsInfixAt h.prog k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg h.layout blob ∧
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
      h.layout = mkX64V2Layout rc effProg baseAddr ∧
      cert.code.IsInfixAt h.prog k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg h.layout blob ∧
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

end NativeBridge

end LeanQbe.T.Amd64.AsmV2
