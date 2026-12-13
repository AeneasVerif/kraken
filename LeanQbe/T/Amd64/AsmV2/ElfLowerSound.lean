module

public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.Sound
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import Std.Data.HashMap.Lemmas

/-!
# Closed & Relocated Soundness Bridges for `Amd64/AsmV2.ElfLower` (`<= std3`)

Connects `ElfLower.lowerDirectives` (`loopAlign = false` and `loopAlign = true`, BOTH closed
`lm.relocs = []` and relocated `lm.relocs ≠ []`) directly to `XedKrakenDecodeRel` (over `292`
verbatim Intel XED blocks) and `mkX64V2Layout`, keeping `ElfLower` itself free of `InstrSound*`
and `LeanQbe.T.Amd64.Host` proof dependencies.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open LeanQbe.T.Asm

/-- Closed-module (`loopAlign = false`, `lm.relocs = []`) soundness of `lowerDirectives`
grounded directly in `Amd64/AsmV2.Sound.assembleX64With_refines` (`XedKrakenDecodeRel`
over `292` verbatim Intel XED blocks). -/
public theorem lowerDirectives_closed_sound (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs false bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirs baseAddr
      let exe := layout.apply dirs
      (∃ hsmall : exe.sizeBefore dirs.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirs layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirs layout blob := by
  have hs := lowerDirectives_sound globals dirs false bindLocal lm h
  obtain ⟨rc, ha⟩ := hs.1 rfl hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · exact ⟨rc, ha, hu, hrefProg⟩
  · cases hne

/-- Closed-module (`loopAlign = true`, `lm.relocs = []`) soundness of `lowerDirectives`:
exposes `DirsNopPadded dirs dirsAligned` (Option-A `1..9`-byte `.nop` pads) and full
`CodeBlobRefinesProg XedKrakenDecodeRel` refinement for the loop-aligned `.text` bytes. -/
public theorem lowerDirectives_closed_sound_aligned (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs true bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded dirs dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := layout.apply dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob := by
  obtain ⟨rc, dirsAligned, hpad, ha⟩ :=
    lowerDirectives_aligned_assemble globals dirs bindLocal lm h hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · exact ⟨rc, effProg, hpad, ha, hu, hrefProg⟩
  · cases hne

/-- `brIdxAt` is additive in its accumulator argument. -/
public theorem brIdxAt_add :
    ∀ (dirs : List Directive) (i br : Nat), brIdxAt dirs i br = br + brIdxAt dirs i 0
  | [], _, br => by simp [brIdxAt]
  | _ :: _, 0, br => by simp [brIdxAt]
  | d :: rest, i + 1, br => by
    simp only [brIdxAt]
    rw [brIdxAt_add rest i (brIdxStep d br), brIdxAt_add rest i (brIdxStep d 0)]
    cases d with
    | instr ins =>
      dsimp only [brIdxStep]
      split <;> omega
    | _ => simp [brIdxStep]

/-- `ElfLower.countRelBranchesBefore` matches `Sound.brIdxAt` at every directive index `i`. -/
public theorem countRelBranchesBefore_eq_brIdxAt :
    ∀ (dirs : List Directive) (i : Nat), countRelBranchesBefore dirs i = brIdxAt dirs i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | d :: rest, i + 1 => by
    simp only [brIdxAt]
    rw [brIdxAt_add rest i (brIdxStep d 0), ← countRelBranchesBefore_eq_brIdxAt rest i]
    cases d <;> simp [countRelBranchesBefore, brIdxStep]

/-- Pinned-table closed-module (`loopAlign = false`, `lm.relocs = []`) soundness of
`lowerDirectives`: in addition to `CodeBlobRefinesProg XedKrakenDecodeRel`, every trampoline
`[jmp rel32 f; nop 3]` slot in `dirs` has `rc.isShortBranch (brIdxAt dirs i 0) = false` (Pitfall 3).
-/
public theorem lowerDirectives_closed_sound_pinned (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs false bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      (∀ (i : Nat) (hi : i < dirs.length),
        isPinnedTableJmp dirs[i] dirs[i + 1]? = true →
        rc.isShortBranch (brIdxAt dirs i 0) = false) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirs baseAddr
      let exe := layout.apply dirs
      (∃ hsmall : exe.sizeBefore dirs.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirs layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirs layout blob := by
  obtain ⟨rc, ha, hpin⟩ := lowerDirectives_pinned_sound globals dirs bindLocal lm h hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · refine ⟨rc, ha, ?_, hu, hrefProg⟩
    intro i hi hp
    rw [← countRelBranchesBefore_eq_brIdxAt effProg i]
    exact hpin i hi hp
  · cases hne

/-- Pinned-table closed-module (`loopAlign = true`, `lm.relocs = []`) soundness of
`lowerDirectives`: exposes `DirsNopPadded dirs dirsAligned`, `CodeBlobRefinesProg`, and trampoline
slot pinning `rc.isShortBranch (brIdxAt dirs i 0) = false` (Pitfall 3). -/
public theorem lowerDirectives_closed_sound_aligned_pinned (globals : List String)
    (dirs : List Directive) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs true bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded dirs dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      (∀ (i : Nat) (hi : i < dirs.length),
        isPinnedTableJmp dirs[i] dirs[i + 1]? = true →
        rc.isShortBranch (brIdxAt dirs i 0) = false) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := layout.apply dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob := by
  obtain ⟨rc, dirsAligned, hpad, ha, hpin⟩ :=
    lowerDirectives_aligned_pinned_assemble globals dirs bindLocal lm h hno
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · refine ⟨rc, effProg, hpad, ha, ?_, hu, hrefProg⟩
    intro i hi hp
    rw [← countRelBranchesBefore_eq_brIdxAt dirs i]
    exact hpin i hi hp
  · cases hne

/-! ## Closed-Module `lm.labels` Offset Soundness (`P1-11`) -/

private theorem xedKrakenDecodeRel_len_bounds {bs : List UInt8} {sz : Nat} {ins : Instr}
    {pc : Int64} {labels : Kraken.Label → Int64}
    (h : XedKrakenDecodeRel bs sz ins pc labels) : 1 ≤ sz ∧ sz ≤ 15 := by
  rcases h with ⟨x, hxd, hxm⟩
  have hlen : x.len = sz := hxm.1
  cases hxd with
  | mk _ _ _ _ hl1 hl15 _ => exact ⟨hlen ▸ hl1, hlen ▸ hl15⟩

private theorem pass1Aux_preserves_get {rc : RelaxChoices} :
    ∀ (rest : List _root_.Directive) (pc brIdx : Nat) (map lbls : Std.HashMap String Nat)
      (totalSz : Nat),
      pass1Aux rc rest pc brIdx map = .ok (lbls, totalSz) →
      ∀ s : String, map.contains s = true → lbls[s]? = map[s]?
  | [], _, _, map, lbls, _, h, _, _ => by
    simp only [pass1Aux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; rfl
  | d :: rest, pc, brIdx, map, lbls, totalSz, h, s, hs => by
    unfold pass1Aux at h; dsimp only [bind, Except.bind] at h
    cases d with
    | label l =>
      dsimp only at h
      by_cases hem : l.isEmpty = true
      · simp [hem] at h
      · by_cases hdup : map.contains l = true
        · simp [hem, hdup] at h
        · simp only [hem, hdup, Bool.false_eq_true, ↓reduceIte] at h
          cases hdbl : dirByteLen rc brIdx (.label l) with
          | error _ => rw [hdbl] at h; cases h
          | ok r =>
            rw [hdbl] at h; dsimp only at h
            have hne : l ≠ s := fun heq => hdup (heq ▸ hs)
            have hgetIns : (map.insert l pc)[s]? = map[s]? := by
              rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne]; rfl
            have hcon' : (map.insert l pc).contains s = true := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, hgetIns,
                ← Std.HashMap.contains_eq_isSome_getElem?]; exact hs
            exact (pass1Aux_preserves_get rest _ _ _ lbls totalSz h s hcon').trans hgetIns
    | byteArray _ | word _ _ | instr _ =>
      dsimp only at h
      cases hdbl : dirByteLen rc brIdx _ with
      | error _ => rw [hdbl] at h; cases h
      | ok r =>
        rw [hdbl] at h; dsimp only at h
        exact pass1Aux_preserves_get rest _ _ map lbls totalSz h s hs

private theorem pass1Aux_label_offset_eq {rc : RelaxChoices} (prog : _root_.Program)
    (baseAddr : Int64) (lbls : Std.HashMap String Nat) (totalSz : Nat) (out : ByteArray) :
    ∀ (rest : List _root_.Directive) (i brIdx : Nat) (map : Std.HashMap String Nat)
      (acc : ByteArray),
      i ≤ prog.length →
      rest = prog.drop i →
      brIdx = brIdxAt prog i 0 →
      pass1Aux rc rest (((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore i) brIdx map =
        .ok (lbls, totalSz) →
      emitProgAux rc (fun s => lbls[s]?) rest
        (((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore i) brIdx acc = .ok out →
      ∀ (k : Nat) (l : String), i ≤ k → prog[k]? = some (.label l) →
        lbls[l]? = some (((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore k) := by
  intro rest
  induction rest with
  | nil =>
    intro i _ _ _ hi hdrop _ _ _ k l hik hk
    have hle : prog.length ≤ i := List.drop_eq_nil_iff.mp hdrop.symm
    have hlt : k < prog.length := (List.getElem?_eq_some_iff.mp hk).1
    omega
  | cons d rest' ih =>
    intro i brIdx map acc hi hdrop hbr hp1 hem k l hik hk
    let layout := mkX64V2Layout rc prog baseAddr
    let exe := layout.apply prog
    have hi_lt : i < prog.length := by
      cases Nat.lt_or_ge i prog.length with
      | inl h => exact h
      | inr h => rw [List.drop_of_length_le h] at hdrop; cases hdrop
    have hdrop_cons : prog.drop i = prog[i] :: prog.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    rw [hdrop_cons] at hdrop
    injection hdrop with hdi hdrop'
    have hgi : prog[i]? = some d := by rw [List.getElem?_eq_getElem hi_lt, hdi]
    unfold emitProgAux at hem; dsimp only [bind, Except.bind] at hem
    cases hemit : encodeDirectiveAt rc (fun s => lbls[s]?) (exe.sizeBefore i) brIdx d with
    | error _ => rw [hemit] at hem; cases hem
    | ok resEm =>
      rw [hemit] at hem; dsimp only at hem
      rcases resEm with ⟨bs, brEm⟩
      unfold pass1Aux at hp1; dsimp only [bind, Except.bind] at hp1
      have hbr' : brEm = brIdxAt prog (i + 1) 0 := by
        rw [brIdxAt_succ prog i 0 hi_lt, ← hdi, ← hbr]
        cases d with
        | label _ =>
          unfold encodeDirectiveAt at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
          exact hemit.2.symm
        | byteArray _ =>
          unfold encodeDirectiveAt at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
          exact hemit.2.symm
        | word n e =>
          unfold encodeDirectiveAt at hemit; dsimp only at hemit
          cases hew : evalWordBytesX64 n e with
          | none => rw [hew] at hemit; cases hemit
          | some _ =>
            rw [hew] at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
            exact hemit.2.symm
        | instr ins =>
          let dum : Kraken.Label → Int64 := fun s =>
            match lbls[s]? with | some t => Int64.ofNat t | none => 0
          have hdum : ∀ sym tpc, lbls[sym]? = some tpc →
              dum sym = (0 : Int64) + Int64.ofNat tpc := by
            intro sym tpc hs; dsimp only [dum]; rw [hs]; simp
          have hdir := (encodeDirectiveAt_instr_sound (0 : Int64) hdum hemit).1.1
          exact dirByteLen_brIdx hdir
      cases d with
      | label l0 =>
        unfold encodeDirectiveAt at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
        rcases hemit with ⟨rfl, rfl⟩
        dsimp only at hp1
        by_cases hem0 : l0.isEmpty = true
        · simp [hem0] at hp1
        · by_cases hdup : map.contains l0 = true
          · simp [hem0, hdup] at hp1
          · simp only [hem0, hdup, Bool.false_eq_true, ↓reduceIte] at hp1
            have hd0 : dirByteLen rc brIdx (.label l0) = .ok (0, brIdx) := by
              simp [dirByteLen, hem0]
            rw [hd0] at hp1; dsimp only at hp1
            have hsb : exe.sizeBefore (i + 1) = exe.sizeBefore i := by
              have hs := Kraken.Executable.sizeBefore_succ exe
                (c := ⟨prog[i], layout.size prog[i] i⟩)
                (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hi_lt]; rfl)
              rw [hs]; dsimp only; rw [← hdi]; dsimp only [Kraken.LayoutSpec.size]; omega
            by_cases hki : k = i
            · subst hki
              rw [hgi] at hk; injection hk with hk; injection hk with hl0; subst hl0
              have hcon : (map.insert l0 (exe.sizeBefore k)).contains l0 = true := by
                rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert]; simp
              have hpres := pass1Aux_preserves_get rest' _ _ _ lbls totalSz hp1 l0 hcon
              simpa [Std.HashMap.getElem?_insert] using hpres
            · simp only [List.length_nil, Nat.add_zero] at hp1 hem
              have hp1' : pass1Aux rc rest' (exe.sizeBefore (i + 1)) brIdx
                  (map.insert l0 (exe.sizeBefore i)) = .ok (lbls, totalSz) := by
                rwa [hsb]
              have hem' : emitProgAux rc (fun s => lbls[s]?) rest' (exe.sizeBefore (i + 1)) brIdx
                  (pushBytes acc []) = .ok out := by
                rwa [hsb]
              exact ih (i + 1) brIdx (map.insert l0 (exe.sizeBefore i)) (pushBytes acc [])
                (Nat.succ_le_of_lt hi_lt) hdrop' hbr' hp1' hem' k l (by omega) hk
      | byteArray a =>
        unfold encodeDirectiveAt at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
        rcases hemit with ⟨rfl, rfl⟩
        dsimp only at hp1
        have hlen : a.data.toList.length = a.size := Array.length_toList
        have hd0 : dirByteLen rc brIdx (.byteArray a) = .ok (a.size, brIdx) := rfl
        rw [hd0] at hp1; dsimp only at hp1
        have hsb : exe.sizeBefore (i + 1) = exe.sizeBefore i + a.size := by
          have hs := Kraken.Executable.sizeBefore_succ exe
            (c := ⟨prog[i], layout.size prog[i] i⟩)
            (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hi_lt]; rfl)
          rw [hs]; dsimp only; rw [← hdi]; rfl
        have hki : k ≠ i := fun heq => by subst heq; rw [hgi] at hk; cases hk
        rw [hlen] at hem; rw [← hsb] at hp1 hem
        exact ih (i + 1) brIdx map (pushBytes acc a.data.toList)
          (Nat.succ_le_of_lt hi_lt) hdrop' hbr' hp1 hem k l (by omega) hk
      | word n e =>
        unfold encodeDirectiveAt at hemit; dsimp only at hemit
        cases hew : evalWordBytesX64 n e with
        | none => rw [hew] at hemit; cases hemit
        | some wbs =>
          rw [hew] at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
          rcases hemit with ⟨rfl, rfl⟩
          dsimp only at hp1
          have hd0 : dirByteLen rc brIdx (.word n e) = .ok (wbs.length, brIdx) := by
            simp [dirByteLen, hew]
          rw [hd0] at hp1; dsimp only at hp1
          have hwlen : wbs.length = n := by
            unfold evalWordBytesX64 at hew
            split at hew
            · cases hew
            · cases hev : evalConstInt e with
              | error _ => rw [hev] at hew; cases hew
              | ok v =>
                rw [hev] at hew; simp only [Option.some.injEq] at hew
                rw [← hew, Int.toBytes_length]
          have hsb : exe.sizeBefore (i + 1) = exe.sizeBefore i + wbs.length := by
            have hs := Kraken.Executable.sizeBefore_succ exe
              (c := ⟨prog[i], layout.size prog[i] i⟩)
              (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hi_lt]; rfl)
            rw [hs]; dsimp only; rw [← hdi]; dsimp only [Kraken.LayoutSpec.size]; omega
          have hki : k ≠ i := fun heq => by subst heq; rw [hgi] at hk; cases hk
          rw [← hsb] at hp1 hem
          exact ih (i + 1) brIdx map (pushBytes acc wbs)
            (Nat.succ_le_of_lt hi_lt) hdrop' hbr' hp1 hem k l (by omega) hk
      | instr ins =>
        dsimp only at hp1
        let dum : Kraken.Label → Int64 := fun s =>
          match lbls[s]? with | some t => Int64.ofNat t | none => 0
        have hdum : ∀ sym tpc, lbls[sym]? = some tpc → dum sym = (0 : Int64) + Int64.ofNat tpc := by
          intro sym tpc hs; dsimp only [dum]; rw [hs]; simp
        have hst := (encodeDirectiveAt_instr_sound (0 : Int64) hdum hemit).1
        rw [hst.1] at hp1; dsimp only at hp1
        have hlaySz : layout.size (.instr ins) i = bs.length := by
          change v2InstrSize rc prog i = bs.length
          dsimp only [v2InstrSize]
          rw [hgi]; dsimp only; rw [← hbr, hst.1]
          have hne : bs.length ≠ 0 := by have := hst.2.1; omega
          simp [hne]
        have hsb : exe.sizeBefore (i + 1) = exe.sizeBefore i + bs.length := by
          have hs := Kraken.Executable.sizeBefore_succ exe
            (c := ⟨prog[i], layout.size prog[i] i⟩)
            (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hi_lt]; rfl)
          rw [hs]; dsimp only; rw [← hdi, hlaySz]
        have hki : k ≠ i := fun heq => by subst heq; rw [hgi] at hk; cases hk
        rw [← hsb] at hp1 hem
        exact ih (i + 1) brEm map (pushBytes acc bs)
          (Nat.succ_le_of_lt hi_lt) hdrop' hbr' hp1 hem k l (by omega) hk

private theorem pass1Layout_label_eq_sizeBefore {rc : RelaxChoices} {prog : _root_.Program}
    {lbls : Std.HashMap String Nat} {totalSz : Nat} {blob : CodeBlob}
    (hp1 : pass1Layout rc prog = .ok (lbls, totalSz))
    (ha : assembleX64With rc prog none = .ok blob) (baseAddr : Int64) :
    let exe := (mkX64V2Layout rc prog baseAddr).apply prog
    ∀ (k : Nat) (l : String), prog[k]? = some (.label l) → lbls[l]? = some (exe.sizeBefore k) := by
  unfold assembleX64With at ha; dsimp only [bind, Except.bind] at ha
  by_cases hal : rc.alignLoopHeaders = true
  · simp [hal] at ha
  · simp only [hal, Bool.false_eq_true, ↓reduceIte, placeEntryZero, pure, Except.pure,
      hp1] at ha
    split at ha
    · contradiction
    · cases hem : emitProgAux rc (fun s => lbls[s]?) prog 0 0
          (ByteArray.emptyWithCapacity totalSz) with
      | error _ => rw [hem] at ha; cases ha
      | ok out =>
        intro exe k l hk
        exact pass1Aux_label_offset_eq prog baseAddr lbls totalSz out (prog.drop 0) 0 0 {}
          (ByteArray.emptyWithCapacity totalSz) (Nat.zero_le _) rfl (by cases prog <;> rfl)
          (by simpa [pass1Layout, Kraken.Executable.sizeBefore] using hp1)
          (by simpa [Kraken.Executable.sizeBefore] using hem) k l (Nat.zero_le k) hk

private theorem collectLabelsFromDirs_spec (isGlobal : String → Bool)
    (lbls : Std.HashMap String Nat) :
    ∀ (dirs : List Directive) (out : List ElfLabel),
      collectLabelsFromDirs isGlobal lbls dirs = .ok out →
      out.map (·.name) = _root_.Program.definedLabels dirs ∧
      (∀ lbl ∈ out, lbls.get? lbl.name = some lbl.offset ∧
        ∃ k < dirs.length, dirs[k]? = some (.label lbl.name)) ∧
      (∀ (k : Nat) (l : String), dirs[k]? = some (.label l) →
        ∃ lbl ∈ out, lbl.name = l ∧ lbls.get? l = some lbl.offset)
  | [], out, h => by
    simp only [collectLabelsFromDirs, Except.ok.injEq] at h; subst h
    exact ⟨rfl, (fun _ hm => by cases hm), (fun _ _ hk => by cases hk)⟩
  | .label l :: rest, out, h => by
    simp only [collectLabelsFromDirs, bind, Except.bind] at h
    cases hg : lbls.get? l with
    | none => rw [hg] at h; cases h
    | some off =>
      rw [hg] at h; dsimp only at h
      cases htail : collectLabelsFromDirs isGlobal lbls rest with
      | error _ => rw [htail] at h; cases h
      | ok tail =>
        rw [htail] at h; simp only [Except.ok.injEq] at h; subst h
        obtain ⟨hmap, hmem, hrev⟩ := collectLabelsFromDirs_spec isGlobal lbls rest tail htail
        refine ⟨by simp [_root_.Program.definedLabels, hmap], ?_, ?_⟩
        · intro lbl hlbl
          rcases List.mem_cons.mp hlbl with rfl | hrest
          · exact ⟨hg, 0, Nat.zero_lt_succ _, rfl⟩
          · obtain ⟨hg', k, hk, hgk⟩ := hmem lbl hrest
            exact ⟨hg', k + 1, Nat.succ_lt_succ hk, hgk⟩
        · intro k nm hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq,
              Kraken.Directive.label.injEq] at hk
            subst hk
            exact ⟨_, List.mem_cons_self, rfl, hg⟩
          | succ k' =>
            obtain ⟨lbl, hlbl, hnm, hg'⟩ := hrev k' nm hk
            exact ⟨lbl, List.mem_cons_of_mem _ hlbl, hnm, hg'⟩
  | .byteArray _ :: rest, out, h | .word _ _ :: rest, out, h | .instr _ :: rest, out, h => by
    simp only [collectLabelsFromDirs] at h
    obtain ⟨hmap, hmem, hrev⟩ := collectLabelsFromDirs_spec isGlobal lbls rest out h
    refine ⟨hmap, ?_, ?_⟩
    · intro lbl hlbl
      obtain ⟨hg, k, hk, hgk⟩ := hmem lbl hlbl
      exact ⟨hg, k + 1, Nat.succ_lt_succ hk, hgk⟩
    · intro k nm hk
      cases k with
      | zero => simp at hk
      | succ k' => exact hrev k' nm hk

private theorem closed_labels_sound_core {rc : RelaxChoices} {prog : _root_.Program}
    {lbls : Std.HashMap String Nat} {totalSz : Nat} {isGlobal : String → Bool}
    {bytes : ByteArray} {outLbls : List ElfLabel}
    (hp1 : pass1Layout rc prog = .ok (lbls, totalSz))
    (ha : assembleX64With rc prog none = .ok (CodeBlob.mkChecked .x86_64 bytes))
    (hcol : collectLabelsFromDirs isGlobal lbls prog = .ok outLbls)
    (baseAddr : Int64) :
    let blob := CodeBlob.mkChecked .x86_64 bytes
    let layout := mkX64V2Layout rc prog baseAddr
    let exe := layout.apply prog
    (∃ hsmall : exe.sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64V2Host prog layout hsmall)) ∧
    CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf prog layout blob ∧
    (outLbls.map (·.name)).Nodup ∧
    (∀ lbl ∈ outLbls,
      ∃ k < prog.length, prog[k]? = some (.label lbl.name) ∧
        exe.sizeBefore k = lbl.offset ∧
        x64LabelsOf exe lbl.name = baseAddr + Int64.ofNat lbl.offset ∧
        lbl.offset ≤ bytes.size) ∧
    (∀ (k : Nat) (l : String), prog[k]? = some (.label l) →
      ∃ lbl ∈ outLbls, lbl.name = l ∧ lbl.offset = exe.sizeBefore k) := by
  have href := assembleX64With_refines ha baseAddr
  rcases href with ⟨effProg, k₀, hpl, _, _, _, hhu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, heff⟩ | ⟨_, hne, _⟩
  · cases heff
    rcases hhu with ⟨hsmall, hu⟩
    have hlEq := pass1Layout_label_eq_sizeBefore hp1 ha baseAddr
    obtain ⟨hmap, hmem, hrev⟩ := collectLabelsFromDirs_spec isGlobal lbls prog outLbls hcol
    have hndProg : (_root_.Program.definedLabels prog).Nodup := by
      have hsub : ∀ (i j : Nat) (l : String),
          prog[i]? = some (.label l) → prog[j]? = some (.label l) → i = j :=
        fun i j l hi hj => hu i j l hi hj
      suffices ∀ (xs : List _root_.Directive),
          (∀ (i j : Nat) (l : String), xs[i]? = some (Kraken.Directive.label l) →
            xs[j]? = some (Kraken.Directive.label l) → i = j) →
          (_root_.Program.definedLabels xs).Nodup from this prog hsub
      intro xs
      induction xs with
      | nil => intro _; exact List.nodup_nil
      | cons d rest ih =>
        intro huniq
        cases d with
        | label l =>
          simp only [_root_.Program.definedLabels, List.filterMap_cons, List.nodup_cons]
          refine ⟨?_, ih fun i j nm hi hj => Nat.succ.inj (huniq (i + 1) (j + 1) nm hi hj)⟩
          intro hmemL
          obtain ⟨d', hd', hd'eq⟩ := List.mem_filterMap.mp hmemL
          cases d' with
          | label l' =>
            simp only [Option.some.injEq] at hd'eq; subst hd'eq
            obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hd'
            have heq := huniq 0 (j + 1) l' rfl
              (by rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, hgj])
            cases heq
          | _ => cases hd'eq
        | byteArray _ | word _ _ | instr _ =>
          exact ih fun i j nm hi hj => Nat.succ.inj (huniq (i + 1) (j + 1) nm hi hj)
    have hszBytes : bytes.size =
        ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore prog.length :=
      hrefProg.1
    refine ⟨⟨hsmall, hu⟩, hrefProg, hmap ▸ hndProg, ?_, ?_⟩
    · intro lbl hlbl
      obtain ⟨hg, k, hk, hgk⟩ := hmem lbl hlbl
      have hsb := hlEq k lbl.name hgk
      have hgetEq : lbls.get? lbl.name = lbls[lbl.name]? := rfl
      rw [hgetEq, hsb, Option.some.injEq] at hg
      have haddr := x64V2Host_label_eq_addrOf_of_unique prog (mkX64V2Layout rc prog baseAddr)
        hsmall hu hgk
      have hprogLen :
          (((mkX64V2Layout rc prog baseAddr).apply prog).program).length = prog.length := by
        simp [Kraken.LayoutSpec.apply, Kraken.Layout.apply]
      have hle : ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore k ≤
          ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore prog.length := by
        rw [← hprogLen]; exact Kraken.Executable.sizeBefore_le_total _ k
      refine ⟨k, hk, hgk, hg, ?_, by omega⟩
      rw [haddr, Kraken.Executable.addrOf, hg]; rfl
    · intro k l hk
      obtain ⟨lbl, hlbl, hnm, hg⟩ := hrev k l hk
      have hsb := hlEq k l hk
      have hgetEq : lbls.get? l = lbls[l]? := rfl
      rw [hgetEq, hsb, Option.some.injEq] at hg
      exact ⟨lbl, hlbl, hnm, hg.symm⟩
  · cases hne

/-- Closed-module (`loopAlign = false`, `lm.relocs = []`) soundness WITH verified `lm.labels`
offset agreement against `mkX64V2Layout` / `assembleX64With` (`P1-11`). -/
public theorem lowerDirectives_closed_labels_sound (globals : List String) (dirs : List Directive)
    (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs false bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirs baseAddr
      let exe := layout.apply dirs
      (∃ hsmall : exe.sizeBefore dirs.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirs layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf dirs layout blob ∧
      (lm.labels.map (·.name)).Nodup ∧
      (∀ lbl ∈ lm.labels,
        ∃ k < dirs.length, dirs[k]? = some (.label lbl.name) ∧
          exe.sizeBefore k = lbl.offset ∧
          x64LabelsOf exe lbl.name = baseAddr + Int64.ofNat lbl.offset ∧
          lbl.offset ≤ lm.bytes.size) ∧
      (∀ (k : Nat) (l : String), dirs[k]? = some (.label l) →
        ∃ lbl ∈ lm.labels, lbl.name = l ∧ lbl.offset = exe.sizeBefore k) := by
  rcases lowerDirectives_cases globals dirs false bindLocal lm h with
    ⟨_, _, _, rc, lbls, totalSz, isGlobal, hp1, ha, hcol⟩ |
    ⟨hbad, _⟩ |
    ⟨_, hne, _⟩
  · exact ⟨rc, ha, closed_labels_sound_core hp1 ha hcol baseAddr⟩
  · cases hbad
  · exact absurd hno hne

/-- Closed-module (`loopAlign = true`, `lm.relocs = []`) soundness WITH verified `lm.labels`
offset agreement against `mkX64V2Layout rc dirsAligned baseAddr` (`P1-11`). -/
public theorem lowerDirectives_closed_labels_sound_aligned (globals : List String)
    (dirs : List Directive) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs true bindLocal = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List Directive),
      DirsNopPadded dirs dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := layout.apply dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob ∧
      (lm.labels.map (·.name)).Nodup ∧
      (∀ lbl ∈ lm.labels,
        ∃ k < dirsAligned.length, dirsAligned[k]? = some (.label lbl.name) ∧
          exe.sizeBefore k = lbl.offset ∧
          x64LabelsOf exe lbl.name = baseAddr + Int64.ofNat lbl.offset ∧
          lbl.offset ≤ lm.bytes.size) ∧
      (∀ (k : Nat) (l : String), dirsAligned[k]? = some (.label l) →
        ∃ lbl ∈ lm.labels, lbl.name = l ∧ lbl.offset = exe.sizeBefore k) := by
  rcases lowerDirectives_cases globals dirs true bindLocal lm h with
    ⟨hbad, _⟩ |
    ⟨_, _, _, rc, dirsAligned, lbls, totalSz, isGlobal, hpad, hp1, ha, hcol⟩ |
    ⟨_, hne, _⟩
  · cases hbad
  · exact ⟨rc, dirsAligned, hpad, ha, closed_labels_sound_core hp1 ha hcol baseAddr⟩
  · exact absurd hno hne

/-! ## Relocated-Module (`lm.relocs ≠ []`) & Unified Full Soundness (`P1-11`) -/

/-- Verification predicate for Option-A `1..9`-byte `.nop` alignment padding chunks in `bytes`
starting at `pc`, backed verbatim by Intel XED `XedKrakenDecodeRel`. -/
@[expose] public def X64NopPadSound (bytes : ByteArray) (baseAddr : Int64)
    (labels : Kraken.Label → Int64) : Nat → List Nat → Prop
  | _, [] => True
  | pc, k :: ks =>
    1 ≤ k ∧ k ≤ 9 ∧ pc + k ≤ bytes.size ∧
    (∀ tail : List UInt8,
      XedKrakenDecodeRel ((bytes.extract pc (pc + k)).data.toList ++ tail) k
        (.regular .W64 .W64 (.nop k)) (baseAddr + Int64.ofNat pc) labels) ∧
    X64NopPadSound bytes baseAddr labels (pc + k) ks

/-- Splice the 4 little-endian bytes `u32LE d32` into `bs` at byte offset `off`. -/
@[expose] public def spliceU32LE (bs : List UInt8) (off : Nat) (d32 : BitVec 32) : List UInt8 :=
  bs.take off ++ u32LE d32 ++ bs.drop (off + 4)

/-- Per-instruction soundness witness for lowered x86-64 ELF code (BOTH unrelocated and relocated
instructions, backed verbatim by Intel XED `XedKrakenDecodeRel`).

For relocated instructions (`some r`):
- `R_X86_64_PC32` uniquely pins the trailing immediate byte length `tlen` to
  `(encodeImm pkt.imm).length`, fixing `r.offset = pc + (sz - 4 - tlen)` and
  `r.addend = -(4 + tlen)`.
- For **every** `d32 : BitVec 32` and trailing byte stream `tail`, splicing `u32LE d32` into
  `[r.offset, r.offset + 4)` decodes verbatim under Intel XED `XedKrakenDecodeRel` with symbol
  address `baseAddr + Int64.ofNat r.offset - r.addend + Int64.ofBitVec (d32.signExtend 64)`. -/
@[expose] public def X64RelocInstrSound (bytes : ByteArray) (baseAddr : Int64)
    (labels : Kraken.Label → Int64) (pc : Nat) (ins : Instr) (sz : Nat)
    (r? : Option ElfReloc) : Prop :=
  1 ≤ sz ∧ sz ≤ 15 ∧ pc + sz ≤ bytes.size ∧
  match r? with
  | none =>
    ∀ tail : List UInt8,
      XedKrakenDecodeRel ((bytes.extract pc (pc + sz)).data.toList ++ tail) sz
        ins (baseAddr + Int64.ofNat pc) labels
  | some r =>
    pc ≤ r.offset ∧ r.offset + 4 ≤ pc + sz ∧
    (bytes.data.toList.drop r.offset).take 4 = [0, 0, 0, 0] ∧
    r.sym.isEmpty = false ∧
    ((r.kind = .x86_64Plt32 ∧ r.addend = -4 ∧ r.offset + 4 = pc + sz ∧
       ((∃ cc, ins = .regular .W64 .W64 (.jcc cc r.sym) ∧ r.offset = pc + 2 ∧ sz = 6) ∨
        (∃ disp, extractRelLabel? disp = some r.sym ∧
          ins = .regular .W64 .W64 (.jmp (.rel disp)) ∧ r.offset = pc + 1 ∧ sz = 5) ∨
        (∃ disp, extractRelLabel? disp = some r.sym ∧
          ins = .regular .W64 .W64 (.call (.rel disp)) ∧ r.offset = pc + 1 ∧ sz = 5))) ∨
     (r.kind = .x86_64Pc32 ∧
       ∃ a tlen, ripAddrOfInstr? ins = some a ∧ a.base = some .rip ∧
         extractRelLabel? a.disp = some r.sym ∧
         4 + tlen ≤ sz ∧ r.offset = pc + (sz - 4 - tlen) ∧
         r.addend = Int64.ofInt (-((4 + tlen : Nat) : Int)) ∧
         ∃ pkt, encodeNonBranchPacket (resRipZeroFor r.sym) ins = .ok pkt ∧
           tlen = (encodeImm pkt.imm).length)) ∧
    ∀ (d32 : BitVec 32) (tail : List UInt8),
      XedKrakenDecodeRel
        (spliceU32LE (bytes.extract pc (pc + sz)).data.toList (r.offset - pc) d32 ++ tail) sz
        ins (baseAddr + Int64.ofNat pc)
        (fun l => if l == r.sym then
          baseAddr + Int64.ofNat r.offset - r.addend + Int64.ofBitVec (d32.signExtend 64)
         else labels l)

/-- Splicing `u32LE d32` into `bytes` at `off` and extracting `[pc, pc + sz)` agrees with
`spliceU32LE` directly on the `[pc, pc + sz)` instruction slice. -/
public theorem spliceU32LE_extract_eq (bytes : ByteArray) (pc sz off : Nat) (d32 : BitVec 32)
    (hle : pc ≤ off) (hhi : off + 4 ≤ pc + sz) (hsz : pc + sz ≤ bytes.size) :
    ((spliceU32LE bytes.data.toList off d32).drop pc).take sz =
      spliceU32LE (bytes.extract pc (pc + sz)).data.toList (off - pc) d32 := by
  have hlenB : bytes.data.toList.length = bytes.size := Array.length_toList
  have hlenU : (u32LE d32).length = 4 := rfl
  have hlenExt : (bytes.extract pc (pc + sz)).data.toList.length = sz := by
    rw [Array.length_toList]; change (bytes.extract pc (pc + sz)).size = sz
    rw [ByteArray.size_extract]; omega
  have hlenSpl : (spliceU32LE bytes.data.toList off d32).length = bytes.size := by
    simp only [spliceU32LE, List.length_append, List.length_take, List.length_drop, hlenB, hlenU]
    omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, spliceU32LE, List.length_append, hlenExt, hlenU]
    omega
  · intro i hi1 _
    have hi : i < sz := by simp only [List.length_take, List.length_drop, hlenSpl] at hi1; omega
    have hlTk : (bytes.data.toList.take off).length = off := by rw [List.length_take, hlenB]; omega
    have hlTk2 : ((bytes.data.toList.drop pc).take sz |>.take (off - pc)).length = off - pc := by
      simp only [List.length_take, List.length_drop, hlenB]; omega
    rw [List.getElem_take, List.getElem_drop]
    simp only [spliceU32LE, byteArray_toList_extract, Nat.add_sub_cancel_left]
    by_cases h1 : i < off - pc
    · rw [List.getElem_append_left (by rw [List.length_append, hlTk, hlenU]; omega),
          List.getElem_append_left (by rw [hlTk]; omega),
          List.getElem_append_left (by rw [List.length_append, hlTk2, hlenU]; omega),
          List.getElem_append_left (by rw [hlTk2]; omega)]
      simp only [List.getElem_take, List.getElem_drop]
    · by_cases h2 : i < off - pc + 4
      · rw [List.getElem_append_left (by rw [List.length_append, hlTk, hlenU]; omega),
            List.getElem_append_right (by rw [hlTk]; omega),
            List.getElem_append_left (by rw [List.length_append, hlTk2, hlenU]; omega),
            List.getElem_append_right (by rw [hlTk2]; omega)]
        congr 1; rw [hlTk, hlTk2]; omega
      · rw [List.getElem_append_right (by rw [List.length_append, hlTk, hlenU]; omega),
            List.getElem_append_right (by rw [List.length_append, hlTk2, hlenU]; omega)]
        simp only [List.getElem_drop, List.getElem_take]
        congr 1; rw [List.length_append, List.length_append, hlTk, hlTk2, hlenU]; omega

/-- Inductive lockstep soundness over original directives `dirs`, emitted `elfLabels`, and
emitted `relocs` across `[pc, endPc)` of `bytes`. -/
public inductive X64RelocDirsSound (bytes : ByteArray) (baseAddr : Int64)
    (labels : Kraken.Label → Int64) :
    List Directive → List ElfLabel → List ElfReloc → Nat → Nat → Prop where
  | nil (pc : Nat) :
    X64RelocDirsSound bytes baseAddr labels [] [] [] pc pc
  | label (l : String) (ks : List Nat) (lbl : ElfLabel)
      (rest : List Directive) (restLbls : List ElfLabel) (relocs : List ElfReloc)
      (pc endPc : Nat) :
    X64NopPadSound bytes baseAddr labels pc ks →
    lbl.name = l → lbl.offset = pc + ks.sum →
    labels l = baseAddr + Int64.ofNat (pc + ks.sum) →
    X64RelocDirsSound bytes baseAddr labels rest restLbls relocs (pc + ks.sum) endPc →
    X64RelocDirsSound bytes baseAddr labels (.label l :: rest) (lbl :: restLbls) relocs pc endPc
  | byteArray (a : ByteArray) (rest : List Directive)
      (elfLbls : List ElfLabel) (relocs : List ElfReloc) (pc endPc : Nat) :
    pc + a.size ≤ bytes.size →
    (bytes.extract pc (pc + a.size)).data.toList = a.data.toList →
    X64RelocDirsSound bytes baseAddr labels rest elfLbls relocs (pc + a.size) endPc →
    X64RelocDirsSound bytes baseAddr labels (.byteArray a :: rest) elfLbls relocs pc endPc
  | word (n : Nat) (e : ConstExpr) (wbs : List UInt8) (rest : List Directive)
      (elfLbls : List ElfLabel) (relocs : List ElfReloc) (pc endPc : Nat) :
    evalWordBytesX64 n e = some wbs →
    pc + wbs.length ≤ bytes.size →
    (bytes.extract pc (pc + wbs.length)).data.toList = wbs →
    X64RelocDirsSound bytes baseAddr labels rest elfLbls relocs (pc + wbs.length) endPc →
    X64RelocDirsSound bytes baseAddr labels (.word n e :: rest) elfLbls relocs pc endPc
  | instrNoReloc (ins : Instr) (sz : Nat) (rest : List Directive)
      (elfLbls : List ElfLabel) (relocs : List ElfReloc) (pc endPc : Nat) :
    X64RelocInstrSound bytes baseAddr labels pc ins sz none →
    X64RelocDirsSound bytes baseAddr labels rest elfLbls relocs (pc + sz) endPc →
    X64RelocDirsSound bytes baseAddr labels (.instr ins :: rest) elfLbls relocs pc endPc
  | instrReloc (ins : Instr) (sz : Nat) (r : ElfReloc) (rest : List Directive)
      (elfLbls : List ElfLabel) (relocs : List ElfReloc) (pc endPc : Nat) :
    X64RelocInstrSound bytes baseAddr labels pc ins sz (some r) →
    X64RelocDirsSound bytes baseAddr labels rest elfLbls relocs (pc + sz) endPc →
    X64RelocDirsSound bytes baseAddr labels (.instr ins :: rest) elfLbls (r :: relocs) pc endPc

private theorem alignPadForLabel_le_31 (isLoopHdr : String → Bool) (l : String) (pc : Nat)
    (isSmallInner : String → Bool) :
    alignPadForLabel isLoopHdr l pc isSmallInner ≤ 31 := by
  cases h1 : isLoopHdr l <;>
    cases h2 : LeanQbe.T.PrintAlignCommon.isLocalLabel l <;>
    cases h3 : isSmallInner l <;>
    simp only [alignPadForLabel, alignPadLen, fullLoopAlignPadLen, entryAlignPadLen,
      h1, h2, h3, Bool.false_eq_true, ↓reduceIte] <;>
    repeat' (first | omega | split | (simp only [beq_iff_eq] at *; omega))

private theorem encodeNopOne_eq_packet {k : Nat} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∃ pkt, encodeNopPacket k = .ok pkt ∧ encodePacket pkt = encodeNopOne k ∧
      (encodeNopOne k).length = k := by
  match k, hk1, hk9 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ =>
    exact ⟨_, rfl, rfl, rfl⟩

private theorem list_take_append_exact {α : Type} (xs ys : List α) {n : Nat} (hn : xs.length = n) :
    (xs ++ ys).take n = xs := by
  subst hn; rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem list_drop_append_exact {α : Type} (xs ys : List α) {n : Nat} (hn : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  subst hn; rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

private theorem nopPad_sound_of_slice (bytes : ByteArray) (baseAddr : Int64)
    (labels : Kraken.Label → Int64) :
    ∀ (ks : List Nat) (pc : Nat),
      (∀ k ∈ ks, 1 ≤ k ∧ k ≤ 9) →
      pc + ks.sum ≤ bytes.size →
      (bytes.extract pc (pc + ks.sum)).data.toList = ks.flatMap encodeNopOne →
      X64NopPadSound bytes baseAddr labels pc ks
  | [], _, _, _, _ => trivial
  | k :: rest, pc, hks, hle, hext => by
    have ⟨hk1, hk9⟩ := hks k List.mem_cons_self
    obtain ⟨pkt, hpkt, hbytesEq, hkLen⟩ := encodeNopOne_eq_packet hk1 hk9
    have hsum : (k :: rest).sum = k + rest.sum := rfl
    have hflat : (k :: rest).flatMap encodeNopOne =
        encodeNopOne k ++ rest.flatMap encodeNopOne := rfl
    have hext' : (bytes.extract pc (pc + (k + rest.sum))).data.toList =
        encodeNopOne k ++ rest.flatMap encodeNopOne := by
      simpa [hsum, hflat] using hext
    have hext1 : (bytes.extract pc (pc + k)).data.toList = encodeNopOne k := by
      have h2 := congrArg (List.take k) hext'
      rw [list_take_append_exact _ _ hkLen, byteArray_toList_extract, List.take_take,
        show min k (pc + (k + rest.sum) - pc) = k by omega] at h2
      rw [byteArray_toList_extract, show pc + k - pc = k by omega]; exact h2
    have hext2 :
        (bytes.extract (pc + k) (pc + k + rest.sum)).data.toList = rest.flatMap encodeNopOne := by
      have h2 := congrArg (List.drop k) hext'
      rw [list_drop_append_exact _ _ hkLen, byteArray_toList_extract, List.drop_take,
        List.drop_drop, show pc + (k + rest.sum) - pc - k = rest.sum by omega] at h2
      rw [byteArray_toList_extract, show pc + k + rest.sum - (pc + k) = rest.sum by omega]
      exact h2
    have hdec : ∀ tail : List UInt8,
        XedKrakenDecodeRel ((bytes.extract pc (pc + k)).data.toList ++ tail) k
          (.regular .W64 .W64 (.nop k)) (baseAddr + Int64.ofNat pc) labels := by
      intro tail
      have hnb : encodeNonBranchPacket (fun _ _ => .error "nop")
          (.regular .W64 .W64 (.nop k)) = .ok pkt := by
        unfold encodeNonBranchPacket; exact hpkt
      have hd := encodeNonBranchPacket_sound (pc := baseAddr + Int64.ofNat pc) (labels := labels)
        tail hnb (fun _ _ hr => nomatch hr)
      rw [hbytesEq, hkLen] at hd
      rwa [hext1]
    exact ⟨hk1, hk9, by omega, hdec,
      nopPad_sound_of_slice bytes baseAddr labels rest (pc + k)
        (fun j hj => hks j (List.mem_cons_of_mem _ hj)) (by omega) hext2⟩

private theorem encodeNop_length_eq (pad : Nat) (hle : pad ≤ 31) :
    (encodeNop pad).length = pad := by
  have hlen : ∀ (ks : List Nat), (∀ k ∈ ks, 1 ≤ k ∧ k ≤ 9) →
      (ks.flatMap encodeNopOne).length = ks.sum := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons k rest ih =>
      intro hks
      have ⟨hk1, hk9⟩ := hks k List.mem_cons_self
      obtain ⟨_, _, _, hkLen⟩ := encodeNopOne_eq_packet hk1 hk9
      simp only [List.flatMap_cons, List.length_append, hkLen, List.sum_cons]
      rw [ih (fun j hj => hks j (List.mem_cons_of_mem _ hj))]
  simp only [encodeNop, hle, ↓reduceIte]
  rw [hlen _ (splitNopPad_bounds pad), splitNopPad_sum pad]

private theorem isRelBranchInstr_inl_elim {ins : Instr} {isJcc : Bool} {cc : CondCode}
    {sym : String} (h : isRelBranchInstr ins = some (isJcc, cc, .ok (.inl sym))) :
    sym.isEmpty = false ∧
    ((isJcc = true ∧ ins = .regular .W64 .W64 (.jcc cc sym)) ∨
     (isJcc = false ∧ ∃ disp, extractRelLabel? disp = some sym ∧
       ins = .regular .W64 .W64 (.jmp (.rel disp)))) := by
  cases ins with | avx _ _ _ => cases h | regular aw w op =>
  cases aw with | W8 | W16 | W32 => cases h | W64 =>
  cases w with | W8 | W16 | W32 => cases h | W64 =>
  cases op with
  | jcc cc0 l0 =>
    unfold isRelBranchInstr at h
    by_cases hem : l0.isEmpty = true
    · simp [hem] at h
    · simp only [hem, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
        Except.ok.injEq, Sum.inl.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Bool.eq_false_iff.mpr hem, Or.inl ⟨rfl, rfl⟩⟩
  | jmp tgt =>
    cases tgt with | reg _ | mem _ => cases h | rel c =>
    unfold isRelBranchInstr at h; dsimp only at h
    cases hel : extractRelLabel? c with
    | none =>
      rw [hel] at h; dsimp only at h
      cases hev : evalConstInt c <;> (rw [hev] at h; simp [Except.map] at h)
    | some l0 =>
      rw [hel] at h; dsimp only at h
      by_cases hem : l0.isEmpty = true
      · simp [hem] at h
      · simp only [hem, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
          Except.ok.injEq, Sum.inl.injEq] at h
        rcases h with ⟨rfl, _, rfl⟩; exact ⟨Bool.eq_false_iff.mpr hem, Or.inr ⟨rfl, c, hel, rfl⟩⟩
  | _ => cases h

private theorem isRelCallInstr_inl_elim {ins : Instr} {sym : String}
    (h : isRelCallInstr ins = some (.ok (.inl sym))) :
    sym.isEmpty = false ∧
    ∃ disp, extractRelLabel? disp = some sym ∧ ins = .regular .W64 .W64 (.call (.rel disp)) := by
  cases ins with | avx _ _ _ => cases h | regular aw w op =>
  cases aw with | W8 | W16 | W32 => cases h | W64 =>
  cases w with | W8 | W16 | W32 => cases h | W64 =>
  cases op with
  | call tgt =>
    cases tgt with | reg _ | mem _ => cases h | rel c =>
    unfold isRelCallInstr at h; dsimp only at h
    cases hel : extractRelLabel? c with
    | none =>
      rw [hel] at h; dsimp only at h
      cases hev : evalConstInt c <;> (rw [hev] at h; simp [Except.map] at h)
    | some l0 =>
      rw [hel] at h; dsimp only at h
      by_cases hem : l0.isEmpty = true
      · simp [hem] at h
      · simp only [hem, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Except.ok.injEq,
          Sum.inl.injEq] at h
        subst h; exact ⟨Bool.eq_false_iff.mpr hem, c, hel, rfl⟩
  | _ => cases h

private theorem int64_pc_add_delta_local (baseAddr : Int64) (curPc sz tpc : Nat) (d32 : BitVec 32)
    (hse : d32.signExtend 64 = BitVec.ofInt 64 ((tpc : Int) - ((curPc + sz : Nat) : Int))) :
    baseAddr + Int64.ofNat curPc + Int64.ofNat sz + Int64.ofBitVec (d32.signExtend 64) =
      baseAddr + Int64.ofNat tpc := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_add, Int64.toBitVec_add, Int64.toBitVec_add,
    Int64.toBitVec_ofBitVec, hse, Int64.toBitVec_ofNat', Int64.toBitVec_ofNat',
    Int64.toBitVec_ofNat']
  have hsub : BitVec.ofInt 64 ((tpc : Int) - ((curPc + sz : Nat) : Int)) =
      BitVec.ofNat 64 tpc - BitVec.ofNat 64 (curPc + sz) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hsub, BitVec.ofNat_add]
  bv_omega

private theorem int64_pc_add_sz_eq_off_sub_addend (baseAddr : Int64) (pc sz tlen : Nat)
    (h4t : 4 + tlen ≤ sz) :
    baseAddr + Int64.ofNat pc + Int64.ofNat sz =
      baseAddr + Int64.ofNat (pc + (sz - 4 - tlen)) - Int64.ofInt (-((4 + tlen : Nat) : Int)) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub, Int64.toBitVec_ofNat', Int64.toBitVec_ofInt]
  have hneg : BitVec.ofInt 64 (-((4 + tlen : Nat) : Int)) = -(BitVec.ofNat 64 (4 + tlen)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega
  rw [hneg, BitVec.sub_neg, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, show pc + (sz - 4 - tlen) + (4 + tlen) = pc + sz by omega]

private theorem checkSignedBits_32_toInt (name : String) (d32 : BitVec 32) :
    checkSignedBits name 32 d32.toInt = .ok d32 := by
  unfold checkSignedBits; dsimp only
  have hlo : -(2147483648 : Int) ≤ d32.toInt := by have := d32.le_toInt; simpa using this
  have hhi : d32.toInt < 2147483648 := by have := d32.toInt_lt; simpa using this
  have h1 : (-(Int.ofNat (1 <<< (32 - 1))) : Int) = -2147483648 := by decide
  have h2 : (Int.ofNat ((1 <<< (32 - 1)) - 1) : Int) = 2147483647 := by decide
  rw [h1, h2]
  have hcond : (d32.toInt < -2147483648 || d32.toInt > 2147483647) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond, ite_eq_right Bool.false_ne_true]
  exact congrArg Except.ok (BitVec.ofInt_toInt (x := d32))

private theorem bitVec_ofInt_64_toInt_32 (d32 : BitVec 32) :
    BitVec.ofInt 64 d32.toInt = d32.signExtend 64 := by
  apply BitVec.toInt_inj.mp
  have hlo : -(2 ^ 31 : Int) ≤ d32.toInt := by have := d32.le_toInt; simpa using this
  have hhi : d32.toInt < 2 ^ 31 := by have := d32.toInt_lt; simpa using this
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  have hmod : d32.toInt.bmod (2 ^ 64) = d32.toInt := Int.bmod_eq_of_le (by omega) (by omega)
  exact hmod

private def resRipConstFor (sym : String) (d32 : BitVec 32) :
    Nat → ConstExpr → Except String (BitVec 32) := fun _ disp =>
  if extractRelLabel? disp == some sym then .ok d32
  else .error "ElfLower: RIP-relative target mismatch"

private def patchMemAddr (d32 : BitVec 32) : MemAddr → MemAddr
  | .ripRel _ => .ripRel d32 | ma => ma
private def patchRm (d32 : BitVec 32) : Rm → Rm
  | .reg r => .reg r | .mem ma => .mem (patchMemAddr d32 ma)
private def patchPktRipRel (d32 : BitVec 32) (pkt : EncPacket) : EncPacket :=
  { pkt with modrm? := pkt.modrm?.map fun (r3, rm) => (r3, patchRm d32 rm) }
private theorem addrRexXB_patchMemAddr (d32 : BitVec 32) (ma : MemAddr) :
    addrRexXB (patchMemAddr d32 ma) = addrRexXB ma := by cases ma <;> rfl
private theorem rmRexXB_patchRm (d32 : BitVec 32) (rm : Rm) :
    rmRexXB (patchRm d32 rm) = rmRexXB rm := by
  cases rm with | reg _ => rfl | mem ma => exact addrRexXB_patchMemAddr d32 ma
private theorem rmNeed8_patchRm (d32 : BitVec 32) (w : Width) (rm : Rm) :
    rmNeed8 w (patchRm d32 rm) = rmNeed8 w rm := by cases rm <;> rfl
private theorem mkLegacySpine_patchRm (d32 : BitVec 32) (w : Width) (hF3 rBit : Bool) (rm : Rm)
    (e8 : Bool := false) :
    mkLegacySpine w hF3 rBit (patchRm d32 rm) e8 = mkLegacySpine w hF3 rBit rm e8 := by
  simp only [mkLegacySpine, rmRexXB_patchRm, rmNeed8_patchRm]
private theorem mkLegacySpine_patchMem (d32 : BitVec 32) (w : Width) (hF3 rBit : Bool)
    (ma : MemAddr) (e8 : Bool := false) :
    mkLegacySpine w hF3 rBit (.mem (patchMemAddr d32 ma)) e8 =
      mkLegacySpine w hF3 rBit (.mem ma) e8 :=
  mkLegacySpine_patchRm d32 w hF3 rBit (.mem ma) e8
private theorem patchRm_mem (d32 : BitVec 32) (ma : MemAddr) :
    patchRm d32 (.mem ma) = .mem (patchMemAddr d32 ma) := rfl

private def resolveMemAddrWith (rDisp : Reg64 → ConstExpr → Except String Disp)
    (resRip : Nat → ConstExpr → Except String (BitVec 32)) (insLen : Nat)
    (a : AddrExpr) : Except String MemAddr := do
  match a.base, a.idx with
  | none, none => .error "pure absolute memory address [disp] not supported"
  | some .rip, some _ => .error "RIP-relative address cannot have index"
  | some .rip, none => .ok (.ripRel (← resRip insLen a.disp))
  | some (.reg rb), none => .ok (.baseDisp rb (← rDisp rb a.disp))
  | some (.reg rb), some ⟨ri, sc⟩ =>
    if ri == .rsp then .error "%rsp cannot be a SIB index"
    .ok (.sib rb ri sc (← rDisp rb a.disp))
  | none, some ⟨ri, sc⟩ =>
    if ri == .rsp then .error "%rsp cannot be a SIB index"
    let v ← evalConstInt a.disp
    .ok (.idxOnly ri sc (← checkSignedBits "idxOnly disp32" 32 v))

private theorem resolveMemAddrWith_patchRipRel {sym : String} {d32 : BitVec 32} {insLen : Nat}
    {a : AddrExpr} {ma : MemAddr} {rDisp : Reg64 → ConstExpr → Except String Disp}
    (h : resolveMemAddrWith rDisp (resRipZeroFor sym) insLen a = .ok ma) :
    resolveMemAddrWith rDisp (resRipConstFor sym d32) insLen a = .ok (patchMemAddr d32 ma) := by
  unfold resolveMemAddrWith at h ⊢
  cases hb : a.base <;> cases hi : a.idx <;> simp only [hb, hi] at h ⊢
  · cases h
  · rename_i idx; rcases idx with ⟨ri, sc⟩; dsimp only [bind, Except.bind] at h ⊢
    cases hrsp : (ri == Reg64.rsp) <;> simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · cases hev : evalConstInt a.disp <;> simp only [hev] at h ⊢
      · cases h
      · cases hc : checkSignedBits "idxOnly disp32" 32 _ <;> simp only [hc] at h ⊢ <;>
          (cases h; try rfl)
    · cases h
  · rename_i b; cases b with
    | rip =>
      dsimp only [bind, Except.bind] at h ⊢; unfold resRipZeroFor at h; unfold resRipConstFor
      by_cases hc : (extractRelLabel? a.disp == some sym) = true
      · simp only [hc, ↓reduceIte] at h ⊢; cases h; rfl
      · simp [hc] at h
    | reg rb =>
      dsimp only [bind, Except.bind] at h ⊢
      cases hd : rDisp rb a.disp <;> simp only [hd] at h ⊢ <;> (cases h; try rfl)
  · rename_i b idx; rcases idx with ⟨ri, sc⟩; cases b with
    | rip => cases h
    | reg rb =>
      dsimp only [bind, Except.bind] at h ⊢
      cases hrsp : (ri == Reg64.rsp) <;> simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · cases hd : rDisp rb a.disp <;> simp only [hd] at h ⊢ <;> (cases h; try rfl)
      · cases h

private theorem resolveMemAddr_patchRipRel {sym : String} {d32 : BitVec 32} {insLen : Nat}
    {a : AddrExpr} {ma : MemAddr} (h : resolveMemAddr (resRipZeroFor sym) insLen a = .ok ma) :
    resolveMemAddr (resRipConstFor sym d32) insLen a = .ok (patchMemAddr d32 ma) :=
  resolveMemAddrWith_patchRipRel (rDisp := resolveDisp) h

private theorem resolveMemAddrScaled_patchRipRel {scale : Nat} {sym : String} {d32 : BitVec 32}
    {insLen : Nat} {a : AddrExpr} {ma : MemAddr}
    (h : resolveMemAddrScaled scale (resRipZeroFor sym) insLen a = .ok ma) :
    resolveMemAddrScaled scale (resRipConstFor sym d32) insLen a = .ok (patchMemAddr d32 ma) :=
  resolveMemAddrWith_patchRipRel (rDisp := resolveDispScaled scale) h

private theorem resolveRm_patchRipRel {sym : String} {d32 : BitVec 32} {insLen : Nat}
    {w : Width} {rm : RegOrMem w} {pRm : Rm}
    (h : resolveRm (resRipZeroFor sym) insLen rm = .ok pRm) :
    resolveRm (resRipConstFor sym d32) insLen rm = .ok (patchRm d32 pRm) := by
  cases rm with
  | reg r =>
    unfold resolveRm at h ⊢; dsimp only [bind, Except.bind] at h ⊢
    cases hr : resolveReg64 r <;> simp only [hr] at h ⊢ <;> (cases h; try rfl)
  | mem a =>
    unfold resolveRm at h ⊢; dsimp only [bind, Except.bind] at h ⊢
    cases hm : resolveMemAddr (resRipZeroFor sym) insLen a with
    | error _ => rw [hm] at h; cases h
    | ok _ => rw [hm] at h; cases h; rw [resolveMemAddr_patchRipRel hm]; rfl

private theorem pmRip
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {sym : String} {d32 : BitVec 32} {pkt : EncPacket}
    (hmk : ∀ p, mk (resRipZeroFor sym) = .ok p →
      mk (resRipConstFor sym d32) = .ok (patchPktRipRel d32 p))
    (h : withRipEst mk (resRipZeroFor sym) = .ok pkt) :
    withRipEst mk (resRipConstFor sym d32) = .ok (patchPktRipRel d32 pkt) := by
  unfold withRipEst at h ⊢; dsimp only [bind, Except.bind] at h ⊢
  cases h0 : mk (fun _ _ => .ok 0#32) with
  | error _ => rw [h0] at h; cases h
  | ok _ => rw [h0] at h; exact hmk pkt h

private theorem pmRipMap {α : Type} {sym : String} {d32 : BitVec 32}
    {res : (Nat → ConstExpr → Except String (BitVec 32)) → Except String α}
    {pf : α → α} {mk : α → EncPacket} {pkt : EncPacket}
    (hres : ∀ x, res (resRipZeroFor sym) = .ok x → res (resRipConstFor sym d32) = .ok (pf x))
    (hmk : ∀ x, mk (pf x) = patchPktRipRel d32 (mk x))
    (h : withRipEst (fun rr => do let x ← res rr; .ok (mk x)) (resRipZeroFor sym) = .ok pkt) :
    withRipEst (fun rr => do let x ← res rr; .ok (mk x)) (resRipConstFor sym d32) =
      .ok (patchPktRipRel d32 pkt) := by
  refine pmRip (fun p hp => ?_) h; dsimp only [bind, Except.bind] at hp ⊢
  cases hr : res (resRipZeroFor sym) with
  | error _ => rw [hr] at hp; cases hp
  | ok x =>
    rw [hr] at hp; cases hp; rw [hres x hr]; dsimp only; exact congrArg Except.ok (hmk x)

private theorem pmMem {sym : String} {d32 : BitVec 32} {a : AddrExpr} {ic : String}
    {sp : MemAddr → Spine} {ops : List UInt8} {r3 : BitVec 3} {im : Imm} {pkt : EncPacket}
    (hsp : ∀ ma, sp (patchMemAddr d32 ma) = sp ma := by
      intro ma; simp [addrRexXB_patchMemAddr, mkLegacySpine, rmRexXB, rmNeed8])
    (h : withRipEst (fun rr => resolveMemAddr rr 0 a >>= fun ma =>
      .ok { iclass := ic, spine := sp ma, opcodes := ops, modrm? := some (r3, .mem ma), imm := im })
      (resRipZeroFor sym) = .ok pkt) :
    withRipEst (fun rr => resolveMemAddr rr 0 a >>= fun ma =>
      .ok { iclass := ic, spine := sp ma, opcodes := ops, modrm? := some (r3, .mem ma), imm := im })
      (resRipConstFor sym d32) = .ok (patchPktRipRel d32 pkt) :=
  pmRipMap (fun _ hm => resolveMemAddr_patchRipRel hm)
    (fun ma => by simp [patchPktRipRel, patchRm, hsp ma]) h

private theorem pmMemS {scale : Nat} {sym : String} {d32 : BitVec 32} {a : AddrExpr} {ic : String}
    {sp : MemAddr → Spine} {ops : List UInt8} {r3 : BitVec 3} {im : Imm} {pkt : EncPacket}
    (hsp : ∀ ma, sp (patchMemAddr d32 ma) = sp ma := by intro ma; simp [addrRexXB_patchMemAddr])
    (h : withRipEst (fun rr => resolveMemAddrScaled scale rr 0 a >>= fun ma =>
      .ok { iclass := ic, spine := sp ma, opcodes := ops, modrm? := some (r3, .mem ma), imm := im })
      (resRipZeroFor sym) = .ok pkt) :
    withRipEst (fun rr => resolveMemAddrScaled scale rr 0 a >>= fun ma =>
      .ok { iclass := ic, spine := sp ma, opcodes := ops, modrm? := some (r3, .mem ma), imm := im })
      (resRipConstFor sym d32) = .ok (patchPktRipRel d32 pkt) :=
  pmRipMap (fun _ hm => resolveMemAddrScaled_patchRipRel hm)
    (fun ma => by simp [patchPktRipRel, patchRm, hsp ma]) h

private theorem pmRm {sym : String} {d32 : BitVec 32} {w : Width} {s : RegOrMem w} {ic : String}
    {sp : Rm → Spine} {ops : List UInt8} {r3 : BitVec 3} {im : Imm} {pkt : EncPacket}
    (hsp : ∀ rm, sp (patchRm d32 rm) = sp rm := by
      intro rm; simp [mkLegacySpine_patchRm, rmRexXB_patchRm, rmNeed8_patchRm])
    (h : withRipEst (fun rr => resolveRm rr 0 s >>= fun srm =>
      .ok { iclass := ic, spine := sp srm, opcodes := ops, modrm? := some (r3, srm), imm := im })
      (resRipZeroFor sym) = .ok pkt) :
    withRipEst (fun rr => resolveRm rr 0 s >>= fun srm =>
      .ok { iclass := ic, spine := sp srm, opcodes := ops, modrm? := some (r3, srm), imm := im })
      (resRipConstFor sym d32) = .ok (patchPktRipRel d32 pkt) :=
  pmRipMap (fun _ hm => resolveRm_patchRipRel hm) (fun rm => by simp [patchPktRipRel, hsp rm]) h

local macro "esimp " r:ident " at " h:ident : tactic =>
  `(tactic| simp [$r:ident, bind, Except.bind, MonadExcept.throw, throwThe,
    MonadExceptOf.throw] at $h:ident ⊢)
local macro "ec " t:term " at " h:ident : tactic =>
  `(tactic| (cases hx : $t <;> esimp hx at $h:ident))
local macro "exmm " t:term " at " h:ident : tactic =>
  `(tactic| (ec xmmToReg64? $t at $h:ident; cases $h:ident; rfl))
local macro "eavx " t:term " at " h:ident : tactic =>
  `(tactic| (ec avxRegToReg64? $t at $h:ident; cases $h:ident; rfl))
local macro "ereg " t:term " at " h:ident : tactic =>
  `(tactic| (ec resolveReg64 $t at $h:ident; cases $h:ident; rfl))
local macro "pm_simp" : tactic =>
  `(tactic| simp [patchPktRipRel, mkLegacySpine_patchRm, mkLegacySpine_patchMem, patchRm_mem])
local macro "epm_mem " sym:ident "," ma:ident " at " h:ident : tactic =>
  `(tactic| (
    cases hm : resolveMemAddr (resRipZeroFor $sym) 0 $ma
    · rw [hm] at $h:ident; cases $h:ident
    rw [hm] at $h:ident; cases $h:ident; rw [resolveMemAddr_patchRipRel hm]; dsimp only))
local macro "epm_rm " sym:ident "," d:ident " at " h:ident : tactic =>
  `(tactic| (
    cases hd : resolveRm (resRipZeroFor $sym) 0 $d
    · rw [hd] at $h:ident; cases $h:ident
    rw [hd] at $h:ident; rw [resolveRm_patchRipRel hd]; dsimp only at $h:ident ⊢))

private theorem encodeAvxPacket_patchRipRel (sym : String) (d32 : BitVec 32)
    (aw : AvxWidth) (op : AvxOperation aw) (pkt : EncPacket)
    (h : encodeAvxPacket (resRipZeroFor sym) aw op = .ok pkt) :
    encodeAvxPacket (resRipConstFor sym d32) aw op = .ok (patchPktRipRel d32 pkt) := by
  have hSseMove : ∀ ic h66 hF3 opL opS (d s : AvxRegOrMem .W128),
      encodeSseMove ic h66 hF3 opL opS (resRipZeroFor sym) d s = .ok pkt →
      encodeSseMove ic h66 hF3 opL opS (resRipConstFor sym d32) d s =
        .ok (patchPktRipRel d32 pkt) := by
    intro ic h66 hF3 opL opS d s hm; unfold encodeSseMove at hm ⊢
    match d, s with
    | .avx (.xmm rd), .avx (.xmm rs) => ec xmmToReg64? rd at hm; exmm rs at hm
    | .avx (.xmm rd), .mem _ => ec xmmToReg64? rd at hm; exact pmMem (h := hm)
    | .mem _, .avx (.xmm rs) => ec xmmToReg64? rs at hm; exact pmMem (h := hm)
    | .mem _, .mem _ => cases hm
  have hSseBin : ∀ ic h66 ops imm? (d s : AvxRegOrMem .W128),
      encodeSseBinOp ic h66 ops imm? (resRipZeroFor sym) d s = .ok pkt →
      encodeSseBinOp ic h66 ops imm? (resRipConstFor sym d32) d s =
        .ok (patchPktRipRel d32 pkt) := by
    intro ic h66 ops imm? d s hm; unfold encodeSseBinOp at hm ⊢
    match d with
    | .mem _ => cases hm
    | .avx (.xmm rd) =>
      ec xmmToReg64? rd at hm
      cases imm? with
      | none =>
        dsimp only [bind, Except.bind] at hm ⊢
        match s with | .avx (.xmm rs) => exmm rs at hm | .mem _ => exact pmMem (h := hm)
      | some c =>
        dsimp only [bind, Except.bind] at hm ⊢; ec resolveImm8Const ic c at hm
        match s with | .avx (.xmm rs) => exmm rs at hm | .mem _ => exact pmMem (h := hm)
  have hVexMove : ∀ ic pp opL opS (w0 : AvxWidth) (d s : AvxRegOrMem w0),
      encodeVexMove ic pp opL opS w0 (resRipZeroFor sym) d s = .ok pkt →
      encodeVexMove ic pp opL opS w0 (resRipConstFor sym d32) d s =
        .ok (patchPktRipRel d32 pkt) := by
    intro ic pp opL opS w0 d s hm; unfold encodeVexMove at hm ⊢
    ec (w0 != .W128 && w0 != .W256) at hm
    match d, s with
    | .avx rd, .avx rs => ec avxRegToReg64? rd at hm; eavx rs at hm
    | .avx rd, .mem _ => ec avxRegToReg64? rd at hm; exact pmMem (h := hm)
    | .mem _, .avx rs => ec avxRegToReg64? rs at hm; exact pmMem (h := hm)
    | .mem _, .mem _ => cases hm
  have hVexGpr : ∀ isOut n rx (rm : RegOrMem n),
      encodeVexGprXfer isOut n (resRipZeroFor sym) rx rm = .ok pkt →
      encodeVexGprXfer isOut n (resRipConstFor sym d32) rx rm = .ok (patchPktRipRel d32 pkt) := by
    intro isOut n rx rm hm; unfold encodeVexGprXfer at hm ⊢
    ec (n != .W32 && n != .W64) at hm; ec xmmToReg64? rx at hm
    match rm with | .reg r => ereg r at hm | .mem _ => exact pmMem (h := hm)
  have hVpaddd : ∀ (w0 : AvxWidth) (d s1 s2 : AvxRegOrMem w0),
      encodeVpaddd w0 (resRipZeroFor sym) d s1 s2 = .ok pkt →
      encodeVpaddd w0 (resRipConstFor sym d32) d s1 s2 = .ok (patchPktRipRel d32 pkt) := by
    intro w0 d s1 s2 hm; unfold encodeVpaddd at hm ⊢
    ec (w0 != .W128 && w0 != .W256) at hm
    match d, s1 with
    | .mem _, _ | .avx _, .mem _ => cases hm
    | .avx rd, .avx r1 =>
      ec avxRegToReg64? rd at hm; ec avxRegToReg64? r1 at hm
      match s2 with | .avx r2 => eavx r2 at hm | .mem _ => exact pmMem (h := hm)
  have hVexPd3 : ∀ ic m w opc (w0 : AvxWidth) (rd r1 : AvxReg w0) (s2 : AvxRegOrMem w0),
      encodeVexPd3 ic m w opc w0 (resRipZeroFor sym) rd r1 s2 = .ok pkt →
      encodeVexPd3 ic m w opc w0 (resRipConstFor sym d32) rd r1 s2 =
        .ok (patchPktRipRel d32 pkt) := by
    intro ic m w opc w0 rd r1 s2 hm; unfold encodeVexPd3 at hm ⊢
    ec (w0 != .W128 && w0 != .W256) at hm
    ec avxRegToReg64? rd at hm; ec avxRegToReg64? r1 at hm
    match s2 with | .avx r2 => eavx r2 at hm | .mem _ => exact pmMem (h := hm)
  have hVexShiftQ : ∀ ic ext (w0 : AvxWidth) (rd rs : AvxReg w0) imm,
      encodeVexShiftQ ic ext w0 rd rs imm = .ok pkt →
      encodeVexShiftQ ic ext w0 rd rs imm = .ok (patchPktRipRel d32 pkt) := by
    intro ic ext w0 rd rs imm hm; unfold encodeVexShiftQ at hm ⊢
    ec (w0 != .W128 && w0 != .W256) at hm
    ec avxRegToReg64? rd at hm; ec avxRegToReg64? rs at hm
    ec resolveImm8Const ic imm at hm; cases hm; rfl
  have hVpsrld : ∀ (w0 : AvxWidth) (d s : AvxRegOrMem w0) imm,
      encodeVpsrld w0 d s imm = .ok pkt →
      encodeVpsrld w0 d s imm = .ok (patchPktRipRel d32 pkt) := by
    intro w0 d s imm hm; unfold encodeVpsrld at hm ⊢
    ec (w0 != .W128 && w0 != .W256) at hm
    match d, s with
    | .mem _, _ | .avx _, .mem _ => cases hm
    | .avx rd, .avx rs =>
      ec avxRegToReg64? rd at hm; ec avxRegToReg64? rs at hm
      ec resolveImm8Const "vpsrld" imm at hm; cases hm; rfl
  cases aw with
  | W512 =>
    cases op with
    | vmovdqu32 d s | vmovupd d s =>
      unfold encodeAvxPacket encodeEvexMove at h ⊢
      match d, s with
      | .avx (.zmm rd), .avx (.zmm rs) => ec xmmToReg64? rd at h; exmm rs at h
      | .avx (.zmm rd), .mem _ => ec xmmToReg64? rd at h; exact pmMemS (h := h)
      | .mem _, .avx (.zmm rs) => ec xmmToReg64? rs at h; exact pmMemS (h := h)
      | .mem _, .mem _ => cases h
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vpandq rd r1 s2 | vpxorq rd r1 s2 =>
      cases rd with | zmm rd => cases r1 with | zmm r1 =>
      unfold encodeAvxPacket encodeEvexPd3 at h ⊢
      ec xmmToReg64? rd at h; ec xmmToReg64? r1 at h
      match s2 with | .avx (.zmm r2) => exmm r2 at h | .mem _ => exact pmMemS (h := h)
    | vpternlogd d s2 s3 imm =>
      unfold encodeAvxPacket encodeEvexTernlogD at h ⊢
      cases d with | mem _ => cases h | avx rd => cases rd with | zmm rd =>
      cases s2 with | mem _ => cases h | avx r2 => cases r2 with | zmm r2 =>
      ec xmmToReg64? rd at h; ec xmmToReg64? r2 at h; ec resolveImm8Const "vpternlogd" imm at h
      match s3 with | .avx (.zmm r3) => exmm r3 at h | .mem _ => exact pmMemS (h := h)
    | vpsrlq rd rs imm | vpsllq rd rs imm =>
      cases rd with | zmm rd => cases rs with | zmm rs =>
      unfold encodeAvxPacket encodeEvexShiftQ at h ⊢
      ec xmmToReg64? rd at h; ec xmmToReg64? rs at h; ec resolveImm8Const _ imm at h; cases h; rfl
    | vbroadcastsd rd s =>
      cases rd with | zmm rd =>
      unfold encodeAvxPacket encodeEvexBroadcastSd at h ⊢; ec xmmToReg64? rd at h
      match s with | .avx (.xmm rs) => exmm rs at h | .mem _ => exact pmMemS (h := h)
    | vinsertf64x4 rd r1 s2 imm =>
      cases rd with | zmm rd => cases r1 with | zmm r1 =>
      unfold encodeAvxPacket encodeEvexInsert64x4 at h ⊢
      ec xmmToReg64? rd at h; ec xmmToReg64? r1 at h; ec resolveImm8Const "vinsertf64x4" imm at h
      match s2 with | .avx (.ymm rs) => exmm rs at h | .mem _ => exact pmMemS (h := h)
    | vextractf64x4 d rs imm =>
      cases rs with | zmm rs =>
      unfold encodeAvxPacket encodeEvexExtract64x4 at h ⊢
      ec xmmToReg64? rs at h; ec resolveImm8Const "vextractf64x4" imm at h
      match d with | .avx (.ymm rd) => exmm rd at h | .mem _ => exact pmMemS (h := h)
    | _ => cases h
  | W256 =>
    cases op with
    | vmovups d s | vmovdqu d s =>
      unfold encodeAvxPacket at h ⊢; exact hVexMove _ _ _ _ .W256 d s h
    | vpaddd d s1 s2 => unfold encodeAvxPacket at h ⊢; exact hVpaddd .W256 d s1 s2 h
    | vpsrld d s imm => unfold encodeAvxPacket at h ⊢; exact hVpsrld .W256 d s imm h
    | vpand rd r1 s2 | vpxor rd r1 s2 | vpcmpeqd rd r1 s2 | vaddpd rd r1 s2 | vsubpd rd r1 s2
    | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2 | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      unfold encodeAvxPacket at h ⊢; exact hVexPd3 _ _ _ _ .W256 rd r1 s2 h
    | vpsrlq rd rs imm | vpsllq rd rs imm =>
      unfold encodeAvxPacket at h ⊢; exact hVexShiftQ _ _ .W256 rd rs imm h
    | vbroadcastsd rd s =>
      cases rd with | ymm rd =>
      unfold encodeAvxPacket encodeVbroadcastsd at h ⊢; ec xmmToReg64? rd at h
      match s with | .avx (.xmm rs) => exmm rs at h | .mem _ => exact pmMem (h := h)
    | vcvtps2pd rd s =>
      cases rd with | ymm rd =>
      unfold encodeAvxPacket encodeVcvtps2pd at h ⊢; ec xmmToReg64? rd at h
      match s with | .avx (.xmm rs) => exmm rs at h | .mem _ => exact pmMem (h := h)
    | vinsertf128 rd r1 s2 imm =>
      cases rd with | ymm rd => cases r1 with | ymm r1 =>
      unfold encodeAvxPacket encodeVinsertf128 at h ⊢
      ec xmmToReg64? rd at h; ec xmmToReg64? r1 at h; ec resolveImm8Const "vinsertf128" imm at h
      match s2 with | .avx (.xmm rs) => exmm rs at h | .mem _ => exact pmMem (h := h)
    | vextractf128 d rs imm =>
      cases rs with | ymm rs =>
      unfold encodeAvxPacket encodeVextractf128 at h ⊢
      ec xmmToReg64? rs at h; ec resolveImm8Const "vextractf128" imm at h
      match d with | .avx (.xmm rd) => exmm rd at h | .mem _ => exact pmMem (h := h)
    | _ => cases h
  | W128 =>
    cases op with
    | movups d s =>
      unfold encodeAvxPacket encodeMovups at h ⊢
      match d, s with
      | .avx (.xmm rd), .avx (.xmm rs) => ec xmmToReg64? rd at h; exmm rs at h
      | .avx (.xmm rd), .mem _ => ec xmmToReg64? rd at h; exact pmMem (h := h)
      | .mem _, .avx (.xmm rs) => ec xmmToReg64? rs at h; exact pmMem (h := h)
      | .mem _, .mem _ => cases h
    | movaps d s | movdqu d s | movdqa d s =>
      unfold encodeAvxPacket at h ⊢; exact hSseMove _ _ _ _ _ d s h
    | addps d s | subps d s | paddd d s | pshufb d s | sha256rnds2 d s | sha256msg1 d s
    | sha256msg2 d s | pshufd d s _ | palignr d s _ | pblendw d s _ =>
      unfold encodeAvxPacket at h ⊢; exact hSseBin _ _ _ _ d s h
    | vmovIn n rd s =>
      cases rd with | xmm rx => unfold encodeAvxPacket at h ⊢; exact hVexGpr false n rx s h
    | vmovOut n d rs =>
      cases rs with | xmm rx => unfold encodeAvxPacket at h ⊢; exact hVexGpr true n rx d h
    | vmovq rd rs =>
      cases rd with | xmm rd => cases rs with | xmm rs =>
      unfold encodeAvxPacket at h ⊢; ec xmmToReg64? rd at h; exmm rs at h
    | vzeroupper => cases h; rfl
    | vmovups d s | vmovdqu d s =>
      unfold encodeAvxPacket at h ⊢; exact hVexMove _ _ _ _ .W128 d s h
    | vpaddd d s1 s2 => unfold encodeAvxPacket at h ⊢; exact hVpaddd .W128 d s1 s2 h
    | vpsrld d s imm => unfold encodeAvxPacket at h ⊢; exact hVpsrld .W128 d s imm h
    | vaddsd rd r1 s2 | vsubsd rd r1 s2 | vmulsd rd r1 s2 | vdivsd rd r1 s2
    | vsqrtsd rd r1 s2 | vfmadd231sd rd r1 s2 =>
      cases rd with | xmm rd => cases r1 with | xmm r1 =>
      unfold encodeAvxPacket encodeVexScalar3 at h ⊢
      ec xmmToReg64? rd at h; ec xmmToReg64? r1 at h
      match s2 with | .avx (.xmm r2) => exmm r2 at h | .mem _ => exact pmMem (h := h)
    | vucomisd r1 s2 =>
      cases r1 with | xmm r1 =>
      unfold encodeAvxPacket encodeVucomisd at h ⊢; ec xmmToReg64? r1 at h
      match s2 with | .avx (.xmm r2) => exmm r2 at h | .mem _ => exact pmMem (h := h)
    | vcvtsi2sd n rd r1 s2 =>
      cases rd with | xmm rd => cases r1 with | xmm r1 =>
      unfold encodeAvxPacket encodeVcvtsi2sd at h ⊢
      ec (n != .W32 && n != .W64) at h; ec xmmToReg64? rd at h; ec xmmToReg64? r1 at h
      match s2 with | .reg rg => ereg rg at h | .mem _ => exact pmMem (h := h)
    | vcvttsd2si n rd s =>
      unfold encodeAvxPacket encodeVcvttsd2si at h ⊢
      ec (n != .W32 && n != .W64) at h; ec resolveReg64 rd at h
      match s with | .avx (.xmm rs) => exmm rs at h | .mem _ => exact pmMem (h := h)
    | vpand rd r1 s2 | vpxor rd r1 s2 | vpcmpeqd rd r1 s2 | vaddpd rd r1 s2 | vsubpd rd r1 s2
    | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2 | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      unfold encodeAvxPacket at h ⊢; exact hVexPd3 _ _ _ _ .W128 rd r1 s2 h
    | vpsrlq rd rs imm | vpsllq rd rs imm =>
      unfold encodeAvxPacket at h ⊢; exact hVexShiftQ _ _ .W128 rd rs imm h
    | _ => cases h

private theorem encodeNonBranchPacket_patchRipRel (sym : String) (d32 : BitVec 32)
    (ins : Instr) (pkt : EncPacket)
    (h : encodeNonBranchPacket (resRipZeroFor sym) ins = .ok pkt) :
    encodeNonBranchPacket (resRipConstFor sym d32) ins = .ok (patchPktRipRel d32 pkt) := by
  have hAlu : ∀ k w d s, encodeAluOp k w d s (resRipZeroFor sym) = .ok pkt →
      encodeAluOp k w d s (resRipConstFor sym d32) = .ok (patchPktRipRel d32 pkt) := by
    intro k w d s hp; unfold encodeAluOp at hp ⊢
    refine pmRip (fun p' hp' => ?_) hp; dsimp only [bind, Except.bind] at hp' ⊢
    epm_rm sym, d at hp'; rename_i rd _
    cases s with
    | imm c =>
      dsimp only at hp' ⊢
      cases hi : resolveImmVal w c with | error _ => rw [hi] at hp'; cases hp' | ok iv =>
      esimp hi at hp'; subst hp'; unfold aluImmPacket
      have hrax : (patchRm d32 rd == .reg .rax) = (rd == .reg .rax) := by cases rd <;> rfl
      by_cases h1 : (w == .W8) = true
      · simp only [h1, hrax, ↓reduceIte]; split <;> pm_simp
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : fitsImm8 w iv = true
        · simp only [h2, ↓reduceIte]; pm_simp
        · simp only [h2, Bool.false_eq_true, hrax, ↓reduceIte]; split <;> pm_simp
    | regOrMem rm =>
      cases rm with
      | reg sr =>
        dsimp only at hp' ⊢; ec resolveReg64 sr at hp'; subst hp'; unfold aluRegRmPacket; pm_simp
      | mem sa =>
        cases rd with | mem _ => cases hp' | reg _ =>
        dsimp only [patchRm] at hp' ⊢; epm_mem sym, sa at hp'; unfold aluMemSrcPacket; pm_simp
  cases ins with
  | avx az aw op =>
    cases az with
    | W8 | W16 | W32 => cases h
    | W64 => exact encodeAvxPacket_patchRipRel sym d32 aw op pkt h
  | regular aw w op =>
    cases aw with | W8 | W16 | W32 => cases h | W64 =>
    cases op with
    | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
      exact hAlu _ w d s h
    | not _ | neg _ | mul _ | imul1 _ | div _ | idiv _ | inc _ | dec _ =>
      unfold encodeNonBranchPacket encodeRmGrp at h ⊢; exact pmRm (h := h)
    | rol d c | ror d c | shl d c | shr d c | sar d c =>
      unfold encodeNonBranchPacket encodeShiftOp at h ⊢
      refine pmRip (fun p' hp' => ?_) h; dsimp only [bind, Except.bind] at hp' ⊢
      epm_rm sym, d at hp'
      cases c with
      | cl => cases hp'; pm_simp
      | imm8 cx =>
        dsimp only at hp' ⊢
        cases hi : resolveImm8Const "shift count" cx with
        | error _ => rw [hi] at hp'; cases hp'
        | ok v =>
          rw [hi] at hp'; dsimp only [bind, Except.bind] at hp' ⊢
          by_cases hv : (v == 1#8) = true <;>
            (simp only [hv, Bool.false_eq_true, ↓reduceIte] at hp' ⊢; cases hp'; pm_simp)
    | shld d s c | shrd d s c =>
      unfold encodeNonBranchPacket encodeDoubleShiftOp at h ⊢
      ec (w == .W8) at h; ec resolveReg64 s at h
      refine pmRip (fun p' hp' => ?_) h
      epm_rm sym, d at hp'
      cases c with
      | cl => cases hp'; pm_simp
      | imm8 cx =>
        dsimp only at hp' ⊢; ec resolveImm8Const "shift count" cx at hp'; subst hp'; pm_simp
    | shlx d _ s2 | sarx d _ s2 | shrx d _ s2 =>
      unfold encodeNonBranchPacket encodeBmi2ShiftOp at h ⊢
      ec (w != .W32 && w != .W64) at h; ec resolveReg64 d at h; ec resolveReg64 s2 at h
      exact pmRm (h := h)
    | popcnt d _ | tzcnt d _ | lzcnt d _ | cmovcc _ d _ =>
      unfold encodeNonBranchPacket at h ⊢; ec (w == .W8) at h; ec resolveReg64 d at h
      exact pmRm (h := h)
    | adcx d _ | adox d _ =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W32 && w != .W64) at h; ec resolveReg64 d at h
      exact pmRm (h := h)
    | setcc _ _ =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W8) at h; exact pmRm (h := h)
    | lea d _ =>
      unfold encodeNonBranchPacket at h ⊢; ec (w == .W8) at h; ec resolveReg64 d at h
      exact pmMem (h := h)
    | mov d s =>
      unfold encodeNonBranchPacket encodeMovOp at h ⊢
      refine pmRip (fun p' hp' => ?_) h; dsimp only [bind, Except.bind] at hp' ⊢
      cases s with
      | imm c =>
        dsimp only at hp' ⊢
        cases hev : evalConstInt c with | error _ => rw [hev] at hp'; cases hp' | ok v =>
        esimp hev at hp'
        cases d with
        | reg dr =>
          dsimp only at hp' ⊢; ec resolveReg64 dr at hp'
          by_cases h64 : (w == Width.W64) = true ∧ fitsImm32 (BitVec.ofInt 64 v) = false
          · simp only [h64, ↓reduceIte] at hp' ⊢; cases hp'; rfl
          · simp only [h64, ↓reduceIte] at hp' ⊢
            by_cases hw64 : (w == .W64) = true <;>
              (simp only [hw64, ↓reduceIte] at hp' ⊢; ec resolveImmVal w c at hp'; subst hp'; rfl)
        | mem ma =>
          dsimp only at hp' ⊢; ec resolveImmVal w c at hp'; epm_mem sym, ma at hp'; pm_simp
      | regOrMem rm =>
        cases rm with
        | reg sr =>
          dsimp only at hp' ⊢; epm_rm sym, d at hp'; ec resolveReg64 sr at hp'
          subst hp'; pm_simp
        | mem sa =>
          cases d with | mem _ => cases hp' | reg dr =>
          dsimp only at hp' ⊢; ec resolveReg64 dr at hp'; epm_mem sym, sa at hp'; pm_simp
    | movsx d _ | movzx d _ =>
      unfold encodeNonBranchPacket encodeMovsxOp encodeMovzxOp at h ⊢
      cases d with | mem _ => cases h | reg r =>
      dsimp only [bind, Except.bind] at h ⊢; ec resolveReg64 r at h
      split at h; · cases h
      next hok => rw [ite_eq_right hok]; exact pmRm (h := h)
    | test a b =>
      unfold encodeNonBranchPacket encodeTestOp at h ⊢
      refine pmRip (fun p' hp' => ?_) h; dsimp only [bind, Except.bind] at hp' ⊢
      epm_rm sym, a at hp'; rename_i ra _
      cases b with
      | imm c =>
        dsimp only at hp' ⊢; ec resolveImmVal w c at hp'
        have hrax' : (patchRm d32 ra = .reg .rax) ↔ (ra = .reg .rax) := by
          cases ra with | reg _ => rfl | mem ma => cases ma <;> simp [patchRm, patchMemAddr]
        by_cases hc : ra = .reg .rax
        · simp only [hc, ↓reduceIte] at hp' ⊢; cases hp'; rfl
        · have hnc : ¬ patchRm d32 ra = .reg .rax := fun h' => hc (hrax'.mp h')
          simp only [hc, hnc, ↓reduceIte] at hp' ⊢; cases hp'; pm_simp
      | regOrMem rm =>
        cases rm with | mem _ => cases hp' | reg sr =>
        dsimp only at hp' ⊢; ec resolveReg64 sr at hp'; subst hp'; pm_simp
    | imul b1 d s =>
      cases b1 with | some _ => cases h | none => cases d with | mem _ => cases h | reg dr =>
      unfold encodeNonBranchPacket encodeImul2Op at h ⊢
      ec (w == .W8) at h; ec resolveReg64 dr at h
      refine pmRip (fun p' hp' => ?_) h
      cases s with
      | imm c =>
        dsimp only [bind, Except.bind] at hp' ⊢
        cases hi : resolveImmVal w c with | error _ => rw [hi] at hp'; cases hp' | ok iv =>
        esimp hi at hp'
        by_cases hf : fitsImm8 w iv = true <;>
          (simp only [hf, Bool.false_eq_true, ↓reduceIte] at hp' ⊢; cases hp'; rfl)
      | regOrMem rm =>
        dsimp only [bind, Except.bind] at hp' ⊢
        epm_rm sym, rm at hp'; cases hp'; pm_simp
    | bswap d =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W32 && w != .W64) at h; ereg d at h
    | rorx d _ c =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W32 && w != .W64) at h
      ec resolveReg64 d at h; ec resolveImm8Const "rorx" c at h; exact pmRm (h := h)
    | mulx hi lo _ =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W32 && w != .W64) at h
      ec resolveReg64 hi at h; ec resolveReg64 lo at h; exact pmRm (h := h)
    | jmp tgt | call tgt =>
      cases tgt with
      | rel _ => cases h
      | reg r => unfold encodeNonBranchPacket at h ⊢; ec (w != .W64) at h; ereg r at h
      | mem _ => unfold encodeNonBranchPacket at h ⊢; ec (w != .W64) at h; exact pmMem (h := h)
    | push opd =>
      cases opd with | imm _ => cases h | regOrMem rm => cases rm with | mem _ => cases h | reg r =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W64) at h; ereg r at h
    | pop dst =>
      cases dst with | mem _ => cases h | reg r =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W64) at h; ereg r at h
    | ret => unfold encodeNonBranchPacket at h ⊢; ec (w != .W64) at h; subst h; rfl
    | prefetch hint _ =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W64) at h
      cases hint with | t0 | t1 => exact pmMem (h := h) | t2 | nta => cases h
    | nop len =>
      unfold encodeNonBranchPacket at h ⊢; ec (w != .W64) at h
      match len with | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases h; rfl | 0 | _ + 10 => cases h
    | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | nopalign _ _
    | bsr _ _ | btc _ _ | xchg _ _ => cases h

private theorem encodePacket_patchPktRipRel {pkt : EncPacket} {r3 : BitVec 3} {d0 : BitVec 32}
    (hmod : pkt.modrm? = some (r3, .mem (.ripRel d0))) (d32 : BitVec 32) :
    let sz := (encodePacket pkt).length
    let tlen := (encodeImm pkt.imm).length
    encodePacket (patchPktRipRel d32 pkt) = spliceU32LE (encodePacket pkt) (sz - 4 - tlen) d32 ∧
    (encodePacket (patchPktRipRel d32 pkt)).length = sz := by
  let pre :=
    encodeSpine pkt.spine ++ pkt.opcodes ++ srmBytes pkt ++ [rmModRMByte r3 (.mem (.ripRel d0))]
  have h1 : encodePacket pkt = pre ++ u32LE d0 ++ encodeImm pkt.imm := by
    rw [encodePacket_split]
    simp only [pre, modrmHeadBytes, modrmTailBytes, hmod, rmTailBytes]
  have h2 : encodePacket (patchPktRipRel d32 pkt) = pre ++ u32LE d32 ++ encodeImm pkt.imm := by
    rw [encodePacket_split]
    have hmod' : (patchPktRipRel d32 pkt).modrm? = some (r3, .mem (.ripRel d32)) := by
      simp [patchPktRipRel, hmod, patchRm, patchMemAddr]
    have hsrm' : srmBytes (patchPktRipRel d32 pkt) = srmBytes pkt := rfl
    have hrmEq : rmModRMByte r3 (.mem (.ripRel d32)) = rmModRMByte r3 (.mem (.ripRel d0)) := rfl
    rw [hsrm']; dsimp only [modrmHeadBytes, modrmTailBytes]; rw [hmod']; dsimp only
    rw [hrmEq]; rfl
  have hlen0 : (u32LE d0).length = 4 := rfl
  have hlen1 : (u32LE d32).length = 4 := rfl
  have hsz : (encodePacket pkt).length = pre.length + 4 + (encodeImm pkt.imm).length := by
    rw [h1, List.length_append, List.length_append, hlen0]
  have hpre : (encodePacket pkt).length - 4 - (encodeImm pkt.imm).length = pre.length := by omega
  refine ⟨?_, ?_⟩
  · rw [h2, hpre, spliceU32LE, h1, List.append_assoc pre (u32LE d0) (encodeImm pkt.imm),
      list_take_append_exact pre _ rfl, ← List.append_assoc pre (u32LE d0) (encodeImm pkt.imm),
      list_drop_append_exact (pre ++ u32LE d0) (encodeImm pkt.imm)
        (by rw [List.length_append, hlen0])]
  · rw [h2, hsz, List.length_append, List.length_append, hlen1]

private theorem lowerNonLabelItem_instr_sound {isExtSym : String → Bool}
    {labelsMap : Std.HashMap String Nat} {baseAddr : Int64} {labels : Kraken.Label → Int64}
    (hlbl : ∀ sym off, labelsMap.get? sym = some off → labels sym = baseAddr + Int64.ofNat off)
    {curPc : Nat} {ins : Instr} {it : LowerAsmItem} {near : Bool}
    {bs : List UInt8} {r? : Option ElfReloc}
    (hit : directiveToItem isExtSym (.instr ins) = .ok it)
    (hnl : lowerNonLabelItem labelsMap curPc it near = .ok (bs, r?))
    {bytes : ByteArray} (hle : curPc + bs.length ≤ bytes.size)
    (hext : (bytes.extract curPc (curPc + bs.length)).data.toList = bs) :
    X64RelocInstrSound bytes baseAddr labels curPc ins bs.length r? := by
  have hdrop_eq : ∀ off, curPc ≤ off → off + 4 ≤ curPc + bs.length →
      (bytes.data.toList.drop off).take 4 = (bs.drop (off - curPc)).take 4 := by
    intro off hlo hhi
    rw [← hext, byteArray_toList_extract, List.drop_take, List.drop_drop, List.take_take]
    have h1 : curPc + (off - curPc) = off := by omega
    have h2 : min 4 (curPc + bs.length - curPc - (off - curPc)) = 4 := by omega
    rw [h1, h2]
  unfold directiveToItem at hit; dsimp only at hit
  cases hbr : isRelBranchInstr ins with
  | some br =>
    rcases br with ⟨isJcc, cc, res⟩
    rw [hbr] at hit; dsimp only [bind, Except.bind] at hit
    cases res with
    | error _ => cases hit
    | ok tgt =>
      cases tgt with
      | inl sym =>
        simp only [Except.ok.injEq] at hit; subst hit
        obtain ⟨hneSym, hkindBr⟩ := isRelBranchInstr_inl_elim hbr
        unfold lowerNonLabelItem at hnl
        cases hExt : isExtSym sym with
        | false =>
          simp only [hExt, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hnl
          cases hlkp : labelsMap.get? sym with
          | none => rw [hlkp] at hnl; cases hnl
          | some tpc =>
            rw [hlkp] at hnl; dsimp only at hnl
            cases hp : resolveBranchPacket isJcc (!near) cc
                ((tpc : Int) - ((curPc + branchLen isJcc near : Nat) : Int)) with
            | error _ => rw [hp] at hnl; cases hnl
            | ok pkt =>
              rw [hp] at hnl; simp only [Except.ok.injEq, Prod.mk.injEq] at hnl
              rcases hnl with ⟨rfl, rfl⟩
              let rc1 : RelaxChoices := { shortBranches := #[!near], alignLoopHeaders := false }
              have hrcShort : rc1.isShortBranch 0 = !near := rfl
              have hlenEq : (if rc1.isShortBranch 0 then 2 else if isJcc then 6 else 5) =
                  branchLen isJcc near := by
                rw [hrcShort]; unfold branchLen; cases near <;> cases isJcc <;> rfl
              have henc : encodeDirectiveAt rc1 (fun s => labelsMap.get? s) curPc 0 (.instr ins) =
                  .ok (encodePacket pkt, 1) := by
                unfold encodeDirectiveAt; dsimp only; rw [hbr]; dsimp only [bind, Except.bind]
                rw [hlkp]; dsimp only; rw [hlenEq, hrcShort, hp]
              have hs := encodeDirectiveAt_instr_sound baseAddr hlbl henc
              exact ⟨hs.1.2.1, hs.1.2.2, hle, fun tail => hext.symm ▸ hs.2 tail⟩
        | true =>
          simp only [hExt, ↓reduceIte, bind, Except.bind] at hnl
          cases hp : resolveBranchPacket isJcc false cc 0 with
          | error _ => rw [hp] at hnl; cases hnl
          | ok pkt =>
            rw [hp] at hnl; simp only [Except.ok.injEq, Prod.mk.injEq] at hnl
            rcases hnl with ⟨rfl, rfl⟩
            let len := if isJcc then 6 else 5
            have hpktSz : (encodePacket pkt).length = len := by
              unfold resolveBranchPacket checkSignedBits at hp
              simp only [bind, Except.bind, pure, Except.pure] at hp
              cases hp; cases isJcc <;> simp [len, encodePacket, encodeSpine, encodeImm, u32LE]
            have hzeros : ((encodePacket pkt).drop (if isJcc then 2 else 1)).take 4 =
                [0, 0, 0, 0] := by
              unfold resolveBranchPacket checkSignedBits at hp
              simp only [bind, Except.bind, pure, Except.pure] at hp
              cases hp; cases isJcc <;> simp [encodePacket, encodeSpine, encodeImm, u32LE]
            have hro : curPc ≤ curPc + (if isJcc then 2 else 1) ∧
                curPc + (if isJcc then 2 else 1) + 4 = curPc + (encodePacket pkt).length := by
              rw [hpktSz]; dsimp only [len]; cases isJcc <;> simp <;> omega
            have hbounds : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
              rw [hpktSz]; dsimp only [len]; cases isJcc <;> decide
            refine ⟨hbounds.1, hbounds.2, hle, hro.1, by dsimp only; omega, ?_, hneSym,
              Or.inl ⟨rfl, rfl, hro.2, ?_⟩, ?_⟩
            · dsimp only
              rw [hdrop_eq _ hro.1 (by omega), Nat.add_sub_cancel_left]; exact hzeros
            · rcases hkindBr with ⟨rfl, rfl⟩ | ⟨rfl, disp, hel, rfl⟩
              · exact Or.inl ⟨cc, rfl, rfl, hpktSz⟩
              · exact Or.inr (Or.inl ⟨disp, hel, rfl, rfl, hpktSz⟩)
            · intro d32 tail
              dsimp only
              rw [hext, Nat.add_sub_cancel_left]
              let pkt' : EncPacket :=
                if isJcc then
                  { iclass := "J" ++ condIclass cc, spine := .legacy false false none,
                    opcodes := [0x0F, UInt8.ofNat (0x80 + (encCond cc).toNat)], imm := .u32 d32 }
                else
                  { iclass := "JMP", spine := .legacy false false none,
                    opcodes := [0xE9], imm := .u32 d32 }
              have hp' : resolveBranchPacket isJcc false cc d32.toInt = .ok pkt' := by
                unfold resolveBranchPacket
                simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
                rw [checkSignedBits_32_toInt "near branch" d32]
              have hspl : spliceU32LE (encodePacket pkt) (if isJcc then 2 else 1) d32 =
                  encodePacket pkt' := by
                unfold resolveBranchPacket checkSignedBits at hp
                simp only [bind, Except.bind, pure, Except.pure] at hp
                cases hp; cases isJcc <;>
                  simp [pkt', spliceU32LE, encodePacket, encodeSpine, encodeImm, u32LE]
              have hlen' : (encodePacket pkt').length = (encodePacket pkt).length := by
                rw [hpktSz]; cases isJcc <;> rfl
              rw [hspl]
              obtain ⟨_, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, hp66, he3,
                  o0, disp, hopsEq, hlhs, ho0i, hext32⟩ :=
                resolveBranchPacket_sound isJcc false cc d32.toInt hp' tail
              have hbaseEq : baseAddr + Int64.ofNat curPc + Int64.ofNat (encodePacket pkt).length =
                  baseAddr + Int64.ofNat (curPc + (if isJcc then 2 else 1)) - (-4 : Int64) := by
                have h4 : 4 + 0 ≤ (encodePacket pkt).length := by omega
                have hsub : (encodePacket pkt).length - 4 - 0 = if isJcc then 2 else 1 := by omega
                have h1 := int64_pc_add_sz_eq_off_sub_addend baseAddr curPc
                  (encodePacket pkt).length 0 h4
                rw [hsub] at h1; exact h1
              have hseEq : (BitVec.ofNat 32 disp).signExtend 64 = d32.signExtend 64 :=
                hext32.trans (bitVec_ofInt_64_toInt_32 d32)
              have hdw32 : x.env.get "DISP_WIDTH" = 32 := hdw
              rcases hkindBr with ⟨rfl, rfl⟩ | ⟨rfl, disp0, hel, rfl⟩
              · refine ⟨x, hxd, hlen.trans hlen', ⟨hasz, hseg, hlock, hrep⟩, rfl, hic,
                  hosz, hp66, he3, o0, hopsEq, ?_⟩
                dsimp only [xedRelMatches]; rw [hdw32]
                refine ⟨hlhs, Or.inr rfl, disp, ho0i, ?_⟩
                dsimp only [extractRelLabel?]
                simp only [beq_self_eq_true, ↓reduceIte] at hbaseEq ⊢
                rw [hseEq, hbaseEq]
              · refine ⟨x, hxd, hlen.trans hlen', ⟨hasz, hseg, hlock, hrep⟩, rfl, hic,
                  hosz, hp66, he3, o0, hopsEq, ?_⟩
                dsimp only [xedRelMatches]; rw [hdw32]
                refine ⟨hlhs, Or.inr rfl, disp, ho0i, ?_⟩
                rw [hel]; dsimp only
                simp only [beq_self_eq_true, ↓reduceIte] at hbaseEq ⊢
                rw [hseEq, hbaseEq]
      | inr delta =>
        simp only [Except.ok.injEq] at hit; subst hit
        unfold lowerNonLabelItem at hnl; dsimp only [bind, Except.bind] at hnl
        cases hp : resolveBranchPacket isJcc (!near) cc delta with
        | error _ => rw [hp] at hnl; cases hnl
        | ok pkt =>
          rw [hp] at hnl; simp only [Except.ok.injEq, Prod.mk.injEq] at hnl
          rcases hnl with ⟨rfl, rfl⟩
          let rc1 : RelaxChoices := { shortBranches := #[!near], alignLoopHeaders := false }
          have henc : encodeDirectiveAt rc1 (fun s => labelsMap.get? s) curPc 0 (.instr ins) =
              .ok (encodePacket pkt, 1) := by
            unfold encodeDirectiveAt; dsimp only; rw [hbr]; dsimp only [bind, Except.bind]
            change (resolveBranchPacket isJcc (!near) cc delta >>=
              fun p => .ok (encodePacket p, 1)) =
              .ok (encodePacket pkt, 1)
            rw [hp]; rfl
          have hs := encodeDirectiveAt_instr_sound baseAddr hlbl henc
          exact ⟨hs.1.2.1, hs.1.2.2, hle, fun tail => hext.symm ▸ hs.2 tail⟩
  | none =>
    rw [hbr] at hit; dsimp only at hit
    cases hrc : isRelCallInstr ins with
    | some res =>
      rw [hrc] at hit; dsimp only [bind, Except.bind] at hit
      cases res with
      | error _ => cases hit
      | ok tgt =>
        cases tgt with
        | inl sym =>
          simp only [Except.ok.injEq] at hit; subst hit
          obtain ⟨hneSym, disp, hel, hinsEq⟩ := isRelCallInstr_inl_elim hrc
          unfold lowerNonLabelItem at hnl
          cases hExt : isExtSym sym with
          | false =>
            simp only [hExt, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hnl
            cases hlkp : labelsMap.get? sym with
            | none => rw [hlkp] at hnl; cases hnl
            | some tpc =>
              rw [hlkp] at hnl; dsimp only at hnl
              cases hc32 : checkSignedBits "call rel32" 32
                  ((tpc : Int) - ((curPc + 5 : Nat) : Int)) with
              | error _ => rw [hc32] at hnl; cases hnl
              | ok d32 =>
                rw [hc32] at hnl; simp only [Except.ok.injEq, Prod.mk.injEq] at hnl
                rcases hnl with ⟨rfl, rfl⟩
                have henc : encodeDirectiveAt .allRel32 (fun s => labelsMap.get? s) curPc 0
                    (.instr ins) = .ok (encodePacket
                      { iclass := "CALL_NEAR", spine := .legacy false false none,
                        opcodes := [0xE8], imm := .u32 d32 }, 0) := by
                  unfold encodeDirectiveAt; dsimp only; rw [hbr, hrc]
                  dsimp only [bind, Except.bind]
                  rw [hlkp]; dsimp only; rw [hc32]
                have hs := encodeDirectiveAt_instr_sound baseAddr hlbl henc
                exact ⟨hs.1.2.1, hs.1.2.2, hle, fun tail => hext.symm ▸ hs.2 tail⟩
          | true =>
            simp only [hExt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hnl
            rcases hnl with ⟨rfl, rfl⟩
            let pkt : EncPacket :=
              { iclass := "CALL_NEAR", spine := .legacy false false none,
                opcodes := [0xE8], imm := .u32 0#32 }
            have hpktSz : (encodePacket pkt).length = 5 := rfl
            refine ⟨by rw [show (encodePacket pkt).length = 5 from hpktSz]; decide,
              by rw [show (encodePacket pkt).length = 5 from hpktSz]; decide,
              hle, Nat.le_add_right _ _,
              by dsimp only; rw [show (encodePacket pkt).length = 5 from hpktSz]; omega, ?_,
              hneSym, Or.inl ⟨rfl, rfl,
                by dsimp only; rw [show (encodePacket pkt).length = 5 from hpktSz],
                Or.inr (Or.inr ⟨disp, hel, hinsEq, rfl, hpktSz⟩)⟩, ?_⟩
            · dsimp only
              rw [hdrop_eq _ (Nat.le_add_right _ _) (by rw [hpktSz]; omega),
                Nat.add_sub_cancel_left]
              rfl
            · intro d32 tail
              dsimp only
              rw [hext, Nat.add_sub_cancel_left]
              have hc' := checkSignedBits_32_toInt "call rel32" d32
              let pkt' : EncPacket :=
                { iclass := "CALL_NEAR", spine := .legacy false false none,
                  opcodes := [0xE8], imm := .u32 d32 }
              have hspl : spliceU32LE (encodePacket pkt) 1 d32 = encodePacket pkt' := by
                simp [pkt, pkt', spliceU32LE, encodePacket, encodeSpine, encodeImm, u32LE]
              rw [hspl]
              obtain ⟨hsz', x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, hp66, he3,
                  o0, dispVal, hopsEq, hlhs, ho0i, hext32⟩ :=
                encodeCallRel32_sound d32.toInt hc' tail
              have hbaseEq : baseAddr + Int64.ofNat curPc + Int64.ofNat 5 =
                  baseAddr + Int64.ofNat (curPc + 1) - (-4 : Int64) :=
                int64_pc_add_sz_eq_off_sub_addend baseAddr curPc 5 0 (by decide)
              have hseEq : (BitVec.ofNat 32 dispVal).signExtend 64 = d32.signExtend 64 :=
                hext32.trans (bitVec_ofInt_64_toInt_32 d32)
              rw [hinsEq, show (encodePacket pkt).length = 5 from hpktSz]
              refine ⟨x, hxd, hlen.trans hsz', ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hdw,
                hosz, hp66, he3, o0, hopsEq, ?_⟩
              dsimp only [xedRelMatches]
              rw [hdw]
              refine ⟨hlhs, Or.inr rfl, dispVal, ho0i, ?_⟩
              rw [hel]; dsimp only
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [hseEq, hbaseEq]
        | inr delta =>
          simp only [Except.ok.injEq] at hit; subst hit
          unfold lowerNonLabelItem at hnl; dsimp only [bind, Except.bind] at hnl
          cases hc32 : checkSignedBits "call rel32" 32 delta with
          | error _ => rw [hc32] at hnl; cases hnl
          | ok d32 =>
            rw [hc32] at hnl; simp only [Except.ok.injEq, Prod.mk.injEq] at hnl
            rcases hnl with ⟨rfl, rfl⟩
            have henc : encodeDirectiveAt .allRel32 (fun s => labelsMap.get? s) curPc 0
                (.instr ins) = .ok (encodePacket
                  { iclass := "CALL_NEAR", spine := .legacy false false none,
                    opcodes := [0xE8], imm := .u32 d32 }, 0) := by
              unfold encodeDirectiveAt; dsimp only; rw [hbr, hrc]; dsimp only [bind, Except.bind]
              rw [hc32]
            have hs := encodeDirectiveAt_instr_sound baseAddr hlbl henc
            exact ⟨hs.1.2.1, hs.1.2.2, hle, fun tail => hext.symm ▸ hs.2 tail⟩
    | none =>
      rw [hrc] at hit; dsimp only at hit
      cases hrip : ripAddrOfInstr? ins with
      | none =>
        rw [hrip] at hit; dsimp only [bind, Except.bind] at hit
        cases hpk : encodeNonBranchPacket
            (fun _ _ => .error "ElfLower: unexpected RIP-relative address in instruction") ins with
        | error _ => rw [hpk] at hit; cases hit
        | ok pkt =>
          rw [hpk] at hit; simp only [Except.ok.injEq] at hit; subst hit
          unfold lowerNonLabelItem at hnl
          simp only [Except.ok.injEq, Prod.mk.injEq] at hnl
          rcases hnl with ⟨rfl, rfl⟩
          have hdec : ∀ tail : List UInt8,
              XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length ins
                (baseAddr + Int64.ofNat curPc) labels := fun tail =>
            encodeNonBranchPacket_sound tail hpk (fun _ _ hr => nomatch hr)
          have ⟨h1, h15⟩ := xedKrakenDecodeRel_len_bounds (hdec [])
          exact ⟨h1, h15, hle, fun tail => hext.symm ▸ hdec tail⟩
      | some a =>
        rw [hrip] at hit; dsimp only at hit
        have hbaseRip : a.base = some .rip := ripAddrOfInstr?_base_rip hrip
        have hLocalRip :
            ∀ (encLen : Nat) (ripTgt? : Option String) (dummyPkt : EncPacket),
              lowerNonLabelItem labelsMap curPc
                (.ripInstr ins encLen ripTgt? false dummyPkt) near = .ok (bs, r?) →
              X64RelocInstrSound bytes baseAddr labels curPc ins bs.length r? := by
          intro encLen ripTgt? dummyPkt hnl'
          unfold lowerNonLabelItem at hnl'; dsimp only [bind, Except.bind] at hnl'
          let resRip : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
            match extractRelLabel? disp with
            | some sym' =>
              match labelsMap.get? sym' with
              | some tpc =>
                checkSignedBits "ripRel32" 32 ((tpc : Int) - ((curPc + len : Nat) : Int))
              | none => .error s!"undefined RIP-relative target '{sym'}'"
            | none => do checkSignedBits "ripRel32" 32 (← evalConstInt disp)
          change (encodeNonBranchPacket resRip ins >>= fun pkt => .ok (encodePacket pkt, none)) =
            .ok (bs, r?) at hnl'
          cases hpk2 : encodeNonBranchPacket resRip ins with
          | error _ => rw [hpk2] at hnl'; cases hnl'
          | ok pkt2 =>
            rw [hpk2] at hnl'; dsimp only [bind, Except.bind] at hnl'
            simp only [Except.ok.injEq, Prod.mk.injEq] at hnl'; rcases hnl' with ⟨rfl, rfl⟩
            have hripInv : RipResInv resRip (baseAddr + Int64.ofNat curPc)
                (encodePacket pkt2).length labels := by
              intro c d32 hr; dsimp only [resRip] at hr
              cases helc : extractRelLabel? c with
              | some sym' =>
                rw [helc] at hr; dsimp only at hr ⊢
                cases hlkp : labelsMap.get? sym' with
                | none => rw [hlkp] at hr; cases hr
                | some tpc =>
                  rw [hlkp] at hr
                  obtain ⟨_, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hr
                  rw [int64_pc_add_delta_local baseAddr curPc _ tpc d32 hse, hlbl sym' tpc hlkp]
              | none =>
                rw [helc] at hr; dsimp only [bind, Except.bind] at hr ⊢
                cases hev : evalConstInt c with
                | error _ => rw [hev] at hr; cases hr
                | ok v =>
                  rw [hev] at hr
                  obtain ⟨_, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hr
                  exact ⟨v, rfl, hse⟩
            have hdec : ∀ tail : List UInt8,
                XedKrakenDecodeRel (encodePacket pkt2 ++ tail) (encodePacket pkt2).length ins
                  (baseAddr + Int64.ofNat curPc) labels := fun tail =>
              encodeNonBranchPacket_sound tail hpk2 hripInv
            have ⟨h1, h15⟩ := xedKrakenDecodeRel_len_bounds (hdec [])
            exact ⟨h1, h15, hle, fun tail => hext.symm ▸ hdec tail⟩
        cases hel : extractRelLabel? a.disp with
        | some sym =>
          rw [hel] at hit; dsimp only at hit
          by_cases hem : sym.isEmpty = true
          · simp [hem] at hit
          · simp only [hem, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hit
            have hneSym : sym.isEmpty = false := Bool.eq_false_iff.mpr hem
            cases hpk : encodeNonBranchPacket (resRipZeroFor sym) ins with
            | error _ => rw [hpk] at hit; cases hit
            | ok pkt =>
              rw [hpk] at hit; dsimp only at hit
              cases hmod : pkt.modrm? with
              | none => rw [hmod] at hit; cases hit
              | some p =>
                rcases p with ⟨r3, rm⟩; cases rm with
                | reg _ => rw [hmod] at hit; cases hit
                | mem ma =>
                  cases ma with
                  | baseDisp _ _ | sib _ _ _ _ | idxOnly _ _ _ => rw [hmod] at hit; cases hit
                  | ripRel _ =>
                    rw [hmod] at hit; simp only [Except.ok.injEq] at hit; subst hit
                    cases hExt : isExtSym sym with
                    | false => rw [hExt] at hnl; exact hLocalRip _ _ _ hnl
                    | true =>
                      unfold lowerNonLabelItem at hnl; simp only [hExt] at hnl
                      split at hnl; · contradiction
                      rename_i hge
                      split at hnl; · contradiction
                      rename_i hzb
                      simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
                      let sz := (encodePacket pkt).length
                      let tlen := (encodeImm pkt.imm).length
                      let dispOff := sz - 4 - tlen
                      have h4t : 4 + tlen ≤ sz := Nat.le_of_not_lt hge
                      have hzeros : ((encodePacket pkt).drop dispOff).take 4 = [0, 0, 0, 0] := by
                        simpa [dispOff, sz, tlen, beq_iff_eq] using hzb
                      have hdecPatch : ∀ (d32 : BitVec 32) (tail : List UInt8),
                          XedKrakenDecodeRel
                            (spliceU32LE (encodePacket pkt) dispOff d32 ++ tail) sz ins
                            (baseAddr + Int64.ofNat curPc)
                            (fun l => if l == sym then
                              baseAddr + Int64.ofNat (curPc + dispOff) -
                                Int64.ofInt (-((4 + tlen : Nat) : Int)) +
                                Int64.ofBitVec (d32.signExtend 64)
                             else labels l) := by
                        intro d32 tail
                        have hpk' := encodeNonBranchPacket_patchRipRel sym d32 ins pkt hpk
                        have ⟨hspl, hlen'⟩ := encodePacket_patchPktRipRel hmod d32
                        have hripInv : RipResInv (resRipConstFor sym d32)
                            (baseAddr + Int64.ofNat curPc)
                            (encodePacket (patchPktRipRel d32 pkt)).length
                            (fun l => if l == sym then
                              baseAddr + Int64.ofNat (curPc + dispOff) -
                                Int64.ofInt (-((4 + tlen : Nat) : Int)) +
                                Int64.ofBitVec (d32.signExtend 64)
                             else labels l) := by
                          intro c dv hr; unfold resRipConstFor at hr
                          by_cases heq : (extractRelLabel? c == some sym) = true
                          · simp only [heq, ↓reduceIte, Except.ok.injEq] at hr; subst hr
                            have hc : extractRelLabel? c = some sym := beq_iff_eq.mp heq
                            rw [hc]; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
                            rw [hlen', int64_pc_add_sz_eq_off_sub_addend baseAddr curPc sz tlen h4t]
                          · simp [heq] at hr
                        have hd := encodeNonBranchPacket_sound tail hpk' hripInv
                        rw [hlen', hspl] at hd; exact hd
                      have ⟨h1, h15⟩ := xedKrakenDecodeRel_len_bounds (hdecPatch 0#32 [])
                      refine ⟨h1, h15, hle, Nat.le_add_right _ _, by dsimp only; omega, ?_,
                        hneSym, Or.inr ⟨rfl, a, tlen, hrip, hbaseRip, hel, h4t, rfl, rfl,
                          pkt, hpk, rfl⟩,
                        fun d32 tail => by
                          dsimp only; rw [hext, Nat.add_sub_cancel_left]; exact hdecPatch d32 tail⟩
                      dsimp only
                      rw [hdrop_eq _ (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]
                      exact hzeros
        | none =>
          rw [hel] at hit; dsimp only [bind, Except.bind] at hit
          cases hpk : encodeNonBranchPacket (fun _ _ => .ok 0#32) ins with
          | error _ => rw [hpk] at hit; cases hit
          | ok pkt =>
            rw [hpk] at hit; dsimp only at hit
            cases hmod : pkt.modrm? with
            | none => rw [hmod] at hit; cases hit
            | some p =>
              rcases p with ⟨r3, rm⟩
              cases rm with
              | reg _ => rw [hmod] at hit; cases hit
              | mem ma =>
                cases ma with
                | baseDisp _ _ | sib _ _ _ _ | idxOnly _ _ _ => rw [hmod] at hit; cases hit
                | ripRel _ =>
                  rw [hmod] at hit; simp only [Except.ok.injEq] at hit; subst hit
                  exact hLocalRip _ _ _ hnl

private theorem lowerItemsAux_map_acc
    (lh lg : String → Bool) (lm : Std.HashMap String Nat) (ce : Nat) (si : String → Bool) :
    ∀ (pairs : List (LowerAsmItem × Bool)) (buf : ByteArray)
      (lblAcc : List ElfLabel) (relAcc : List ElfReloc),
      lowerItemsAux lh lg lm ce buf lblAcc relAcc pairs si =
        (lowerItemsAux lh lg lm ce buf [] [] pairs si).map
          (fun (b, ls, rs) => (b, lblAcc.reverse ++ ls, relAcc.reverse ++ rs))
  | [], _, _, _ => by simp only [lowerItemsAux]; split <;> simp [Except.map]
  | (it, near) :: rest, buf, lblAcc, relAcc => by
    cases it with
    | label l =>
      simp only [lowerItemsAux]; split; · simp [Except.map]
      · rw [lowerItemsAux_map_acc lh lg lm ce si rest _ (_ :: lblAcc) relAcc,
            lowerItemsAux_map_acc lh lg lm ce si rest _ [_] []]
        cases lowerItemsAux lh lg lm ce
            (pushBytes buf (encodeNop (alignPadForLabel lh l buf.size si))) [] [] rest si <;>
          simp [Except.map, List.append_assoc]
    | _ =>
      simp only [lowerItemsAux, bind, Except.bind]
      cases hnl : lowerNonLabelItem lm buf.size _ near with
      | error _ => simp [Except.map]
      | ok res =>
        rcases res with ⟨bs, r?⟩
        cases r? with
        | none => exact lowerItemsAux_map_acc lh lg lm ce si rest _ lblAcc relAcc
        | some r0 =>
          dsimp only
          rw [lowerItemsAux_map_acc lh lg lm ce si rest _ lblAcc (r0 :: relAcc),
              lowerItemsAux_map_acc lh lg lm ce si rest _ [] [r0]]
          cases lowerItemsAux lh lg lm ce (pushBytes buf bs) [] [] rest si <;>
            simp [Except.map, List.append_assoc]

private theorem lowerItemsAux_prefix_bytes
    (lh lg : String → Bool) (lm : Std.HashMap String Nat) (ce : Nat) (si : String → Bool) :
    ∀ (pairs : List (LowerAsmItem × Bool)) (buf : ByteArray)
      (lblAcc : List ElfLabel) (relAcc : List ElfReloc)
      (outBuf : ByteArray) (outLbls : List ElfLabel) (outRelocs : List ElfReloc),
      lowerItemsAux lh lg lm ce buf lblAcc relAcc pairs si = .ok (outBuf, outLbls, outRelocs) →
      buf.size ≤ outBuf.size ∧ ∃ tail, outBuf.data.toList = buf.data.toList ++ tail
  | [], _, _, _, _, _, _, h => by
    simp only [lowerItemsAux] at h; split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
      exact ⟨Nat.le_refl _, [], by simp⟩
    · contradiction
  | (it, near) :: rest, buf, _, _, _, _, _, h => by
    cases it with
    | label l =>
      simp only [lowerItemsAux] at h; split at h; · contradiction
      let nopBs := encodeNop (alignPadForLabel lh l buf.size si)
      have ⟨hle, tail, htl⟩ := lowerItemsAux_prefix_bytes lh lg lm ce si rest _ _ _ _ _ _ h
      have hsz := pushBytes_size buf nopBs; have hls := pushBytes_data_toList buf nopBs
      change (pushBytes buf nopBs).size ≤ _ at hle
      exact ⟨by omega, nopBs ++ tail, by rw [htl, hls, List.append_assoc]⟩
    | _ =>
      simp only [lowerItemsAux, bind, Except.bind] at h; split at h; · contradiction
      rename_i res _; rcases res with ⟨bs, _⟩
      have ⟨hle, tail, htl⟩ := lowerItemsAux_prefix_bytes lh lg lm ce si rest _ _ _ _ _ _ h
      have hsz := pushBytes_size buf bs; have hls := pushBytes_data_toList buf bs
      exact ⟨by rw [hsz] at hle; omega, bs ++ tail, by rw [htl, hls, List.append_assoc]⟩

private theorem extract_of_pushBytes_prefix {buf outBuf : ByteArray} {bs tail : List UInt8}
    (htl : outBuf.data.toList = (pushBytes buf bs).data.toList ++ tail) :
    buf.size + bs.length ≤ outBuf.size ∧
    (outBuf.extract buf.size (buf.size + bs.length)).data.toList = bs := by
  have hlenOut : outBuf.size = outBuf.data.toList.length := by
    rw [ByteArray.size, Array.size_eq_length_toList]
  have hlenBuf : buf.size = buf.data.toList.length := by
    rw [ByteArray.size, Array.size_eq_length_toList]
  rw [pushBytes_data_toList, List.append_assoc] at htl
  refine ⟨by rw [hlenOut, htl, List.length_append, List.length_append, ← hlenBuf]; omega, ?_⟩
  rw [byteArray_toList_extract, htl, hlenBuf, List.drop_append_of_le_length (Nat.le_refl _),
    List.drop_length, List.nil_append, Nat.add_sub_cancel_left,
    List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem lowerItemsAux_dirs_sound {isExtSym isLoopHdr isGlobal isSmallInner : String → Bool}
    {labelsMap : Std.HashMap String Nat} {codeEnd : Nat} {baseAddr : Int64}
    {labels : Kraken.Label → Int64}
    (hlbl : ∀ sym off, labelsMap.get? sym = some off → labels sym = baseAddr + Int64.ofNat off) :
    ∀ (dirs : List Directive) (items : List LowerAsmItem) (nears : List Bool)
      (buf outBuf : ByteArray) (outLbls : List ElfLabel) (outRelocs : List ElfReloc),
      buildItemsAux isExtSym [] dirs = .ok items →
      nears.length = items.length →
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf [] [] (items.zip nears) isSmallInner =
        .ok (outBuf, outLbls, outRelocs) →
      outLbls.map (·.name) = _root_.Program.definedLabels dirs ∧
      (∀ lbl ∈ outLbls, lbl.offset ≤ outBuf.size ∧
        labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      X64RelocDirsSound outBuf baseAddr labels dirs outLbls outRelocs buf.size outBuf.size
  | [], items, nears, buf, outBuf, outLbls, outRelocs, hb, hlen, hl => by
    simp only [buildItemsAux, List.reverse_nil, Except.ok.injEq] at hb; subst hb
    simp only [List.zip_nil_left, lowerItemsAux] at hl
    split at hl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, (fun _ hm => by cases hm), .nil buf.size⟩
    · contradiction
  | d :: rest, items, nears, buf, outBuf, outLbls, outRelocs, hb, hlen, hl => by
    obtain ⟨it, its', hit, hrest, rfl⟩ := buildItemsAux_cons_inv hb
    cases nears with
    | nil => simp at hlen
    | cons near nears' =>
      have hlen' : nears'.length = its'.length := by simp at hlen; omega
      simp only [List.zip_cons_cons] at hl
      cases d with
      | label l =>
        simp only [directiveToItem, Except.ok.injEq] at hit; subst hit
        simp only [lowerItemsAux] at hl
        split at hl; · contradiction
        rename_i hlblEq
        let pad := alignPadForLabel isLoopHdr l buf.size isSmallInner
        let nopBytes := encodeNop pad
        let buf' := pushBytes buf nopBytes
        let lbl0 : ElfLabel :=
          { name := l, offset := buf'.size, isGlobal := isGlobal l,
            isLocalBlock := !isGlobal l && LeanQbe.T.PrintAlignCommon.isLocalLabel l }
        have hgetL : labelsMap.get? l = some buf'.size := by
          have hbF : (labelsMap.get? l != some buf'.size) = false := Bool.eq_false_iff.mpr hlblEq
          simpa [bne, beq_iff_eq] using hbF
        rw [lowerItemsAux_map_acc isLoopHdr isGlobal labelsMap codeEnd isSmallInner
          (its'.zip nears') buf' [lbl0] []] at hl
        cases hrec : lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' [] []
            (its'.zip nears') isSmallInner with
        | error _ => rw [hrec] at hl; cases hl
        | ok rres =>
          rcases rres with ⟨outBuf', restLbls, restRels⟩
          rw [hrec] at hl
          simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at hl
          rcases hl with ⟨houtEq, rfl, rfl⟩
          subst houtEq
          have ⟨hlePref, tail, htl⟩ := lowerItemsAux_prefix_bytes isLoopHdr isGlobal labelsMap
            codeEnd isSmallInner (its'.zip nears') buf' [] [] outBuf' restLbls restRels hrec
          have ⟨hsliceLe, hsliceEq⟩ := extract_of_pushBytes_prefix (buf := buf) (bs := nopBytes) htl
          have hpadLe : pad ≤ 31 := alignPadForLabel_le_31 isLoopHdr l buf.size isSmallInner
          have hpadLen : nopBytes.length = pad := encodeNop_length_eq pad hpadLe
          have hksSum : (splitNopPad pad).sum = pad := splitNopPad_sum pad
          have hnopEq : nopBytes = (splitNopPad pad).flatMap encodeNopOne := by
            simp only [nopBytes, encodeNop, hpadLe, ↓reduceIte]
          have hsliceNop :
              (outBuf'.extract buf.size (buf.size + (splitNopPad pad).sum)).data.toList =
                (splitNopPad pad).flatMap encodeNopOne := by
            rw [← hnopEq, hksSum, ← hpadLen]; exact hsliceEq
          have hnopSnd : X64NopPadSound outBuf' baseAddr labels buf.size (splitNopPad pad) :=
            nopPad_sound_of_slice outBuf' baseAddr labels (splitNopPad pad) buf.size
              (splitNopPad_bounds pad) (by omega) hsliceNop
          have hbuf'Sz : buf'.size = buf.size + (splitNopPad pad).sum := by
            rw [pushBytes_size, hpadLen, hksSum]
          have ⟨hmap, hoffs, hrestSnd⟩ :=
            lowerItemsAux_dirs_sound hlbl rest its' nears' buf' outBuf' restLbls restRels
              hrest hlen' hrec
          have hlblAddr : labels l = baseAddr + Int64.ofNat (buf.size + (splitNopPad pad).sum) := by
            rw [← hbuf'Sz]; exact hlbl l buf'.size hgetL
          refine ⟨by simp [_root_.Program.definedLabels, lbl0, hmap], ?_,
            .label l (splitNopPad pad) lbl0 rest restLbls restRels buf.size outBuf'.size
              hnopSnd rfl hbuf'Sz hlblAddr (hbuf'Sz ▸ hrestSnd)⟩
          intro lbl hmem
          rcases List.mem_cons.mp hmem with rfl | hmemR
          · exact ⟨hlePref, hlbl l buf'.size hgetL⟩
          · exact hoffs lbl hmemR
      | byteArray a =>
        simp only [directiveToItem, Except.ok.injEq] at hit; subst hit
        simp only [lowerItemsAux, lowerNonLabelItem, bind, Except.bind] at hl
        let buf' := pushBytes buf a.data.toList
        have ⟨_, tail, htl⟩ := lowerItemsAux_prefix_bytes isLoopHdr isGlobal labelsMap
          codeEnd isSmallInner (its'.zip nears') buf' [] [] outBuf outLbls outRelocs hl
        have ⟨hsliceLe, hsliceEq⟩ :=
          extract_of_pushBytes_prefix (buf := buf) (bs := a.data.toList) htl
        have hlenA : a.data.toList.length = a.size := Array.length_toList
        have hbuf'Sz : buf'.size = buf.size + a.size := by rw [pushBytes_size, hlenA]
        have ⟨hmap, hoffs, hrestSnd⟩ :=
          lowerItemsAux_dirs_sound hlbl rest its' nears' buf' outBuf outLbls outRelocs
            hrest hlen' hl
        exact ⟨hmap, hoffs, .byteArray a rest outLbls outRelocs buf.size outBuf.size
          (by omega) (by simpa [hlenA] using hsliceEq) (hbuf'Sz ▸ hrestSnd)⟩
      | word n e =>
        simp only [directiveToItem] at hit
        cases hew : evalWordBytesX64 n e with
        | none => rw [hew] at hit; cases hit
        | some wbs =>
          rw [hew] at hit; simp only [Except.ok.injEq] at hit; subst hit
          simp only [lowerItemsAux, lowerNonLabelItem, bind, Except.bind] at hl
          let buf' := pushBytes buf wbs
          have ⟨_, tail, htl⟩ := lowerItemsAux_prefix_bytes isLoopHdr isGlobal labelsMap
            codeEnd isSmallInner (its'.zip nears') buf' [] [] outBuf outLbls outRelocs hl
          have ⟨hsliceLe, hsliceEq⟩ := extract_of_pushBytes_prefix (buf := buf) (bs := wbs) htl
          have hbuf'Sz : buf'.size = buf.size + wbs.length := pushBytes_size buf wbs
          have ⟨hmap, hoffs, hrestSnd⟩ :=
            lowerItemsAux_dirs_sound hlbl rest its' nears' buf' outBuf outLbls outRelocs
              hrest hlen' hl
          exact ⟨hmap, hoffs, .word n e wbs rest outLbls outRelocs buf.size outBuf.size
            hew hsliceLe hsliceEq (hbuf'Sz ▸ hrestSnd)⟩
      | instr ins =>
        have hitNotLbl : ∀ l, it ≠ .label l := by
          intro l heq; subst heq
          unfold directiveToItem at hit; dsimp only [bind, Except.bind] at hit
          cases hbr : isRelBranchInstr ins with
          | some br =>
            rcases br with ⟨_, _, res⟩; rw [hbr] at hit
            cases res with | error _ => cases hit | ok tgt => cases tgt <;> cases hit
          | none =>
            rw [hbr] at hit; dsimp only at hit
            cases hrc : isRelCallInstr ins with
            | some res =>
              rw [hrc] at hit
              cases res with | error _ => cases hit | ok tgt => cases tgt <;> cases hit
            | none =>
              rw [hrc] at hit; dsimp only at hit
              cases hrip : ripAddrOfInstr? ins with
              | none =>
                rw [hrip] at hit; dsimp only at hit
                cases hpk : encodeNonBranchPacket _ ins <;> (rw [hpk] at hit; cases hit)
              | some a =>
                rw [hrip] at hit; dsimp only at hit
                cases hel : extractRelLabel? a.disp with
                | none =>
                  rw [hel] at hit; dsimp only at hit
                  cases hpk : encodeNonBranchPacket _ ins <;>
                    (rw [hpk] at hit; dsimp only at hit; try split at hit) <;> cases hit
                | some sym =>
                  rw [hel] at hit; dsimp only at hit; split at hit; · cases hit
                  · cases hpk : encodeNonBranchPacket _ ins <;>
                      (rw [hpk] at hit; dsimp only at hit; try split at hit) <;> cases hit
        have hlStep : (do
            let (bs, rel?) ← lowerNonLabelItem labelsMap buf.size it near
            let buf' := pushBytes buf bs
            let relAcc' := match rel? with | some r => [r] | none => []
            lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' [] relAcc'
              (its'.zip nears') isSmallInner) = .ok (outBuf, outLbls, outRelocs) := by
          cases it with
          | label l => exact absurd rfl (hitNotLbl l)
          | fixed _ | relBranch _ _ _ _ | relImmBranch _ _ _ | callSym _ _ | callImm _
          | ripInstr _ _ _ _ _ => exact hl
        dsimp only [bind, Except.bind] at hlStep
        cases hnl : lowerNonLabelItem labelsMap buf.size it near with
        | error _ => rw [hnl] at hlStep; cases hlStep
        | ok res =>
          rcases res with ⟨bs, r?⟩
          rw [hnl] at hlStep; dsimp only at hlStep
          let buf' := pushBytes buf bs
          have hbuf'Sz : buf'.size = buf.size + bs.length := pushBytes_size buf bs
          cases r? with
          | none =>
            have ⟨_, tail, htl⟩ := lowerItemsAux_prefix_bytes isLoopHdr isGlobal labelsMap
              codeEnd isSmallInner (its'.zip nears') buf' [] [] outBuf outLbls outRelocs hlStep
            have ⟨hsliceLe, hsliceEq⟩ := extract_of_pushBytes_prefix (buf := buf) (bs := bs) htl
            have hinsSnd := lowerNonLabelItem_instr_sound hlbl hit hnl hsliceLe hsliceEq
            have ⟨hmap, hoffs, hrestSnd⟩ :=
              lowerItemsAux_dirs_sound hlbl rest its' nears' buf' outBuf outLbls outRelocs
                hrest hlen' hlStep
            exact ⟨hmap, hoffs, .instrNoReloc ins bs.length rest outLbls outRelocs buf.size
              outBuf.size hinsSnd (hbuf'Sz ▸ hrestSnd)⟩
          | some r0 =>
            rw [lowerItemsAux_map_acc isLoopHdr isGlobal labelsMap codeEnd isSmallInner
              (its'.zip nears') buf' [] [r0]] at hlStep
            cases hrec : lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' [] []
                (its'.zip nears') isSmallInner with
            | error _ => rw [hrec] at hlStep; cases hlStep
            | ok rres =>
              rcases rres with ⟨outBuf', restLbls, restRels⟩
              rw [hrec] at hlStep
              simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at hlStep
              rcases hlStep with ⟨houtEq, rfl, rfl⟩
              subst houtEq
              have ⟨_, tail, htl⟩ := lowerItemsAux_prefix_bytes isLoopHdr isGlobal labelsMap
                codeEnd isSmallInner (its'.zip nears') buf' [] [] outBuf' restLbls restRels hrec
              have ⟨hsliceLe, hsliceEq⟩ := extract_of_pushBytes_prefix (buf := buf) (bs := bs) htl
              have hinsSnd := lowerNonLabelItem_instr_sound hlbl hit hnl hsliceLe hsliceEq
              have ⟨hmap, hoffs, hrestSnd⟩ :=
                lowerItemsAux_dirs_sound hlbl rest its' nears' buf' outBuf' restLbls restRels
                  hrest hlen' hrec
              exact ⟨hmap, hoffs, .instrReloc ins bs.length r0 rest restLbls restRels buf.size
                outBuf'.size hinsSnd (hbuf'Sz ▸ hrestSnd)⟩

private theorem nopPad_sound_of_codeBlobRefines {rc : RelaxChoices} {prog : _root_.Program}
    {baseAddr : Int64} {bytes : ByteArray}
    (href : CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
      prog (mkX64V2Layout rc prog baseAddr) (CodeBlob.mkChecked .x86_64 bytes)) :
    ∀ (ks : List Nat) (i : Nat),
      (∀ k ∈ ks, 1 ≤ k ∧ k ≤ 9) → i + ks.length ≤ prog.length →
      (∀ (j : Nat) (hj : j < ks.length), prog[i + j]? = some (nopDir ks[j])) →
      let exe := (mkX64V2Layout rc prog baseAddr).apply prog
      exe.sizeBefore (i + ks.length) = exe.sizeBefore i + ks.sum ∧
      X64NopPadSound bytes baseAddr (x64LabelsOf exe) (exe.sizeBefore i) ks
  | [], _, _, _, _ => ⟨by simp, trivial⟩
  | k :: rest, i, hks, hle, hget => by
    let lay := mkX64V2Layout rc prog baseAddr
    let exe := lay.apply prog
    have ⟨hk1, hk9⟩ := hks k List.mem_cons_self
    have hi : i < prog.length := by simp at hle; omega
    have hgi : prog[i]? = some (nopDir k) := hget 0 (Nat.zero_lt_succ _)
    have hprogI : prog[i] = nopDir k :=
      Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hgi)
    have hcur := href.2.2 i hi; simp only [hprogI, nopDir] at hcur
    have hlaySz : lay.size (nopDir k) i = k := by
      change v2InstrSize rc prog i = k; dsimp only [v2InstrSize]
      rw [hgi]; dsimp only [nopDir, dirByteLen, isRelBranchInstr, isRelCallInstr]
      obtain ⟨pkt, hpkt, hbytesEq, hkLen⟩ := encodeNopOne_eq_packet hk1 hk9
      have hnb :
          encodeNonBranchPacket (fun _ _ => .ok 0#32) (.regular .W64 .W64 (.nop k)) = .ok pkt := by
        unfold encodeNonBranchPacket; exact hpkt
      rw [hnb]; dsimp only [bind, Except.bind]; rw [hbytesEq, hkLen]; simp [show k ≠ 0 by omega]
    have hsb1 : exe.sizeBefore (i + 1) = exe.sizeBefore i + k := by
      have hs := Kraken.Executable.sizeBefore_succ exe (c := ⟨prog[i], lay.size prog[i] i⟩)
        (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hi]; rfl)
      rw [hs]; dsimp only; rw [hprogI, hlaySz]
    have hprogLen : exe.program.length = prog.length := by
      simp [exe, Kraken.LayoutSpec.apply, Kraken.Layout.apply]
    have hleBytes : exe.sizeBefore i + k ≤ bytes.size := by
      have hszBytes : bytes.size = exe.sizeBefore prog.length := href.1
      rw [← hsb1, hszBytes, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total _ (i + 1)
    have hdec : ∀ tail : List UInt8,
        XedKrakenDecodeRel ((bytes.extract (exe.sizeBefore i) (exe.sizeBefore i + k)).data.toList
          ++ tail) k (.regular .W64 .W64 (.nop k)) (baseAddr + Int64.ofNat (exe.sizeBefore i))
          (x64LabelsOf exe) := fun tail => by
      have h1 := hcur.2.2 tail; dsimp only [CodeBlob.mkChecked, Kraken.Executable.addrOf] at h1
      rwa [show lay.size (.instr (.regular .W64 .W64 (.nop k))) i = k from hlaySz] at h1
    have ⟨hsbRest, hpadRest⟩ := nopPad_sound_of_codeBlobRefines href rest (i + 1)
      (fun j hj => hks j (List.mem_cons_of_mem _ hj)) (by simp at hle; omega)
      (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hget (j + 1) (Nat.succ_lt_succ hj))
    refine ⟨?_, hk1, hk9, hleBytes, hdec, hsb1 ▸ hpadRest⟩
    rw [show i + (k :: rest).length = i + 1 + rest.length by simp; omega,
      hsbRest, hsb1, List.sum_cons, Nat.add_assoc]

private theorem closed_dirs_to_relocDirsSound {rc : RelaxChoices} {prog : _root_.Program}
    {baseAddr : Int64} {bytes : ByteArray}
    {lbls : Std.HashMap String Nat} {totalSz : Nat} {isGlobal : String → Bool}
    (hp1 : pass1Layout rc prog = .ok (lbls, totalSz))
    (ha : assembleX64With rc prog none = .ok (CodeBlob.mkChecked .x86_64 bytes))
    (hhu : ∃ hsmall : ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64V2Host prog (mkX64V2Layout rc prog baseAddr) hsmall))
    (href : CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
      prog (mkX64V2Layout rc prog baseAddr) (CodeBlob.mkChecked .x86_64 bytes)) :
    ∀ {dirs subProg : _root_.Program} {i : Nat} {subLbls : List ElfLabel},
      DirsNopPadded dirs subProg →
      i ≤ prog.length →
      subProg = prog.drop i →
      collectLabelsFromDirs isGlobal lbls subProg = .ok subLbls →
      let exe := (mkX64V2Layout rc prog baseAddr).apply prog
      X64RelocDirsSound bytes baseAddr (x64LabelsOf exe) dirs subLbls []
        (exe.sizeBefore i) bytes.size := by
  intro dirs subProg i subLbls hpad hi hdrop hcol exe
  induction hpad generalizing i subLbls with
  | nil =>
    simp only [collectLabelsFromDirs, Except.ok.injEq] at hcol; subst hcol
    have hle : prog.length ≤ i := List.drop_eq_nil_iff.mp hdrop.symm
    have heq : i = prog.length := Nat.le_antisymm hi hle
    subst heq
    have hsz : bytes.size = exe.sizeBefore prog.length := href.1
    rw [hsz]; exact .nil _
  | @label l ks hks rest rest' hpadRest ih =>
    have hlenDrop : (ks.map nopDir ++ .label l :: rest').length = prog.length - i := by
      rw [hdrop, List.length_drop]
    have hleKs : i + ks.length ≤ prog.length := by
      simp only [List.length_append, List.length_map, List.length_cons] at hlenDrop; omega
    have hgetKs : ∀ (j : Nat) (hj : j < ks.length), prog[i + j]? = some (nopDir ks[j]) := by
      intro j hj
      have h1 : (prog.drop i)[j]? = some (nopDir ks[j]) := by
        rw [← hdrop, List.getElem?_append_left (by simp [hj]), List.getElem?_map,
          List.getElem?_eq_getElem hj]; rfl
      simpa [List.getElem?_drop] using h1
    have ⟨hsbPad, hpadSnd⟩ := nopPad_sound_of_codeBlobRefines href ks i hks hleKs hgetKs
    have hcolDrop : collectLabelsFromDirs isGlobal lbls (.label l :: rest') = .ok subLbls := by
      have hskip : ∀ (ms : List Nat) (tl : List Directive),
          collectLabelsFromDirs isGlobal lbls (ms.map nopDir ++ tl) =
            collectLabelsFromDirs isGlobal lbls tl := by
        intro ms tl; induction ms with
        | nil => rfl
        | cons _ _ ihms => exact ihms
      rwa [hskip] at hcol
    simp only [collectLabelsFromDirs, bind, Except.bind] at hcolDrop
    cases hg : lbls.get? l with
    | none => rw [hg] at hcolDrop; cases hcolDrop
    | some off =>
      rw [hg] at hcolDrop; dsimp only at hcolDrop
      cases hcolTail : collectLabelsFromDirs isGlobal lbls rest' with
      | error _ => rw [hcolTail] at hcolDrop; cases hcolDrop
      | ok tailLbls =>
        rw [hcolTail] at hcolDrop; simp only [Except.ok.injEq] at hcolDrop; subst hcolDrop
        have hik : i + ks.length < prog.length := by
          simp only [List.length_append, List.length_map, List.length_cons] at hlenDrop; omega
        have hgetL : prog[i + ks.length]? = some (.label l) := by
          have h1 : (prog.drop i)[ks.length]? = some (.label l) := by
            rw [← hdrop, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
          simpa [List.getElem?_drop] using h1
        have hlEq := pass1Layout_label_eq_sizeBefore hp1 ha baseAddr (i + ks.length) l hgetL
        have hgetEq : lbls.get? l = lbls[l]? := rfl
        rw [hgetEq, hlEq, Option.some.injEq] at hg
        obtain ⟨hsmall, hu⟩ := hhu
        have hlblAddr : x64LabelsOf exe l = baseAddr + Int64.ofNat (exe.sizeBefore i + ks.sum) := by
          have h1 := x64V2Host_label_eq_addrOf_of_unique prog (mkX64V2Layout rc prog baseAddr)
            hsmall hu hgetL
          rw [h1, Kraken.Executable.addrOf, hsbPad]; rfl
        have hsbL : exe.sizeBefore (i + ks.length + 1) = exe.sizeBefore i + ks.sum := by
          have hs := Kraken.Executable.sizeBefore_succ exe
            (c := ⟨prog[i + ks.length],
              (mkX64V2Layout rc prog baseAddr).size prog[i + ks.length] (i + ks.length)⟩)
            (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hik]; rfl)
          have hpl : prog[i + ks.length] = .label l :=
            Option.some.inj ((List.getElem?_eq_getElem hik).symm.trans hgetL)
          have hszL : (mkX64V2Layout rc prog baseAddr).size (.label l) (i + ks.length) = 0 := rfl
          rw [hs]; dsimp only; rw [hpl, hszL, hsbPad]; rfl
        have hdropRest : rest' = prog.drop (i + ks.length + 1) := by
          have hd1 := congrArg (List.drop (ks.length + 1)) hdrop
          rw [List.drop_drop] at hd1
          have hmapLen : (ks.map nopDir).length = ks.length := List.length_map (f := nopDir)
          rw [List.drop_append] at hd1
          have hnil : (ks.map nopDir).drop (ks.length + 1) = [] :=
            List.drop_eq_nil_of_le (by rw [hmapLen]; omega)
          rw [hnil, List.nil_append, hmapLen, Nat.add_sub_cancel_left,
            List.drop_succ_cons, List.drop_zero] at hd1
          exact hd1
        have hrestSnd := ih (Nat.succ_le_of_lt hik) hdropRest hcolTail
        exact .label l ks _ rest tailLbls [] (exe.sizeBefore i) bytes.size
          hpadSnd rfl (hg.symm.trans hsbPad) hlblAddr (hsbL ▸ hrestSnd)
  | @cons d rest rest' hpadRest ih =>
    have hi_lt : i < prog.length := by
      cases Nat.lt_or_ge i prog.length with
      | inl h => exact h
      | inr h => rw [List.drop_of_length_le h] at hdrop; cases hdrop
    have hdrop_cons : prog.drop i = prog[i] :: prog.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    rw [hdrop_cons] at hdrop
    injection hdrop with hdi hdrop'
    have hgi : prog[i]? = some d := by rw [List.getElem?_eq_getElem hi_lt, hdi]
    have hszBytes : bytes.size = exe.sizeBefore prog.length := href.1
    have hprogLen : exe.program.length = prog.length := by
      simp [exe, Kraken.LayoutSpec.apply, Kraken.Layout.apply]
    have hsbStep : exe.sizeBefore (i + 1) =
        exe.sizeBefore i + (mkX64V2Layout rc prog baseAddr).size d i := by
      have hs := Kraken.Executable.sizeBefore_succ exe
        (c := ⟨prog[i], (mkX64V2Layout rc prog baseAddr).size prog[i] i⟩)
        (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hi_lt]; rfl)
      rw [hs]; dsimp only; rw [← hdi]
    cases d with
    | label l =>
      simp only [collectLabelsFromDirs, bind, Except.bind] at hcol
      cases hg : lbls.get? l with
      | none => rw [hg] at hcol; cases hcol
      | some off =>
        rw [hg] at hcol; dsimp only at hcol
        cases hcolTail : collectLabelsFromDirs isGlobal lbls rest' with
        | error _ => rw [hcolTail] at hcol; cases hcol
        | ok tailLbls =>
          rw [hcolTail] at hcol; simp only [Except.ok.injEq] at hcol; subst hcol
          have hlEq := pass1Layout_label_eq_sizeBefore hp1 ha baseAddr i l hgi
          have hgetEq : lbls.get? l = lbls[l]? := rfl
          rw [hgetEq, hlEq, Option.some.injEq] at hg
          obtain ⟨hsmall, hu⟩ := hhu
          have hlblAddr : x64LabelsOf exe l = baseAddr + Int64.ofNat (exe.sizeBefore i) := by
            have h1 := x64V2Host_label_eq_addrOf_of_unique prog
              (mkX64V2Layout rc prog baseAddr) hsmall hu hgi
            rw [h1, Kraken.Executable.addrOf]; rfl
          have hsbL : exe.sizeBefore (i + 1) = exe.sizeBefore i := by
            dsimp only [Kraken.LayoutSpec.size] at hsbStep; omega
          have hrestSnd := ih (Nat.succ_le_of_lt hi_lt) hdrop' hcolTail
          exact .label l [] _ rest tailLbls [] (exe.sizeBefore i) bytes.size trivial rfl
            (by simpa using hg.symm) (by simpa using hlblAddr) (by simpa [hsbL] using hrestSnd)
    | byteArray a =>
      simp only [collectLabelsFromDirs] at hcol
      have hcur := href.2.2 i hi_lt; simp only [← hdi] at hcur
      have hsb1 : exe.sizeBefore (i + 1) = exe.sizeBefore i + a.size := hsbStep
      have hleB : exe.sizeBefore i + a.size ≤ bytes.size := by
        rw [← hsb1, hszBytes, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total _ (i + 1)
      exact .byteArray a rest subLbls [] (exe.sizeBefore i) bytes.size hleB hcur
        (hsb1 ▸ ih (Nat.succ_le_of_lt hi_lt) hdrop' hcol)
    | word n e =>
      simp only [collectLabelsFromDirs] at hcol
      have hcur := href.2.2 i hi_lt; simp only [← hdi] at hcur
      obtain ⟨wbs, hew, hext⟩ := hcur
      have hwlen : wbs.length = n := by
        unfold evalWordBytesX64 at hew; split at hew; · cases hew
        · cases hev : evalConstInt e with
          | error _ => rw [hev] at hew; cases hew
          | ok _ =>
            rw [hev] at hew; simp only [Option.some.injEq] at hew; rw [← hew, Int.toBytes_length]
      have hsb1 : exe.sizeBefore (i + 1) = exe.sizeBefore i + wbs.length := by
        dsimp only [Kraken.LayoutSpec.size] at hsbStep; omega
      have hleB : exe.sizeBefore i + wbs.length ≤ bytes.size := by
        rw [← hsb1, hszBytes, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total _ (i + 1)
      exact .word n e wbs rest subLbls [] (exe.sizeBefore i) bytes.size
        hew hleB (hwlen.symm ▸ hext) (hsb1 ▸ ih (Nat.succ_le_of_lt hi_lt) hdrop' hcol)
    | instr ins =>
      simp only [collectLabelsFromDirs] at hcol
      have hcur := href.2.2 i hi_lt; simp only [← hdi] at hcur
      let sz := (mkX64V2Layout rc prog baseAddr).size (.instr ins) i
      have hleB : exe.sizeBefore i + sz ≤ bytes.size := by
        rw [← hsbStep, hszBytes, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total _ (i + 1)
      have hinsSnd :
          X64RelocInstrSound bytes baseAddr (x64LabelsOf exe) (exe.sizeBefore i) ins sz none :=
        ⟨hcur.1, hcur.2.1, hleB, fun tail => by
          have h1 := hcur.2.2 tail
          dsimp only [CodeBlob.mkChecked, Kraken.Executable.addrOf] at h1; exact h1⟩
      exact .instrNoReloc ins sz rest subLbls [] (exe.sizeBefore i) bytes.size
        hinsSnd (hsbStep ▸ ih (Nat.succ_le_of_lt hi_lt) hdrop' hcol)

private theorem dirDefinedLabels_eq_definedLabels :
    ∀ dirs : _root_.Program, dirDefinedLabels dirs = _root_.Program.definedLabels dirs
  | [] => rfl
  | .label l :: rest => congrArg (l :: ·) (dirDefinedLabels_eq_definedLabels rest)
  | .byteArray _ :: rest | .word _ _ :: rest | .instr _ :: rest =>
    dirDefinedLabels_eq_definedLabels rest

private theorem dirsNopPadded_refl : ∀ dirs : _root_.Program, DirsNopPadded dirs dirs
  | [] => .nil
  | d :: rest => .cons d (dirsNopPadded_refl rest)

/-- **Full x86-64 ELF Lowering Soundness (`P1-11` / R94 `P1-9`, `<= std3`)**: covers BOTH closed
(`lm.relocs = []`) and relocated (`lm.relocs ≠ []`) modules, AND BOTH `loopAlign = false` and
`loopAlign = true`! Proves label uniqueness, in-bounds label offsets, and lockstep Intel XED
(`XedKrakenDecodeRel`) instruction, NOP-pad, data, and relocation soundness (including exact
`R_X86_64_PC32` trailing-immediate width pinning and full linker-patching `XedKrakenDecodeRel`
soundness across every `d32 : BitVec 32`) connecting `lm.bytes`, `lm.labels`, and `lm.relocs`
directly to `dirs`. -/
public theorem lowerDirectives_reloc_sound (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (bindLocal : Bool) (lm : ElfLoweredModule)
    (h : lowerDirectives globals dirs loopAlign bindLocal = .ok lm)
    (baseAddr : Int64) :
    (lm.labels.map (·.name)).Nodup ∧
    (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
    ∃ labels : Kraken.Label → Int64,
      (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      X64RelocDirsSound lm.bytes baseAddr labels dirs lm.labels lm.relocs 0 lm.bytes.size := by
  rcases lowerDirectives_cases globals dirs loopAlign bindLocal lm h with
    ⟨_, hno, _, rc, lbls, totalSz, isGlobal, hp1, ha, hcol⟩ |
    ⟨_, hno, _, rc, dirsAligned, lbls, totalSz, isGlobal, hpad, hp1, ha, hcol⟩ |
    ⟨_, _, isExtSym, itemsList, isNear, isLoopHdr, isGlobal, isSmallInner, labelsMap, codeEnd,
      hndDirs, hbuild, hszEq, hl⟩
  · obtain ⟨hhu, href, hnd, hmem, _⟩ := closed_labels_sound_core hp1 ha hcol baseAddr
    have hds := closed_dirs_to_relocDirsSound hp1 ha hhu href (dirsNopPadded_refl dirs)
      (Nat.zero_le _) rfl hcol
    rw [hno]
    refine ⟨hnd, fun lbl hlbl => let ⟨_, _, _, _, _, hle⟩ := hmem lbl hlbl; hle,
      x64LabelsOf ((mkX64V2Layout rc dirs baseAddr).apply dirs),
      fun lbl hlbl => let ⟨_, _, _, _, haddr, _⟩ := hmem lbl hlbl; haddr, ?_⟩
    simpa [Kraken.Executable.sizeBefore] using hds
  · obtain ⟨hhu, href, hnd, hmem, _⟩ := closed_labels_sound_core hp1 ha hcol baseAddr
    have hds := closed_dirs_to_relocDirsSound hp1 ha hhu href hpad (Nat.zero_le _) rfl hcol
    rw [hno]
    refine ⟨hnd, fun lbl hlbl => let ⟨_, _, _, _, _, hle⟩ := hmem lbl hlbl; hle,
      x64LabelsOf ((mkX64V2Layout rc dirsAligned baseAddr).apply dirsAligned),
      fun lbl hlbl => let ⟨_, _, _, _, haddr, _⟩ := hmem lbl hlbl; haddr, ?_⟩
    simpa [Kraken.Executable.sizeBefore] using hds
  · let labels : Kraken.Label → Int64 := fun sym =>
      match labelsMap.get? sym with
      | some off => baseAddr + Int64.ofNat off
      | none => baseAddr
    have hlbl : ∀ sym off, labelsMap.get? sym = some off →
        labels sym = baseAddr + Int64.ofNat off := by
      intro sym off hs; dsimp only [labels]; rw [hs]
    have hlenN : isNear.toList.length = itemsList.length := by
      simpa [Array.length_toList] using hszEq
    have hbuf0 : (ByteArray.emptyWithCapacity codeEnd).size = 0 := by
      change (Array.emptyWithCapacity codeEnd).size = 0; simp
    have ⟨hmap, hoffs, hds⟩ := lowerItemsAux_dirs_sound hlbl dirs itemsList isNear.toList
      (ByteArray.emptyWithCapacity codeEnd) lm.bytes lm.labels lm.relocs hbuild hlenN hl
    rw [hbuf0] at hds
    rw [dirDefinedLabels_eq_definedLabels] at hndDirs
    exact ⟨hmap ▸ hndDirs, fun lbl hlbl => (hoffs lbl hlbl).1, labels,
      fun lbl hlbl => (hoffs lbl hlbl).2, hds⟩

end LeanQbe.T.Amd64.AsmV2
