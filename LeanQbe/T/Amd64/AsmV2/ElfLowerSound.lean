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

open LeanQbe.T.Asm Kraken.X64

private theorem assembleX64With_refines_none {rc : RelaxChoices} {dirs : List Directive}
    {bytes : ByteArray} (ha : assembleX64With rc dirs none = .ok (CodeBlob.mkChecked .x86_64 bytes))
    (baseAddr : Int64) :
    let blob := CodeBlob.mkChecked .x86_64 bytes
    let layout := mkX64V2Layout rc dirs baseAddr
    let exe := layout.apply dirs
    (∃ hsmall : exe.sizeBefore dirs.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64V2Host dirs layout hsmall)) ∧
    CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf dirs layout blob := by
  rcases assembleX64With_refines ha baseAddr with ⟨_, _, hpl, _, _, _, hu, hrefProg⟩
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · exact ⟨hu, hrefProg⟩
  · cases hne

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
  obtain ⟨rc, ha⟩ := (lowerDirectives_sound globals dirs false bindLocal lm h).1 rfl hno
  exact ⟨rc, ha, assembleX64With_refines_none ha baseAddr⟩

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
  exact ⟨rc, dirsAligned, hpad, ha, assembleX64With_refines_none ha baseAddr⟩

/-- `brIdxAt` is additive in its accumulator argument. -/
public theorem brIdxAt_add :
    ∀ (dirs : List Directive) (i br : Nat), brIdxAt dirs i br = br + brIdxAt dirs i 0 := by
  intro dirs; induction dirs with
  | nil => intro _ _; exact (Nat.add_zero _).symm
  | cons d rest ih =>
    intro i br
    cases i with
    | zero => exact (Nat.add_zero _).symm
    | succ i =>
      dsimp only [brIdxAt]
      rw [ih i (brIdxStep d br), ih i (brIdxStep d 0)]
      cases d with
      | instr ins =>
        dsimp only [brIdxStep]
        cases isRelBranchInstr ins with
        | none => exact (Nat.add_zero _).symm ▸ (Nat.zero_add _).symm ▸ rfl
        | some _ =>
          dsimp only [Option.isSome]
          rw [ite_eq_left rfl, ite_eq_left rfl, Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc,
            Nat.add_assoc br]
      | _ => dsimp only [brIdxStep]; rw [Nat.zero_add]

/-- `ElfLower.countRelBranchesBefore` matches `Sound.brIdxAt` at every directive index `i`. -/
public theorem countRelBranchesBefore_eq_brIdxAt :
    ∀ (dirs : List Directive) (i : Nat), countRelBranchesBefore dirs i = brIdxAt dirs i 0 := by
  intro dirs; induction dirs with
  | nil => intro _; rfl
  | cons d rest ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      dsimp only [brIdxAt]
      rw [brIdxAt_add rest i (brIdxStep d 0), ← ih i]
      cases d with
      | instr _ => dsimp only [countRelBranchesBefore, brIdxStep]
      | _ => dsimp only [countRelBranchesBefore, brIdxStep]; rw [Nat.zero_add]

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
  exact ⟨rc, ha, fun i hi hp => countRelBranchesBefore_eq_brIdxAt dirs i ▸ hpin i hi hp,
    assembleX64With_refines_none ha baseAddr⟩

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
  exact ⟨rc, dirsAligned, hpad, ha,
    fun i hi hp => countRelBranchesBefore_eq_brIdxAt dirs i ▸ hpin i hi hp,
    assembleX64With_refines_none ha baseAddr⟩

/-! ## Closed-Module `lm.labels` Offset Soundness (`P1-11`) -/

private theorem xedKrakenDecodeRel_len_bounds {bs : List UInt8} {sz : Nat} {ins : Instr}
    {pc : Int64} {labels : Kraken.Label → Int64}
    (h : XedKrakenDecodeRel bs sz ins pc labels) : 1 ≤ sz ∧ sz ≤ 15 := by
  rcases h with ⟨x, hxd, hxm⟩
  have hlen : x.len = sz := hxm.1
  cases hxd with
  | mk _ _ _ _ hl1 hl15 _ => exact ⟨hlen ▸ hl1, hlen ▸ hl15⟩

private theorem pass1Aux_preserves_get {rc : RelaxChoices} :
    ∀ (rest : List Kraken.X64.Directive) (pc brIdx : Nat) (map lbls : Std.HashMap String Nat)
      (totalSz : Nat),
      pass1Aux rc rest pc brIdx map = .ok (lbls, totalSz) →
      ∀ s : String, map.contains s = true → lbls[s]? = map[s]? := by
  intro rest; induction rest with
  | nil => intro _ _ map lbls _ h _ _; dsimp only [pass1Aux] at h; cases h; rfl
  | cons d rest ih =>
    intro pc brIdx map lbls totalSz h s hs
    unfold pass1Aux at h; dsimp only [bind, Except.bind] at h
    cases d with
    | label l =>
      dsimp only at h
      by_cases hem : l.isEmpty = true; · simp [hem] at h
      by_cases hdup : map.contains l = true; · simp [hem, hdup] at h
      simp only [hem, hdup, Bool.false_eq_true, ↓reduceIte] at h
      cases hdbl : dirByteLen rc brIdx (.label l) with
      | error _ => rw [hdbl] at h; cases h
      | ok _ =>
        rw [hdbl] at h; dsimp only at h
        have hne : l ≠ s := fun heq => hdup (heq ▸ hs)
        have hgetIns : (map.insert l pc)[s]? = map[s]? := by
          rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne]; rfl
        have hcon' : (map.insert l pc).contains s = true := by
          rw [Std.HashMap.contains_eq_isSome_getElem?, hgetIns,
            ← Std.HashMap.contains_eq_isSome_getElem?]; exact hs
        exact (ih _ _ _ lbls totalSz h s hcon').trans hgetIns
    | byteArray _ | word _ _ | instr _ | align _ _ | nop _ | nops _ =>
      dsimp only at h
      cases hdbl : dirByteLen rc brIdx _ with
      | error _ => rw [hdbl] at h; cases h
      | ok _ => rw [hdbl] at h; dsimp only at h; exact ih _ _ map lbls totalSz h s hs

private theorem exe_sizeBefore_succ {rc : RelaxChoices} {prog : Program} {baseAddr : Int64}
    {i : Nat} (hi : i < prog.length) :
    let lay := mkX64V2Layout rc prog baseAddr
    let exe := lay.apply prog
    exe.sizeBefore (i + 1) = exe.sizeBefore i + lay.size prog[i] i := by
  intro lay exe
  exact Kraken.Executable.sizeBefore_succ exe (c := ⟨prog[i], lay.size prog[i] i⟩)
    (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hi]; rfl)

private theorem evalWordBytesX64_length {n : Nat} {e : ConstExpr} {wbs : List UInt8}
    (hew : evalWordBytesX64 n e = some wbs) : wbs.length = n := by
  dsimp only [evalWordBytesX64] at hew
  cases hc : (n != 1 && n != 2 && n != 4 && n != 8) with
  | true => rw [hc, ite_eq_left rfl] at hew; cases hew
  | false =>
    rw [hc, ite_eq_right Bool.false_ne_true] at hew
    cases hev : evalConstInt e with
    | error _ => rw [hev] at hew; cases hew
    | ok _ => rw [hev] at hew; cases hew; exact Int.toBytes_length _ _

private theorem pass1Aux_label_offset_eq {rc : RelaxChoices} (prog : Kraken.X64.Program)
    (baseAddr : Int64) (lbls : Std.HashMap String Nat) (totalSz : Nat) (out : ByteArray) :
    ∀ (rest : List Kraken.X64.Directive) (i brIdx : Nat) (map : Std.HashMap String Nat)
      (acc : ByteArray),
      i ≤ prog.length → rest = prog.drop i → brIdx = brIdxAt prog i 0 →
      pass1Aux rc rest (((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore i) brIdx map =
        .ok (lbls, totalSz) →
      emitProgAux rc (fun s => lbls[s]?) rest
        (((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore i) brIdx acc = .ok out →
      ∀ (k : Nat) (l : String), i ≤ k → prog[k]? = some (.label l) →
        lbls[l]? = some (((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore k) := by
  intro rest; induction rest with
  | nil =>
    intro i _ _ _ hi hdrop _ _ _ k l hik hk
    exact absurd (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1
      (Nat.le_trans (List.drop_eq_nil_iff.mp hdrop.symm) hik)) (Nat.lt_irrefl _)
  | cons d rest' ih =>
    intro i brIdx map acc hi hdrop hbr hp1 hem k l hik hk
    let layout := mkX64V2Layout rc prog baseAddr; let exe := layout.apply prog
    have hi_lt : i < prog.length := by
      cases Nat.lt_or_ge i prog.length with
      | inl h => exact h | inr h => rw [List.drop_of_length_le h] at hdrop; cases hdrop
    rw [List.drop_eq_getElem_cons hi_lt] at hdrop; injection hdrop with hdi hdrop'
    have hgi : prog[i]? = some d := by rw [List.getElem?_eq_getElem hi_lt, hdi]
    dsimp only [emitProgAux, bind, Except.bind] at hem
    cases hemit : encodeDirectiveAt rc (fun s => lbls[s]?) (exe.sizeBefore i) brIdx d with
    | error _ => rw [hemit] at hem; cases hem
    | ok resEm =>
      rw [hemit] at hem; dsimp only at hem; rcases resEm with ⟨bs, brEm⟩
      dsimp only [pass1Aux, bind, Except.bind] at hp1
      have hsb0 := exe_sizeBefore_succ (rc := rc) (baseAddr := baseAddr) hi_lt
      let dum : Kraken.Label → Int64 := fun s => (lbls[s]?).elim 0 Int64.ofNat
      have hdum : ∀ sym tpc, lbls[sym]? = some tpc → dum sym = 0 + Int64.ofNat tpc :=
        fun sym tpc hs => by dsimp only [dum]; rw [hs]; simp
      have hbr' : brEm = brIdxAt prog (i + 1) 0 := by
        rw [brIdxAt_succ prog i 0 hi_lt, ← hdi, ← hbr]
        cases d with
        | label _ | byteArray _ =>
          dsimp only [encodeDirectiveAt] at hemit; exact (Prod.mk.inj (Except.ok.inj hemit)).2.symm
        | word n e =>
          dsimp only [encodeDirectiveAt] at hemit
          cases hew : evalWordBytesX64 n e with
          | none => rw [hew] at hemit; cases hemit
          | some _ => rw [hew] at hemit; exact (Prod.mk.inj (Except.ok.inj hemit)).2.symm
        | align _ _ | nop _ | nops _ => dsimp only [encodeDirectiveAt] at hemit; cases hemit
        | instr ins => exact dirByteLen_brIdx (encodeDirectiveAt_instr_sound 0 hdum hemit).1.1
      have hstep : ∀ {bs' br' map'}, k ≠ i →
          exe.sizeBefore (i + 1) = exe.sizeBefore i + bs'.length →
          pass1Aux rc rest' (exe.sizeBefore i + bs'.length) br' map' = .ok (lbls, totalSz) →
          emitProgAux rc (fun s => lbls[s]?) rest' (exe.sizeBefore i + bs'.length) br'
            (pushBytes acc bs') = .ok out → br' = brIdxAt prog (i + 1) 0 →
          lbls[l]? = some (exe.sizeBefore k) := fun hki hsb hp' he' hb' =>
        ih (i + 1) _ _ _ (Nat.succ_le_of_lt hi_lt) hdrop' hb' (hsb ▸ hp') (hsb ▸ he') k l
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hik (Ne.symm hki))) hk
      cases d with
      | label l0 =>
        dsimp only [encodeDirectiveAt] at hemit
        rcases Prod.mk.inj (Except.ok.inj hemit) with ⟨rfl, rfl⟩
        dsimp only at hp1
        by_cases hem0 : l0.isEmpty = true; · simp [hem0] at hp1
        by_cases hdup : map.contains l0 = true; · simp [hem0, hdup] at hp1
        simp only [hem0, hdup, Bool.false_eq_true, ↓reduceIte] at hp1
        rw [show dirByteLen rc brIdx (.label l0) = .ok (0, brIdx) from by
          dsimp only [dirByteLen]; rw [ite_eq_right hem0]] at hp1
        dsimp only at hp1
        have hsb : exe.sizeBefore (i + 1) = exe.sizeBefore i + ([] : List UInt8).length := by
          change exe.sizeBefore (i + 1) = exe.sizeBefore i + 0; rw [hsb0, ← hdi]; rfl
        by_cases hki : k = i
        · subst hki; rw [hgi] at hk; cases hk
          have hcon : (map.insert l (exe.sizeBefore k)).contains l = true := by
            rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert]; simp
          simpa [Std.HashMap.getElem?_insert] using
            pass1Aux_preserves_get rest' _ _ _ lbls totalSz hp1 l hcon
        · exact hstep hki hsb hp1 hem hbr'
      | byteArray a =>
        dsimp only [encodeDirectiveAt] at hemit
        rcases Prod.mk.inj (Except.ok.inj hemit) with ⟨rfl, rfl⟩
        dsimp only at hp1
        have hlen : a.data.toList.length = a.size := Array.length_toList
        rw [show dirByteLen rc brIdx (.byteArray a) = .ok (a.size, brIdx) from rfl] at hp1
        dsimp only at hp1; rw [← hlen] at hp1
        exact hstep (fun heq => by subst heq; rw [hgi] at hk; cases hk)
          (by rw [hsb0, ← hdi, hlen]; rfl) hp1 hem hbr'
      | word n e =>
        dsimp only [encodeDirectiveAt] at hemit
        cases hew : evalWordBytesX64 n e with
        | none => rw [hew] at hemit; cases hemit
        | some wbs =>
          rw [hew] at hemit; rcases Prod.mk.inj (Except.ok.inj hemit) with ⟨rfl, rfl⟩
          dsimp only at hp1
          rw [show dirByteLen rc brIdx (.word n e) = .ok (wbs.length, brIdx) from by
            dsimp only [dirByteLen]; rw [hew]] at hp1
          dsimp only at hp1
          have hsb : exe.sizeBefore (i + 1) = exe.sizeBefore i + wbs.length := by
            rw [hsb0, ← hdi]; dsimp only [Kraken.LayoutSpec.size]; rw [evalWordBytesX64_length hew]
          exact hstep (fun heq => by subst heq; rw [hgi] at hk; cases hk) hsb hp1 hem hbr'
      | align _ _ | nop _ | nops _ => dsimp only [encodeDirectiveAt] at hemit; cases hemit
      | instr ins =>
        dsimp only at hp1
        have hst := (encodeDirectiveAt_instr_sound 0 hdum hemit).1
        rw [hst.1] at hp1; dsimp only at hp1
        have hlaySz : layout.size (.instr ins) i = bs.length := by
          change v2InstrSize rc prog i = bs.length; dsimp only [v2InstrSize]
          rw [hgi]; dsimp only; rw [← hbr, hst.1]; simp [Nat.ne_of_gt hst.2.1]
        exact hstep (fun heq => by subst heq; rw [hgi] at hk; cases hk)
          (by rw [hsb0, ← hdi, hlaySz]) hp1 hem hbr'

private theorem pass1Layout_label_eq_sizeBefore {rc : RelaxChoices} {prog : Kraken.X64.Program}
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
    cases hbig : (!decide (totalSz < 2 ^ 64)) with
    | true => rw [hbig, ite_eq_left rfl] at ha; cases ha
    | false =>
      rw [hbig, ite_eq_right Bool.false_ne_true] at ha
      cases hem : emitProgAux rc (fun s => lbls[s]?) prog 0 0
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
        ∃ lbl ∈ out, lbl.name = l ∧ lbls.get? l = some lbl.offset) := by
  intro dirs; induction dirs with
  | nil =>
    intro out h; dsimp only [collectLabelsFromDirs] at h; cases h
    exact ⟨rfl, (fun _ hm => nomatch hm), (fun _ _ hk => nomatch hk)⟩
  | cons d rest ih =>
    intro out h; cases d with
    | label l =>
      dsimp only [collectLabelsFromDirs, bind, Except.bind] at h
      cases hg : lbls.get? l with | none => rw [hg] at h; cases h | some off =>
      rw [hg] at h; dsimp only at h
      cases htail : collectLabelsFromDirs isGlobal lbls rest with
      | error _ => rw [htail] at h; cases h
      | ok tail =>
        rw [htail] at h; dsimp only at h; cases h
        obtain ⟨hmap, hmem, hrev⟩ := ih tail htail
        refine ⟨congrArg (l :: ·) hmap, fun lbl hlbl => ?_, fun k nm hk => ?_⟩
        · rcases List.mem_cons.mp hlbl with rfl | hrest
          · exact ⟨hg, 0, Nat.zero_lt_succ _, rfl⟩
          · obtain ⟨hg', k, hk, hgk⟩ := hmem lbl hrest
            exact ⟨hg', k + 1, Nat.succ_lt_succ hk, hgk⟩
        · cases k with
          | zero => cases hk; exact ⟨_, List.mem_cons_self, rfl, hg⟩
          | succ k' =>
            obtain ⟨lbl, hlbl, hnm, hg'⟩ := hrev k' nm hk
            exact ⟨lbl, List.mem_cons_of_mem _ hlbl, hnm, hg'⟩
    | byteArray _ | word _ _ | instr _ | align _ _ | nop _ | nops _ =>
      dsimp only [collectLabelsFromDirs] at h
      obtain ⟨hmap, hmem, hrev⟩ := ih out h
      refine ⟨hmap, fun lbl hlbl => let ⟨hg, k, hk, hgk⟩ := hmem lbl hlbl;
        ⟨hg, k + 1, Nat.succ_lt_succ hk, hgk⟩, fun k nm hk => by
        cases k with | zero => cases hk | succ k' => exact hrev k' nm hk⟩

private theorem closed_labels_sound_core {rc : RelaxChoices} {prog : Kraken.X64.Program}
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
  obtain ⟨⟨hsmall, hu⟩, hrefProg⟩ := assembleX64With_refines_none ha baseAddr
  have hlEq := pass1Layout_label_eq_sizeBefore hp1 ha baseAddr
  obtain ⟨hmap, hmem, hrev⟩ := collectLabelsFromDirs_spec isGlobal lbls prog outLbls hcol
  have hndProg : (_root_.Program.definedLabels prog).Nodup := by
    suffices ∀ (xs : List Kraken.X64.Directive),
        (∀ (i j : Nat) (l : String), xs[i]? = some (Kraken.Directive.label l) →
          xs[j]? = some (Kraken.Directive.label l) → i = j) →
        (_root_.Program.definedLabels xs).Nodup from this prog fun i j l hi hj => hu i j l hi hj
    intro xs; induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons d rest ih =>
      intro huniq; cases d with
      | label l =>
        simp only [_root_.Program.definedLabels, List.filterMap_cons, List.nodup_cons]
        refine ⟨fun hmemL => ?_,
          ih fun i j nm hi hj => Nat.succ.inj (huniq (i + 1) (j + 1) nm hi hj)⟩
        obtain ⟨d', hd', hd'eq⟩ := List.mem_filterMap.mp hmemL
        cases d' with
        | label _ =>
          cases hd'eq; obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hd'
          exact nomatch huniq 0 (j + 1) l rfl
            (by rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, hgj])
        | _ => cases hd'eq
      | byteArray _ | word _ _ | instr _ | align _ _ | nop _ | nops _ =>
        exact ih fun i j nm hi hj => Nat.succ.inj (huniq (i + 1) (j + 1) nm hi hj)
  have hszBytes : bytes.size =
      ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore prog.length := hrefProg.1
  refine ⟨⟨hsmall, hu⟩, hrefProg, hmap ▸ hndProg, ?_, ?_⟩
  · intro lbl hlbl
    obtain ⟨hg, k, hk, hgk⟩ := hmem lbl hlbl
    have hg : ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore k = lbl.offset :=
      Option.some.inj ((hlEq k lbl.name hgk).symm.trans hg)
    have haddr := x64V2Host_label_eq_addrOf_of_unique prog (mkX64V2Layout rc prog baseAddr)
      hsmall hu hgk
    have hle : ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore k ≤
        ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore prog.length := by
      have hpl : (((mkX64V2Layout rc prog baseAddr).apply prog).program).length = prog.length := by
        simp [Kraken.LayoutSpec.apply, Kraken.Layout.apply]
      rw [← hpl]; exact Kraken.Executable.sizeBefore_le_total _ k
    refine ⟨k, hk, hgk, hg, by rw [haddr, Kraken.Executable.addrOf, hg]; rfl,
      by rw [← hg, hszBytes]; exact hle⟩
  · intro k l hk
    obtain ⟨lbl, hlbl, hnm, hg⟩ := hrev k l hk
    exact ⟨lbl, hlbl, hnm, (Option.some.inj ((hlEq k l hk).symm.trans hg)).symm⟩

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
        (let p := nopWidths k; .regular p.1 p.2 .nop) (baseAddr + Int64.ofNat pc) labels) ∧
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
  have hoff4LeB : off + 4 ≤ bytes.size := Nat.le_trans hhi hsz
  have hoffLeB : off ≤ bytes.size := Nat.le_trans (Nat.le_add_right off 4) hoff4LeB
  have hoffSub4 : off - pc + 4 ≤ sz :=
    Nat.le_of_add_le_add_left (by rw [← Nat.add_assoc, Nat.add_sub_of_le hle]; exact hhi)
  have hoffSubLe : off - pc ≤ sz := Nat.le_trans (Nat.le_add_right _ 4) hoffSub4
  have hlenExt : (bytes.extract pc (pc + sz)).data.toList.length = sz := by
    rw [Array.length_toList]; change (bytes.extract pc (pc + sz)).size = sz
    rw [ByteArray.size_extract, Nat.min_eq_left hsz, Nat.add_sub_cancel_left]
  have hlenSpl : (spliceU32LE bytes.data.toList off d32).length = bytes.size := by
    rw [spliceU32LE, List.length_append, List.length_append, List.length_take, List.length_drop,
      hlenB, hlenU, Nat.min_eq_left hoffLeB, Nat.add_sub_of_le hoff4LeB]
  have hlenRhs :
      (spliceU32LE (bytes.extract pc (pc + sz)).data.toList (off - pc) d32).length = sz := by
    rw [spliceU32LE, List.length_append, List.length_append, List.length_take, List.length_drop,
      hlenExt, hlenU, Nat.min_eq_left hoffSubLe, Nat.add_sub_of_le hoffSub4]
  have hlenLhs : (((spliceU32LE bytes.data.toList off d32).drop pc).take sz).length = sz := by
    rw [List.length_take, List.length_drop, hlenSpl,
      Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm sz pc ▸ hsz))]
  apply List.ext_getElem (hlenLhs.trans hlenRhs.symm)
  intro i hi1 _
  have hlTk : (bytes.data.toList.take off).length = off := by
    rw [List.length_take, hlenB, Nat.min_eq_left hoffLeB]
  have hlTk2 : ((bytes.data.toList.drop pc).take sz |>.take (off - pc)).length = off - pc := by
    rw [List.length_take, List.length_take, List.length_drop, hlenB,
      Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm sz pc ▸ hsz)), Nat.min_eq_left hoffSubLe]
  rw [List.getElem_take, List.getElem_drop]
  simp only [spliceU32LE, byteArray_toList_extract, Nat.add_sub_cancel_left]
  by_cases h1 : i < off - pc
  · have hpi : pc + i < off := by
      have := Nat.add_lt_add_left h1 pc; rwa [Nat.add_sub_of_le hle] at this
    have hpi4 : pc + i < off + 4 := Nat.lt_of_lt_of_le hpi (Nat.le_add_right _ _)
    have h14 : i < off - pc + 4 := Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    rw [List.getElem_append_left (by rw [List.length_append, hlTk, hlenU]; exact hpi4),
        List.getElem_append_left (by rw [hlTk]; exact hpi),
        List.getElem_append_left (by rw [List.length_append, hlTk2, hlenU]; exact h14),
        List.getElem_append_left (by rw [hlTk2]; exact h1)]
    simp only [List.getElem_take, List.getElem_drop]
  · have hge1 : off - pc ≤ i := Nat.not_lt.mp h1
    have hgeP : off ≤ pc + i := by
      have := Nat.add_le_add_left hge1 pc; rwa [Nat.add_sub_of_le hle] at this
    by_cases h2 : i < off - pc + 4
    · have hpi4 : pc + i < off + 4 := by
        have := Nat.add_lt_add_left h2 pc; rwa [← Nat.add_assoc, Nat.add_sub_of_le hle] at this
      rw [List.getElem_append_left (by rw [List.length_append, hlTk, hlenU]; exact hpi4),
          List.getElem_append_right (by rw [hlTk]; exact hgeP),
          List.getElem_append_left (by rw [List.length_append, hlTk2, hlenU]; exact h2),
          List.getElem_append_right (by rw [hlTk2]; exact hge1)]
      congr 1; rw [hlTk, hlTk2]
      calc pc + i - off = pc + i - (pc + (off - pc)) := by rw [Nat.add_sub_of_le hle]
        _ = i - (off - pc) := Nat.add_sub_add_left pc i (off - pc)
    · have hge2 : off - pc + 4 ≤ i := Nat.not_lt.mp h2
      have hgeP4 : off + 4 ≤ pc + i := by
        have := Nat.add_le_add_left hge2 pc; rwa [← Nat.add_assoc, Nat.add_sub_of_le hle] at this
      rw [List.getElem_append_right (by rw [List.length_append, hlTk, hlenU]; exact hgeP4),
          List.getElem_append_right (by rw [List.length_append, hlTk2, hlenU]; exact hge2)]
      simp only [List.getElem_drop, List.getElem_take]; congr 1
      rw [List.length_append, List.length_append, hlTk, hlTk2, hlenU,
        Nat.add_sub_of_le hgeP4, Nat.add_sub_of_le hge2]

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
  dsimp only [alignPadForLabel, fullLoopAlignPadLen, alignPadLen, entryAlignPadLen]
  cases isLoopHdr l <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact Nat.zero_le _
  cases LeanQbe.T.PrintAlignCommon.isLocalLabel l <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases h0 : (pc % 16 == 0) = true
    · rw [ite_eq_left h0]; exact Nat.zero_le _
    · rw [ite_eq_right h0]; exact Nat.le_trans (Nat.sub_le 16 _) (by decide)
  cases isSmallInner l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    by_cases h0 : (pc % 32 == 0) = true
  · rw [ite_eq_left h0]; exact Nat.zero_le _
  · rw [ite_eq_right h0]
    by_cases h12 : 32 - pc % 32 ≤ 12
    · rw [ite_eq_left h12]; exact Nat.le_trans h12 (by decide)
    · rw [ite_eq_right h12]; exact Nat.zero_le _
  · rw [ite_eq_left h0]; exact Nat.zero_le _
  · rw [ite_eq_right h0]
    exact Nat.sub_le_sub_left (Nat.pos_of_ne_zero fun h => h0 (beq_iff_eq.mpr h)) 32

private theorem encodeNopOne_eq_packet {k : Nat} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∃ pkt, encodeNopPacket k = .ok pkt ∧ encodePacket pkt = encodeNopOne k ∧
      (encodeNopOne k).length = k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact absurd hk1 (by decide)
  all_goals first
    | exact ⟨_, rfl, rfl, rfl⟩
    | exact absurd (Nat.le_trans (Nat.le_add_left 10 m) hk9) (by decide)

private theorem list_take_append_exact {α : Type} (xs ys : List α) {n : Nat} (hn : xs.length = n) :
    (xs ++ ys).take n = xs := by
  subst hn; rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem list_drop_append_exact {α : Type} (xs ys : List α) {n : Nat} (hn : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  subst hn; rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

private theorem nopPad_sound_of_slice (bytes : ByteArray) (baseAddr : Int64)
    (labels : Kraken.Label → Int64) :
    ∀ (ks : List Nat) (pc : Nat),
      (∀ k ∈ ks, 1 ≤ k ∧ k ≤ 9) → pc + ks.sum ≤ bytes.size →
      (bytes.extract pc (pc + ks.sum)).data.toList = ks.flatMap encodeNopOne →
      X64NopPadSound bytes baseAddr labels pc ks := by
  intro ks; induction ks with
  | nil => intro _ _ _ _; exact trivial
  | cons k rest ih =>
    intro pc hks hle hext
    have ⟨hk1, hk9⟩ := hks k List.mem_cons_self
    obtain ⟨pkt, hpkt, hbytesEq, hkLen⟩ := encodeNopOne_eq_packet hk1 hk9
    have hext' : (bytes.extract pc (pc + (k + rest.sum))).data.toList =
        encodeNopOne k ++ rest.flatMap encodeNopOne := by
      simpa [List.sum_cons, List.flatMap_cons] using hext
    have hext1 : (bytes.extract pc (pc + k)).data.toList = encodeNopOne k := by
      have h2 := congrArg (List.take k) hext'
      rw [list_take_append_exact _ _ hkLen, byteArray_toList_extract, List.take_take,
        Nat.add_sub_cancel_left, Nat.min_eq_left (Nat.le_add_right k rest.sum)] at h2
      rw [byteArray_toList_extract, Nat.add_sub_cancel_left]; exact h2
    have hext2 :
        (bytes.extract (pc + k) (pc + k + rest.sum)).data.toList = rest.flatMap encodeNopOne := by
      have h2 := congrArg (List.drop k) hext'
      rw [list_drop_append_exact _ _ hkLen, byteArray_toList_extract, List.drop_take,
        List.drop_drop, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h2
      rw [byteArray_toList_extract, Nat.add_sub_cancel_left]; exact h2
    have hdec : ∀ tail : List UInt8,
        XedKrakenDecodeRel ((bytes.extract pc (pc + k)).data.toList ++ tail) k
          (let p := nopWidths k; .regular p.1 p.2 .nop) (baseAddr + Int64.ofNat pc) labels :=
      fun tail => by
        have hd := encodeNonBranchPacket_sound (pc := baseAddr + Int64.ofNat pc) (labels := labels)
          tail (show encodeNonBranchPacket (fun _ _ => .error "nop")
            (.regular (nopWidths k).1 (nopWidths k).2 .nop) = .ok pkt from by
              rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
                first | exact hpkt | omega) (fun _ _ hr => nomatch hr)
        rw [hbytesEq, hkLen] at hd; rwa [hext1]
    have hle' : pc + k + rest.sum ≤ bytes.size := by rwa [Nat.add_assoc]
    exact ⟨hk1, hk9, Nat.le_trans (Nat.le_add_right _ _) hle', hdec,
      ih (pc + k) (fun j hj => hks j (List.mem_cons_of_mem _ hj)) hle' hext2⟩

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
  unfold isRelBranchInstr at h; split at h
  · rename_i cc0 l0
    by_cases hem : l0.isEmpty = true
    · rw [ite_eq_left hem] at h; cases h
    · rw [ite_eq_right hem] at h
      simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Bool.eq_false_iff.mpr hem, Or.inl ⟨rfl, rfl⟩⟩
  · rename_i c
    cases hel : extractRelLabel? c with
    | none =>
      rw [hel] at h; dsimp only at h
      cases hev : evalConstInt c <;> (rw [hev] at h; cases h)
    | some l0 =>
      rw [hel] at h; dsimp only at h
      by_cases hem : l0.isEmpty = true
      · rw [ite_eq_left hem] at h; cases h
      · rw [ite_eq_right hem] at h
        simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq] at h
        rcases h with ⟨rfl, _, rfl⟩; exact ⟨Bool.eq_false_iff.mpr hem, Or.inr ⟨rfl, c, hel, rfl⟩⟩
  · cases h

private theorem isRelCallInstr_inl_elim {ins : Instr} {sym : String}
    (h : isRelCallInstr ins = some (.ok (.inl sym))) :
    sym.isEmpty = false ∧
    ∃ disp, extractRelLabel? disp = some sym ∧ ins = .regular .W64 .W64 (.call (.rel disp)) := by
  unfold isRelCallInstr at h; split at h
  · rename_i c
    cases hel : extractRelLabel? c with
    | none =>
      rw [hel] at h; dsimp only at h
      cases hev : evalConstInt c <;> (rw [hev] at h; cases h)
    | some l0 =>
      rw [hel] at h; dsimp only at h
      by_cases hem : l0.isEmpty = true
      · rw [ite_eq_left hem] at h; cases h
      · rw [ite_eq_right hem] at h
        simp only [Option.some.injEq, Except.ok.injEq, Sum.inl.injEq] at h
        subst h; exact ⟨Bool.eq_false_iff.mpr hem, c, hel, rfl⟩
  · cases h

private theorem int64_pc_add_delta_local (baseAddr : Int64) (curPc sz tpc : Nat) (d32 : BitVec 32)
    (hse : d32.signExtend 64 = BitVec.ofInt 64 ((tpc : Int) - ((curPc + sz : Nat) : Int))) :
    baseAddr + Int64.ofNat curPc + Int64.ofNat sz + Int64.ofBitVec (d32.signExtend 64) =
      baseAddr + Int64.ofNat tpc := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_add, Int64.toBitVec_add, Int64.toBitVec_add,
    Int64.toBitVec_ofBitVec, hse, Int64.toBitVec_ofNat', Int64.toBitVec_ofNat',
    Int64.toBitVec_ofNat', Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg,
    BitVec.add_assoc baseAddr.toBitVec, ← BitVec.ofNat_add, BitVec.add_assoc baseAddr.toBitVec,
    BitVec.add_comm (BitVec.ofNat 64 (curPc + sz)), BitVec.sub_add_cancel]

private theorem int64_pc_add_sz_eq_off_sub_addend (baseAddr : Int64) (pc sz tlen : Nat)
    (h4t : 4 + tlen ≤ sz) :
    baseAddr + Int64.ofNat pc + Int64.ofNat sz =
      baseAddr + Int64.ofNat (pc + (sz - 4 - tlen)) - Int64.ofInt (-((4 + tlen : Nat) : Int)) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub, Int64.toBitVec_ofNat', Int64.toBitVec_ofInt,
    BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_neg, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsum : pc + (sz - 4 - tlen) + (4 + tlen) = pc + sz := by
    rw [Nat.add_assoc, ← Nat.sub_add_eq, Nat.sub_add_cancel h4t]
  rw [hsum]

private theorem checkSignedBits_32_toInt (name : String) (d32 : BitVec 32) :
    checkSignedBits name 32 d32.toInt = .ok d32 := by
  unfold checkSignedBits; dsimp only
  have hlo : -(2147483648 : Int) ≤ d32.toInt := by have := d32.le_toInt; simpa using this
  have hhi : d32.toInt < 2147483648 := by have := d32.toInt_lt; simpa using this
  rw [show (-(Int.ofNat (1 <<< (32 - 1))) : Int) = -2147483648 by decide,
    show (Int.ofNat ((1 <<< (32 - 1)) - 1) : Int) = 2147483647 by decide]
  have hcond : (d32.toInt < -2147483648 || d32.toInt > 2147483647) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Int.not_lt.mpr hlo, Int.not_lt.mpr (Int.le_of_lt_add_one hhi)⟩
  rw [hcond, ite_eq_right Bool.false_ne_true]
  exact congrArg Except.ok (BitVec.ofInt_toInt (x := d32))

private theorem bitVec_ofInt_64_toInt_32 (d32 : BitVec 32) :
    BitVec.ofInt 64 d32.toInt = d32.signExtend 64 := by
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le
    (Int.le_trans (by decide : -((2 ^ 64 : Nat) / 2 : Int) ≤ -(2 ^ 31 : Int))
      (by have := d32.le_toInt; simpa using this))
    (Int.lt_of_lt_of_le (by have := d32.toInt_lt; simpa using this)
      (by decide : (2 ^ 31 : Int) ≤ (((2 ^ 64 : Nat) + 1) / 2 : Int)))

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
      · cases hc : checkSignedBits "idxOnly disp32" 32 _ <;>
          simp only [hc] at h ⊢ <;> (cases h; try rfl)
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
private abbrev PatchOk (d32 : BitVec 32) (pkt : EncPacket)
    (e0 e1 : Except String EncPacket) : Prop :=
  e0 = .ok pkt → e1 = .ok (patchPktRipRel d32 pkt)
private theorem po_err {d32 pkt msg} : PatchOk d32 pkt (.error msg) (.error msg) :=
  fun h => nomatch h
private theorem po_ok_reg {d32 pkt ic sp ops sr r3 rg im} :
    PatchOk d32 pkt
      (.ok { iclass := ic, spine := sp, opcodes := ops, srm? := sr,
             modrm? := some (r3, .reg rg), imm := im })
      (.ok { iclass := ic, spine := sp, opcodes := ops, srm? := sr,
             modrm? := some (r3, .reg rg), imm := im }) := fun h => by cases h; rfl
private theorem po_ok_none {d32 pkt ic sp ops sr im} :
    PatchOk d32 pkt
      (.ok { iclass := ic, spine := sp, opcodes := ops, srm? := sr, modrm? := none, imm := im })
      (.ok { iclass := ic, spine := sp, opcodes := ops, srm? := sr, modrm? := none, imm := im }) :=
  fun h => by cases h; rfl
private theorem po_guard {d32 pkt} {b : Bool} {msg : String} {f g : Except String EncPacket}
    (hf : PatchOk d32 pkt f g) :
    PatchOk d32 pkt (if b = true then .error msg else f)
      (if b = true then .error msg else g) := by cases b; exact hf; exact po_err
private theorem po_ite {d32 pkt} {b : Bool} {f1 g1 f2 g2 : Except String EncPacket}
    (ht : PatchOk d32 pkt f1 g1) (hf : PatchOk d32 pkt f2 g2) :
    PatchOk d32 pkt (if b = true then f1 else f2) (if b = true then g1 else g2) := by
  cases b; exact hf; exact ht
private theorem po_bind {α : Type} {d32 pkt} {x : Except String α}
    {f g : α → Except String EncPacket} (hf : ∀ a, PatchOk d32 pkt (f a) (g a)) :
    PatchOk d32 pkt (Except.bind x f) (Except.bind x g) := by
  cases x with | error _ => exact po_err | ok a => exact hf a

private theorem pmRip
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {sym : String} {d32 : BitVec 32} {pkt : EncPacket}
    (hmk : PatchOk d32 pkt (mk (resRipZeroFor sym)) (mk (resRipConstFor sym d32))) :
    PatchOk d32 pkt (withRipEst mk (resRipZeroFor sym))
      (withRipEst mk (resRipConstFor sym d32)) := by
  intro h; unfold withRipEst at h ⊢; dsimp only [bind, Except.bind] at h ⊢
  cases h0 : mk (fun _ _ => .ok 0#32) with
  | error _ => rw [h0] at h; cases h
  | ok _ => rw [h0] at h; exact hmk h
private theorem pmRipMap {α : Type} {sym : String} {d32 : BitVec 32}
    {res : (Nat → ConstExpr → Except String (BitVec 32)) → Except String α}
    {pf : α → α} {mk : α → EncPacket} {pkt : EncPacket}
    (hres : ∀ x, res (resRipZeroFor sym) = .ok x → res (resRipConstFor sym d32) = .ok (pf x))
    (hmk : ∀ x, mk (pf x) = patchPktRipRel d32 (mk x)) :
    PatchOk d32 pkt (withRipEst (fun rr => do let x ← res rr; .ok (mk x)) (resRipZeroFor sym))
      (withRipEst (fun rr => do let x ← res rr; .ok (mk x)) (resRipConstFor sym d32)) := by
  refine pmRip fun hp => ?_; dsimp only [bind, Except.bind] at hp ⊢
  cases hr : res (resRipZeroFor sym) with
  | error _ => rw [hr] at hp; cases hp
  | ok x =>
    rw [hr] at hp; cases hp; rw [hres x hr]; dsimp only; exact congrArg Except.ok (hmk x)
private theorem pmMem {sym : String} {d32 : BitVec 32} {a : AddrExpr} {ic : String}
    {sp : MemAddr → Spine} {ops : List UInt8} {r3 : BitVec 3} {im : Imm} {pkt : EncPacket}
    (hsp : ∀ ma, sp (patchMemAddr d32 ma) = sp ma := by
      intro ma; try simp only [addrRexXB_patchMemAddr, mkLegacySpine_patchMem, rmRexXB_patchRm,
        rmNeed8_patchRm]) :
    PatchOk d32 pkt
      (withRipEst (fun rr => resolveMemAddr rr 0 a >>= fun ma => .ok
        { iclass := ic, spine := sp ma, opcodes := ops, modrm? := some (r3, .mem ma), imm := im })
        (resRipZeroFor sym))
      (withRipEst (fun rr => resolveMemAddr rr 0 a >>= fun ma => .ok
        { iclass := ic, spine := sp ma, opcodes := ops, modrm? := some (r3, .mem ma), imm := im })
        (resRipConstFor sym d32)) :=
  pmRipMap (fun _ hm => resolveMemAddr_patchRipRel hm)
    (fun ma => by simp only [patchPktRipRel, Option.map_some, patchRm, hsp ma])
private theorem pmMemS {scale : Nat} {sym : String} {d32 : BitVec 32} {a : AddrExpr} {ic : String}
    {sp : MemAddr → Spine} {ops : List UInt8} {r3 : BitVec 3} {im : Imm} {pkt : EncPacket}
    (hsp : ∀ ma, sp (patchMemAddr d32 ma) = sp ma := by
      intro ma; try simp only [addrRexXB_patchMemAddr]) :
    PatchOk d32 pkt
      (withRipEst (fun rr => resolveMemAddrScaled scale rr 0 a >>= fun ma => .ok
        { iclass := ic, spine := sp ma, opcodes := ops, modrm? := some (r3, .mem ma), imm := im })
        (resRipZeroFor sym))
      (withRipEst (fun rr => resolveMemAddrScaled scale rr 0 a >>= fun ma => .ok
        { iclass := ic, spine := sp ma, opcodes := ops, modrm? := some (r3, .mem ma), imm := im })
        (resRipConstFor sym d32)) :=
  pmRipMap (fun _ hm => resolveMemAddrScaled_patchRipRel hm)
    (fun ma => by simp only [patchPktRipRel, Option.map_some, patchRm, hsp ma])
private theorem pmRm {sym : String} {d32 : BitVec 32} {w : Width} {s : RegOrMem w} {ic : String}
    {sp : Rm → Spine} {ops : List UInt8} {r3 : BitVec 3} {im : Imm} {pkt : EncPacket}
    (hsp : ∀ rm, sp (patchRm d32 rm) = sp rm := by
      intro rm; try simp only [mkLegacySpine_patchRm, rmRexXB_patchRm, rmNeed8_patchRm]) :
    PatchOk d32 pkt
      (withRipEst (fun rr => resolveRm rr 0 s >>= fun srm => .ok
        { iclass := ic, spine := sp srm, opcodes := ops, modrm? := some (r3, srm), imm := im })
        (resRipZeroFor sym))
      (withRipEst (fun rr => resolveRm rr 0 s >>= fun srm => .ok
        { iclass := ic, spine := sp srm, opcodes := ops, modrm? := some (r3, srm), imm := im })
        (resRipConstFor sym d32)) :=
  pmRipMap (fun _ hm => resolveRm_patchRipRel hm)
    (fun rm => by simp only [patchPktRipRel, Option.map_some, hsp rm])
private theorem mem_bind_ok {sym : String} {d32 : BitVec 32} {a : AddrExpr}
    {f : MemAddr → Except String EncPacket} {pkt : EncPacket}
    (hf : ∀ ma, PatchOk d32 pkt (f ma) (f (patchMemAddr d32 ma))) :
    PatchOk d32 pkt (resolveMemAddr (resRipZeroFor sym) 0 a >>= f)
      (resolveMemAddr (resRipConstFor sym d32) 0 a >>= f) := by
  intro h; cases hm : resolveMemAddr (resRipZeroFor sym) 0 a with
  | error _ => rw [hm] at h; cases h
  | ok ma => rw [hm] at h; rw [resolveMemAddr_patchRipRel hm]; exact hf ma h
private theorem rm_bind_ok {sym : String} {d32 : BitVec 32} {w : Width} {rm : RegOrMem w}
    {f g : Rm → Except String EncPacket} {pkt : EncPacket}
    (hf : ∀ r, PatchOk d32 pkt (f r) (g (patchRm d32 r))) :
    PatchOk d32 pkt (resolveRm (resRipZeroFor sym) 0 rm >>= f)
      (resolveRm (resRipConstFor sym d32) 0 rm >>= g) := by
  intro h; cases hr : resolveRm (resRipZeroFor sym) 0 rm with
  | error _ => rw [hr] at h; cases h
  | ok r => rw [hr] at h; rw [resolveRm_patchRipRel hr]; exact hf r h
private theorem encodeMovups_patchRipRel (sym : String) (d32 : BitVec 32)
    (d s : AvxRegOrMem .W128) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeMovups (resRipZeroFor sym) d s)
      (encodeMovups (resRipConstFor sym d32) d s) := by
  rcases d with ⟨⟨rd⟩⟩ | _ <;> rcases s with ⟨⟨rs⟩⟩ | _ <;> dsimp only [encodeMovups]
  · cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
  · cases xmmToReg64? rd with | none => exact po_err | some _ => exact pmMem
  · cases xmmToReg64? rs with | none => exact po_err | some _ => exact pmMem
  · exact po_err
private theorem encodeSseMove_patchRipRel (sym : String) (d32 : BitVec 32) (ic : String)
    (h66 hF3 : Bool) (opL opS : UInt8) (d s : AvxRegOrMem .W128) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeSseMove ic h66 hF3 opL opS (resRipZeroFor sym) d s)
      (encodeSseMove ic h66 hF3 opL opS (resRipConstFor sym d32) d s) := by
  rcases d with ⟨⟨rd⟩⟩ | _ <;> rcases s with ⟨⟨rs⟩⟩ | _ <;> dsimp only [encodeSseMove]
  · cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
  · cases xmmToReg64? rd with | none => exact po_err | some _ => exact pmMem
  · cases xmmToReg64? rs with | none => exact po_err | some _ => exact pmMem
  · exact po_err
private theorem encodeSseBinOp_patchRipRel (sym : String) (d32 : BitVec 32) (ic : String)
    (h66 : Bool) (ops : List UInt8) (imm? : Option ConstExpr) (d s : AvxRegOrMem .W128)
    (pkt : EncPacket) :
    PatchOk d32 pkt (encodeSseBinOp ic h66 ops imm? (resRipZeroFor sym) d s)
      (encodeSseBinOp ic h66 ops imm? (resRipConstFor sym d32) d s) := by
  rcases d with ⟨⟨rd⟩⟩ | _
  · dsimp only [encodeSseBinOp]
    cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases imm? <;> dsimp only [bind, Except.bind] <;>
      (try refine po_bind fun _ => ?_) <;> rcases s with ⟨⟨rs⟩⟩ | _ <;>
      first
      | exact pmMem
      | (dsimp only; cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg)
  · exact po_err
private theorem encodeVexMove_patchRipRel (sym : String) (d32 : BitVec 32)
    (ic : String) (pp : BitVec 2) (opL opS : UInt8) (w0 : AvxWidth)
    (d s : AvxRegOrMem w0) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeVexMove ic pp opL opS w0 (resRipZeroFor sym) d s)
      (encodeVexMove ic pp opL opS w0 (resRipConstFor sym d32) d s) := by
  dsimp only [encodeVexMove]; refine po_guard ?_
  rcases d with rd | _ <;> rcases s with rs | _ <;> dsimp only
  · cases avxRegToReg64? rd with | none => exact po_err | some _ =>
    cases avxRegToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
  · cases avxRegToReg64? rd with | none => exact po_err | some _ => exact pmMem
  · cases avxRegToReg64? rs with | none => exact po_err | some _ => exact pmMem
  · exact po_err
private theorem encodeVpaddd_patchRipRel (sym : String) (d32 : BitVec 32) (aw : AvxWidth)
    (d s1 s2 : AvxRegOrMem aw) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeVpaddd aw (resRipZeroFor sym) d s1 s2)
      (encodeVpaddd aw (resRipConstFor sym d32) d s1 s2) := by
  dsimp only [encodeVpaddd]; refine po_guard ?_
  cases d with | mem _ => exact po_err | avx rd =>
  cases s1 with | mem _ => exact po_err | avx r1 =>
  dsimp only
  cases avxRegToReg64? rd with | none => exact po_err | some _ =>
  cases avxRegToReg64? r1 with | none => exact po_err | some _ =>
  cases s2 with
  | avx r2 =>
    dsimp only; cases avxRegToReg64? r2 with | none => exact po_err | some _ => exact po_ok_reg
  | mem _ => exact pmMem
private theorem encodeVpsrld_patchRipRel (d32 : BitVec 32) (aw : AvxWidth)
    (d s : AvxRegOrMem aw) (imm : ConstExpr) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeVpsrld aw d s imm) (encodeVpsrld aw d s imm) := by
  dsimp only [encodeVpsrld]; refine po_guard ?_
  cases d with | mem _ => exact po_err | avx rd =>
  cases s with | mem _ => exact po_err | avx rs =>
  dsimp only
  cases avxRegToReg64? rd with | none => exact po_err | some _ =>
  cases avxRegToReg64? rs with | none => exact po_err | some _ => exact po_bind fun _ => po_ok_reg
private theorem encodeVexPd3_patchRipRel (sym : String) (d32 : BitVec 32)
    (ic : String) (m : BitVec 5) (w : Bool) (opc : UInt8) (w0 : AvxWidth)
    (rd r1 : AvxReg w0) (s2 : AvxRegOrMem w0) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeVexPd3 ic m w opc w0 (resRipZeroFor sym) rd r1 s2)
      (encodeVexPd3 ic m w opc w0 (resRipConstFor sym d32) rd r1 s2) := by
  dsimp only [encodeVexPd3]; refine po_guard ?_
  cases avxRegToReg64? rd with | none => exact po_err | some _ =>
  cases avxRegToReg64? r1 with | none => exact po_err | some _ =>
  cases s2 with
  | avx r2 =>
    dsimp only; cases avxRegToReg64? r2 with | none => exact po_err | some _ => exact po_ok_reg
  | mem _ => exact pmMem
private theorem encodeEvexPd3_patchRipRel (sym : String) (d32 : BitVec 32)
    (ic : String) (m : BitVec 3) (w : Bool) (opc : UInt8)
    (rd r1 : RegMm) (s2 : AvxRegOrMem .W512) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeEvexPd3 ic m w opc (resRipZeroFor sym) rd r1 s2)
      (encodeEvexPd3 ic m w opc (resRipConstFor sym d32) rd r1 s2) := by
  dsimp only [encodeEvexPd3]
  cases xmmToReg64? rd with | none => exact po_err | some _ =>
  cases xmmToReg64? r1 with | none => exact po_err | some _ =>
  cases s2 with
  | avx r2 => cases r2 with | zmm r2 =>
    dsimp only; cases xmmToReg64? r2 with | none => exact po_err | some _ => exact po_ok_reg
  | mem _ => exact pmMemS
private theorem encodeVexGprXfer_patchRipRel (sym : String) (d32 : BitVec 32)
    (isOut : Bool) (n : Width) (rx : RegMm) (rm : RegOrMem n) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeVexGprXfer isOut n (resRipZeroFor sym) rx rm)
      (encodeVexGprXfer isOut n (resRipConstFor sym d32) rx rm) := by
  dsimp only [encodeVexGprXfer]; refine po_guard ?_
  cases xmmToReg64? rx with | none => exact po_err | some _ =>
  cases rm with | reg _ => exact po_bind fun _ => po_ok_reg | mem _ => exact pmMem
private theorem encodeVexScalar3_patchRipRel (sym : String) (d32 : BitVec 32)
    (ic : String) (m : BitVec 5) (w : Bool) (pp : BitVec 2) (opc : UInt8)
    (rd r1 : RegMm) (s2 : AvxRegOrMem .W128) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeVexScalar3 ic m w pp opc (resRipZeroFor sym) rd r1 s2)
      (encodeVexScalar3 ic m w pp opc (resRipConstFor sym d32) rd r1 s2) := by
  dsimp only [encodeVexScalar3]
  cases xmmToReg64? rd with | none => exact po_err | some _ =>
  cases xmmToReg64? r1 with | none => exact po_err | some _ =>
  cases s2 with
  | avx r2 => cases r2 with | xmm r2 =>
    dsimp only; cases xmmToReg64? r2 with | none => exact po_err | some _ => exact po_ok_reg
  | mem _ => exact pmMem
private theorem encodeEvexMove_patchRipRel (sym : String) (d32 : BitVec 32)
    (ic : String) (w : Bool) (pp : BitVec 2) (opL opS : UInt8)
    (d s : AvxRegOrMem .W512) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeEvexMove ic w pp opL opS (resRipZeroFor sym) d s)
      (encodeEvexMove ic w pp opL opS (resRipConstFor sym d32) d s) := by
  cases d with
  | avx rd => cases rd with | zmm rd => cases s with
    | avx rs => cases rs with | zmm rs =>
      dsimp only [encodeEvexMove]
      cases xmmToReg64? rd with | none => exact po_err | some _ =>
      cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ =>
      dsimp only [encodeEvexMove]
      cases xmmToReg64? rd with | none => exact po_err | some _ => exact pmMemS
  | mem _ => cases s with
    | avx rs => cases rs with | zmm rs =>
      dsimp only [encodeEvexMove]
      cases xmmToReg64? rs with | none => exact po_err | some _ => exact pmMemS
    | mem _ => exact po_err
private theorem encodeVexShiftQ_patchRipRel (d32 : BitVec 32) (ic : String) (re : BitVec 3)
    (aw : AvxWidth) (rd rs : AvxReg aw) (imm : ConstExpr) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeVexShiftQ ic re aw rd rs imm) (encodeVexShiftQ ic re aw rd rs imm) := by
  dsimp only [encodeVexShiftQ]; refine po_guard ?_
  cases avxRegToReg64? rd with | none => exact po_err | some _ =>
  cases avxRegToReg64? rs with | none => exact po_err | some _ => exact po_bind fun _ => po_ok_reg
private theorem encodeEvexShiftQ_patchRipRel (d32 : BitVec 32) (ic : String) (re : BitVec 3)
    (rd rs : RegMm) (imm : ConstExpr) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeEvexShiftQ ic re rd rs imm) (encodeEvexShiftQ ic re rd rs imm) := by
  dsimp only [encodeEvexShiftQ]
  cases xmmToReg64? rd with | none => exact po_err | some _ =>
  cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_bind fun _ => po_ok_reg

private theorem encodeAvxPacket_patchRipRel (sym : String) (d32 : BitVec 32)
    (aw : AvxWidth) (op : AvxOperation aw) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeAvxPacket (resRipZeroFor sym) aw op)
      (encodeAvxPacket (resRipConstFor sym d32) aw op) := by
  cases op with
  | movups d s =>
    cases aw with | W128 => exact encodeMovups_patchRipRel sym d32 d s pkt | _ => exact po_err
  | movaps d s | movdqu d s | movdqa d s =>
    cases aw with
    | W128 => exact encodeSseMove_patchRipRel sym d32 _ _ _ _ _ d s pkt | _ => exact po_err
  | addps d s | subps d s | pshufb d s | sha256rnds2 d s | sha256msg1 d s
  | sha256msg2 d s =>
    cases aw with
    | W128 => exact encodeSseBinOp_patchRipRel sym d32 _ _ _ none d s pkt | _ => exact po_err
  | padd n d s =>
    cases aw with
    | W128 =>
      cases n with
      | W32 => exact encodeSseBinOp_patchRipRel sym d32 _ _ _ none d s pkt
      | W8 | W16 | W64 => exact po_err
    | W256 | W512 => exact po_err
  | pshufd d s imm | palignr d s imm | pblendw d s imm =>
    cases aw with
    | W128 => exact encodeSseBinOp_patchRipRel sym d32 _ _ _ (some imm) d s pkt | _ => exact po_err
  | vmovIn n rd s =>
    cases aw with | W256 | W512 => exact po_err | W128 =>
    cases rd with | xmm rx => exact encodeVexGprXfer_patchRipRel sym d32 false n rx s pkt
  | vmovOut n d rs =>
    cases aw with | W256 | W512 => exact po_err | W128 =>
    cases rs with | xmm rx => exact encodeVexGprXfer_patchRipRel sym d32 true n rx d pkt
  | vmovq rd rs =>
    cases aw with | W256 | W512 => exact po_err | W128 =>
    cases rd with | xmm rd => cases rs with | xmm rs =>
    dsimp only [encodeAvxPacket]
    cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
  | vzeroupper =>
    cases aw with | W128 => dsimp only [encodeAvxPacket]; exact po_ok_none | _ => exact po_err
  | vmovups d s | vmovdqu d s =>
    cases aw <;> exact encodeVexMove_patchRipRel sym d32 _ _ _ _ _ d s pkt
  | vpadd n d s1 s2 =>
    cases n with
    | W32 => cases aw <;> exact encodeVpaddd_patchRipRel sym d32 _ d s1 s2 pkt
    | W8 | W16 | W64 => cases aw <;> exact po_err
  | vpsrl n d s sc =>
    cases n with
    | W32 =>
      cases sc with
      | regOrMem _ => cases aw <;> exact po_err
      | imm8 imm => cases aw <;> exact encodeVpsrld_patchRipRel d32 _ d s imm pkt
    | W64 =>
      cases aw with
      | W512 =>
        cases d with | mem _ => exact po_err | avx rd => cases rd with | zmm rd =>
        cases s with | mem _ => exact po_err | avx rs => cases rs with | zmm rs =>
        cases sc with | regOrMem _ => exact po_err | imm8 imm =>
        exact encodeEvexShiftQ_patchRipRel d32 _ _ rd rs imm pkt
      | W128 | W256 =>
        cases d with | mem _ => exact po_err | avx rd =>
        cases s with | mem _ => exact po_err | avx rs =>
        cases sc with | regOrMem _ => exact po_err | imm8 imm =>
        exact encodeVexShiftQ_patchRipRel d32 _ _ _ rd rs imm pkt
    | W8 | W16 => cases aw <;> exact po_err
  | vpsll n d s sc =>
    cases n with
    | W64 =>
      cases aw with
      | W512 =>
        cases d with | mem _ => exact po_err | avx rd => cases rd with | zmm rd =>
        cases s with | mem _ => exact po_err | avx rs => cases rs with | zmm rs =>
        cases sc with | regOrMem _ => exact po_err | imm8 imm =>
        exact encodeEvexShiftQ_patchRipRel d32 _ _ rd rs imm pkt
      | W128 | W256 =>
        cases d with | mem _ => exact po_err | avx rd =>
        cases s with | mem _ => exact po_err | avx rs =>
        cases sc with | regOrMem _ => exact po_err | imm8 imm =>
        exact encodeVexShiftQ_patchRipRel d32 _ _ _ rd rs imm pkt
    | W8 | W16 | W32 => cases aw <;> exact po_err
  | vaddsd rd r1 s2 | vsubsd rd r1 s2 | vmulsd rd r1 s2 | vdivsd rd r1 s2
  | vsqrtsd rd r1 s2 | vfmadd231sd rd r1 s2 =>
    cases aw with | W256 | W512 => exact po_err | W128 =>
    cases rd with | xmm rd => cases r1 with | xmm r1 =>
    exact encodeVexScalar3_patchRipRel sym d32 _ _ _ _ _ rd r1 s2 pkt
  | vucomisd r1 s2 =>
    cases aw with | W256 | W512 => exact po_err | W128 =>
    cases r1 with | xmm r1 =>
    dsimp only [encodeAvxPacket, encodeVucomisd]
    cases xmmToReg64? r1 with | none => exact po_err | some _ =>
    cases s2 with
    | avx r2 => cases r2 with | xmm r2 =>
      dsimp only; cases xmmToReg64? r2 with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ => exact pmMem
  | vcvtsi2sd n rd r1 s2 =>
    cases aw with | W256 | W512 => exact po_err | W128 =>
    cases rd with | xmm rd => cases r1 with | xmm r1 =>
    dsimp only [encodeAvxPacket, encodeVcvtsi2sd]; refine po_guard ?_
    cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases xmmToReg64? r1 with | none => exact po_err | some _ =>
    cases s2 with | reg _ => exact po_bind fun _ => po_ok_reg | mem _ => exact pmMem
  | vcvttsd2si n rd s =>
    cases aw with | W256 | W512 => exact po_err | W128 =>
    dsimp only [encodeAvxPacket, encodeVcvttsd2si]; refine po_guard <| po_bind fun _ => ?_
    cases s with
    | avx rs => cases rs with | xmm rs =>
      dsimp only; cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ => exact pmMem
  | vmovdqu32 d s | vmovupd d s =>
    cases aw with
    | W512 => exact encodeEvexMove_patchRipRel sym d32 _ _ _ _ _ d s pkt | _ => exact po_err
  | vpandq rd r1 s2 | vpxorq rd r1 s2 =>
    cases aw with | W128 | W256 => exact po_err | W512 =>
    cases rd with | zmm rd => cases r1 with | zmm r1 =>
    exact encodeEvexPd3_patchRipRel sym d32 _ _ _ _ rd r1 s2 pkt
  | vpternlog n d s2 s3 imm =>
    cases n with | W8 | W16 | W64 => cases aw <;> exact po_err | W32 =>
    cases aw with | W128 | W256 => exact po_err | W512 =>
    cases d with | mem _ => exact po_err | avx rd => cases rd with | zmm rd =>
    cases s2 with | mem _ => exact po_err | avx r2 => cases r2 with | zmm r2 =>
    dsimp only [encodeAvxPacket, encodeEvexTernlogD]
    cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases xmmToReg64? r2 with | none => exact po_err | some _ =>
    refine po_bind fun _ => ?_; cases s3 with
    | avx r3 => cases r3 with | zmm r3 =>
      dsimp only; cases xmmToReg64? r3 with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ => exact pmMemS
  | vinsertf64x4 rd r1 s2 imm =>
    cases aw with | W128 | W256 => exact po_err | W512 =>
    cases rd with | zmm rd => cases r1 with | zmm r1 =>
    dsimp only [encodeAvxPacket, encodeEvexInsert64x4]
    cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases xmmToReg64? r1 with | none => exact po_err | some _ =>
    refine po_bind fun _ => ?_; cases s2 with
    | avx rs => cases rs with | ymm rs =>
      dsimp only; cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ => exact pmMemS
  | vextractf64x4 d rs imm =>
    cases aw with | W128 | W256 => exact po_err | W512 =>
    cases rs with | zmm rs =>
    dsimp only [encodeAvxPacket, encodeEvexExtract64x4]
    cases xmmToReg64? rs with | none => exact po_err | some _ =>
    refine po_bind fun _ => ?_; cases d with
    | avx rd => cases rd with | ymm rd =>
      dsimp only; cases xmmToReg64? rd with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ => exact pmMemS
  | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2 =>
    cases aw with
    | W512 =>
      cases rd with | zmm rd => cases r1 with | zmm r1 =>
      exact encodeEvexPd3_patchRipRel sym d32 _ _ _ _ rd r1 s2 pkt
    | W128 | W256 => exact encodeVexPd3_patchRipRel sym d32 _ _ _ _ _ rd r1 s2 pkt
  | vbroadcastsd rd s =>
    cases aw with
    | W128 => exact po_err
    | W256 =>
      cases rd with | ymm rd =>
      dsimp only [encodeAvxPacket, encodeVbroadcastsd]
      cases xmmToReg64? rd with | none => exact po_err | some _ =>
      cases s with
      | avx rs => cases rs with | xmm rs =>
        dsimp only; cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
      | mem _ => exact pmMem
    | W512 =>
      cases rd with | zmm rd =>
      dsimp only [encodeAvxPacket, encodeEvexBroadcastSd]
      cases xmmToReg64? rd with | none => exact po_err | some _ =>
      cases s with
      | avx rs => cases rs with | xmm rs =>
        dsimp only; cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
      | mem _ => exact pmMemS
  | vpand d s1 s2 | vpxor d s1 s2 =>
    cases d with | mem _ => cases aw <;> exact po_err | avx rd =>
    cases s1 with | mem _ => cases aw <;> exact po_err | avx r1 =>
    cases aw <;> exact encodeVexPd3_patchRipRel sym d32 _ _ _ _ _ rd r1 s2 pkt
  | vpcmpeq n d s1 s2 =>
    cases n with
    | W32 =>
      cases d with | mem _ => cases aw <;> exact po_err | avx rd =>
      cases s1 with | mem _ => cases aw <;> exact po_err | avx r1 =>
      cases aw <;> exact encodeVexPd3_patchRipRel sym d32 _ _ _ _ _ rd r1 s2 pkt
    | W8 | W16 | W64 => cases aw <;> exact po_err
  | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
    cases aw <;> exact encodeVexPd3_patchRipRel sym d32 _ _ _ _ _ rd r1 s2 pkt
  | vcvtps2pd rd s =>
    cases aw with | W128 | W512 => exact po_err | W256 =>
    cases rd with | ymm rd =>
    dsimp only [encodeAvxPacket, encodeVcvtps2pd]
    cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases s with
    | avx rs => cases rs with | xmm rs =>
      dsimp only; cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ => exact pmMem
  | vinsertf128 rd r1 s2 imm =>
    cases aw with | W128 | W512 => exact po_err | W256 =>
    cases rd with | ymm rd => cases r1 with | ymm r1 =>
    dsimp only [encodeAvxPacket, encodeVinsertf128]
    cases xmmToReg64? rd with | none => exact po_err | some _ =>
    cases xmmToReg64? r1 with | none => exact po_err | some _ =>
    refine po_bind fun _ => ?_; cases s2 with
    | avx rs => cases rs with | xmm rs =>
      dsimp only; cases xmmToReg64? rs with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ => exact pmMem
  | vextractf128 d rs imm =>
    cases aw with | W128 | W512 => exact po_err | W256 =>
    cases rs with | ymm rs =>
    dsimp only [encodeAvxPacket, encodeVextractf128]
    cases xmmToReg64? rs with | none => exact po_err | some _ =>
    refine po_bind fun _ => ?_; cases d with
    | avx rd => cases rd with | xmm rd =>
      dsimp only; cases xmmToReg64? rd with | none => exact po_err | some _ => exact po_ok_reg
    | mem _ => exact pmMem
  | _ => cases aw <;> exact po_err

private theorem encodeAluOp_patchRipRel (sym : String) (d32 : BitVec 32) (k : AluKind) (w : Width)
    (d : Dst w) (s : Operand w) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeAluOp k w d s (resRipZeroFor sym))
      (encodeAluOp k w d s (resRipConstFor sym d32)) := by
  dsimp only [encodeAluOp]; refine pmRip <| rm_bind_ok fun rd => ?_
  cases s with
  | imm _ =>
    refine po_bind fun iv hp' => ?_; cases hp'; dsimp only [aluImmPacket]
    have hrax : (patchRm d32 rd == .reg .rax) = (rd == .reg .rax) := by cases rd <;> rfl
    cases w == .W8
    · cases fitsImm8 w iv <;> try rw [hrax]
      · cases rd == .reg .rax <;> simp only [Bool.false_eq_true, ↓reduceIte, patchPktRipRel,
          Option.map_none, Option.map_some, mkLegacySpine_patchRm]
      · simp only [Bool.false_eq_true, ↓reduceIte, patchPktRipRel, Option.map_some,
          mkLegacySpine_patchRm]
    · rw [hrax]; cases rd == .reg .rax <;> simp only [Bool.false_eq_true, ↓reduceIte,
        patchPktRipRel, Option.map_none, Option.map_some, mkLegacySpine_patchRm]
  | regOrMem rm =>
    cases rm with
    | reg _ =>
      refine po_bind fun _ hp' => ?_; cases hp'; dsimp only [aluRegRmPacket]
      simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm]
    | mem _ =>
      cases rd with | mem _ => exact po_err | reg _ =>
      dsimp only [patchRm]; refine mem_bind_ok fun _ hp' => ?_; cases hp'
      dsimp only [aluMemSrcPacket]
      simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchMem, patchRm_mem]

private theorem encodeMovOp_patchRipRel (sym : String) (d32 : BitVec 32) (w : Width)
    (d : Dst w) (s : Operand w) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeMovOp w d s (resRipZeroFor sym))
      (encodeMovOp w d s (resRipConstFor sym d32)) := by
  dsimp only [encodeMovOp]; refine pmRip ?_; cases s with
  | imm _ =>
    refine po_bind fun _ => ?_; cases d with
    | reg _ =>
      exact po_bind fun _ =>
        po_ite po_ok_none (po_ite (po_bind fun _ => po_ok_reg) (po_bind fun _ => po_ok_none))
    | mem _ =>
      refine po_bind fun _ => mem_bind_ok fun _ hp' => ?_; cases hp'
      simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchMem, patchRm_mem]
  | regOrMem rm =>
    cases rm with
    | reg _ =>
      refine rm_bind_ok fun _ => po_bind fun _ hp' => ?_; cases hp'
      simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm]
    | mem _ =>
      cases d with | mem _ => exact po_err | reg _ =>
      refine po_bind fun _ => mem_bind_ok fun _ hp' => ?_; cases hp'
      simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchMem, patchRm_mem]

private theorem encodeRmGrp_patchRipRel (sym : String) (d32 : BitVec 32) (ic : String)
    (grp : BitVec 3) (op8 opV : UInt8) (w : Width) (rm : RegOrMem w) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeRmGrp ic grp op8 opV w rm (resRipZeroFor sym))
      (encodeRmGrp ic grp op8 opV w rm (resRipConstFor sym d32)) := pmRm
private theorem encodeShiftOp_patchRipRel (sym : String) (d32 : BitVec 32) (ic : String)
    (grp : BitVec 3) (w : Width) (dst : Dst w) (cnt : ShiftCountExpr) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeShiftOp ic grp w dst cnt (resRipZeroFor sym))
      (encodeShiftOp ic grp w dst cnt (resRipConstFor sym d32)) := by
  dsimp only [encodeShiftOp]; refine pmRip <| rm_bind_ok fun _ => ?_
  cases cnt with
  | cl =>
    dsimp only [bind, Except.bind]; intro h; cases h
    simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm]
  | imm8 _ =>
    refine po_bind fun v => ?_; dsimp only [bind, Except.bind]
    cases v == 1#8 <;>
      (intro h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h
       simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm])
private theorem encodeDoubleShiftOp_patchRipRel (sym : String) (d32 : BitVec 32) (ic : String)
    (opCl opImm : UInt8) (w : Width) (dst : Dst w) (src : Reg w) (cnt : ShiftCountExpr)
    (pkt : EncPacket) :
    PatchOk d32 pkt (encodeDoubleShiftOp ic opCl opImm w dst src cnt (resRipZeroFor sym))
      (encodeDoubleShiftOp ic opCl opImm w dst src cnt (resRipConstFor sym d32)) := by
  dsimp only [encodeDoubleShiftOp]
  refine po_guard <| po_bind fun _ => pmRip <| rm_bind_ok fun _ => ?_
  cases cnt with
  | cl =>
    dsimp only [bind, Except.bind]; intro h; cases h
    simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm]
  | imm8 _ =>
    refine po_bind fun _ => ?_; dsimp only [bind, Except.bind]; intro h; cases h
    simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm]
private theorem encodeBmi2ShiftOp_patchRipRel (sym : String) (d32 : BitVec 32) (ic : String)
    (pp : BitVec 2) (w : Width) (d : Reg w) (s1 : RegOrMem w) (s2 : Reg w) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeBmi2ShiftOp ic pp w d s1 s2 (resRipZeroFor sym))
      (encodeBmi2ShiftOp ic pp w d s1 s2 (resRipConstFor sym d32)) := by
  dsimp only [encodeBmi2ShiftOp]; exact po_guard <| po_bind fun _ => po_bind fun _ => pmRm
private theorem encodeMovsxOp_patchRipRel (sym : String) (d32 : BitVec 32) (w wSrc : Width)
    (d : Dst w) (s : RegOrMem wSrc) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeMovsxOp w wSrc d s (resRipZeroFor sym))
      (encodeMovsxOp w wSrc d s (resRipConstFor sym d32)) := by
  dsimp only [encodeMovsxOp]
  cases d with | mem _ => exact po_err | reg _ => exact po_bind fun _ => po_guard pmRm
private theorem encodeMovzxOp_patchRipRel (sym : String) (d32 : BitVec 32) (w wSrc : Width)
    (d : Dst w) (s : RegOrMem wSrc) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeMovzxOp w wSrc d s (resRipZeroFor sym))
      (encodeMovzxOp w wSrc d s (resRipConstFor sym d32)) := by
  dsimp only [encodeMovzxOp]
  cases d with | mem _ => exact po_err | reg _ => exact po_bind fun _ => po_guard pmRm
private theorem encodeTestOp_patchRipRel (sym : String) (d32 : BitVec 32) (w : Width)
    (a : RegOrMem w) (b : Operand w) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeTestOp w a b (resRipZeroFor sym))
      (encodeTestOp w a b (resRipConstFor sym d32)) := by
  dsimp only [encodeTestOp]; refine pmRip <| rm_bind_ok fun ra => ?_
  cases b with
  | imm _ =>
    refine po_bind fun _ => fun hp' => ?_
    rw [show (patchRm d32 ra == .reg .rax) = (ra == .reg .rax) from by cases ra <;> rfl]
    revert hp'; cases ra == .reg .rax <;> intro hp'
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp' ⊢; cases hp'
      simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm]
    · simp only [↓reduceIte] at hp' ⊢; cases hp'; rfl
  | regOrMem rm =>
    cases rm with | mem _ => exact po_err | reg _ =>
    refine po_bind fun _ => fun hp' => ?_; cases hp'
    simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm]
private theorem encodeImul2Op_patchRipRel (sym : String) (d32 : BitVec 32) (w : Width)
    (d : Reg w) (s : Operand w) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeImul2Op w d s (resRipZeroFor sym))
      (encodeImul2Op w d s (resRipConstFor sym d32)) := by
  dsimp only [encodeImul2Op]; refine po_guard <| po_bind fun _ => pmRip ?_
  cases s with
  | imm _ => exact po_bind fun _ => po_ite po_ok_reg po_ok_reg
  | regOrMem _ =>
    refine rm_bind_ok fun _ hp' => ?_; cases hp'
    simp only [patchPktRipRel, Option.map_some, mkLegacySpine_patchRm]
private theorem encodeNopPacket_patchRipRel (d32 : BitVec 32) (len : Nat) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeNopPacket len) (encodeNopPacket len) := fun h => by
  rcases len with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | (cases h; rfl) | cases h

private theorem encodeNonBranchPacket_patchRipRel (sym : String) (d32 : BitVec 32)
    (ins : Instr) (pkt : EncPacket) :
    PatchOk d32 pkt (encodeNonBranchPacket (resRipZeroFor sym) ins)
      (encodeNonBranchPacket (resRipConstFor sym d32) ins) := by
  cases ins with
  | avx az aw op =>
    cases az with | W64 => exact encodeAvxPacket_patchRipRel sym d32 aw op pkt | _ => exact po_err
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 =>
      cases op with
      | nop =>
        dsimp only [encodeNonBranchPacket]
        cases nopLen? _ w with | none => exact po_err | some len =>
          exact encodeNopPacket_patchRipRel d32 len pkt
      | _ => exact po_err
    | W64 =>
    cases op with
    | nop =>
      dsimp only [encodeNonBranchPacket]
      cases nopLen? .W64 w with | none => exact po_err | some len =>
        exact encodeNopPacket_patchRipRel d32 len pkt
    | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
      exact encodeAluOp_patchRipRel sym d32 _ w d s pkt
    | not d | neg d | mul d | imul1 d | div d | idiv d | inc d | dec d =>
      exact encodeRmGrp_patchRipRel sym d32 _ _ _ _ w d pkt
    | rol d c | ror d c | shl d c | shr d c | sar d c =>
      exact encodeShiftOp_patchRipRel sym d32 _ _ w d c pkt
    | shld d s c | shrd d s c =>
      exact encodeDoubleShiftOp_patchRipRel sym d32 _ _ _ w d s c pkt
    | shlx d s1 s2 | sarx d s1 s2 | shrx d s1 s2 =>
      exact encodeBmi2ShiftOp_patchRipRel sym d32 _ _ w d s1 s2 pkt
    | popcnt _ _ | tzcnt _ _ | lzcnt _ _ | cmovcc _ _ _ =>
      dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => pmRm
    | adcx _ _ | adox _ _ =>
      dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => pmRm
    | setcc _ _ => dsimp only [encodeNonBranchPacket]; exact po_guard pmRm
    | lea _ _ => dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => pmMem
    | mov d s => exact encodeMovOp_patchRipRel sym d32 w d s pkt
    | movsx d s => exact encodeMovsxOp_patchRipRel sym d32 w _ d s pkt
    | movzx d s => exact encodeMovzxOp_patchRipRel sym d32 w _ d s pkt
    | test a b => exact encodeTestOp_patchRipRel sym d32 w a b pkt
    | imul b1 d s =>
      cases b1 with | some _ => exact po_err | none =>
      cases d with | mem _ => exact po_err | reg dr =>
      exact encodeImul2Op_patchRipRel sym d32 w dr s pkt
    | bswap _ => dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => po_ok_none
    | rorx _ _ _ =>
      dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => po_bind fun _ => pmRm
    | mulx _ _ _ =>
      dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => po_bind fun _ => pmRm
    | jmp tgt | call tgt =>
      cases tgt with
      | rel _ => exact po_err
      | reg _ => dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => po_ok_reg
      | mem _ => dsimp only [encodeNonBranchPacket]; exact po_guard pmMem
    | push opd =>
      cases opd with | imm _ => exact po_err | regOrMem rm =>
      cases rm with | mem _ => exact po_err | reg _ =>
      dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => po_ok_none
    | pop dst =>
      cases dst with | mem _ => exact po_err | reg _ =>
      dsimp only [encodeNonBranchPacket]; exact po_guard <| po_bind fun _ => po_ok_none
    | ret => dsimp only [encodeNonBranchPacket]; exact po_guard po_ok_none
    | prefetch hint _ =>
      dsimp only [encodeNonBranchPacket]; refine po_guard ?_
      cases hint with | t0 | t1 => exact pmMem | t2 | nta => exact po_err
    | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | cbw | cwd
    | movbe _ _ | bsf _ _ | bsr _ _ | bt _ _ | bts _ _ | btr _ _ | btc _ _ | xchg _ _
    | andn _ _ _ | bextr _ _ _ | blsi _ _ | blsmsk _ _ | blsr _ _ | bzhi _ _ _
    | pdep _ _ _ | pext _ _ _ | jrcxz _ | loop _ _ => exact po_err

private theorem encodePacket_patchPktRipRel {pkt : EncPacket} {r3 : BitVec 3} {d0 : BitVec 32}
    (hmod : pkt.modrm? = some (r3, .mem (.ripRel d0))) (d32 : BitVec 32) :
    let sz := (encodePacket pkt).length
    let tlen := (encodeImm pkt.imm).length
    encodePacket (patchPktRipRel d32 pkt) = spliceU32LE (encodePacket pkt) (sz - 4 - tlen) d32 ∧
    (encodePacket (patchPktRipRel d32 pkt)).length = sz := by
  let pre :=
    encodeSpine pkt.spine ++ pkt.opcodes ++ srmBytes pkt ++ [rmModRMByte r3 (.mem (.ripRel d0))]
  have h1 : encodePacket pkt = pre ++ u32LE d0 ++ encodeImm pkt.imm := by
    rw [encodePacket_split]; simp only [pre, modrmHeadBytes, modrmTailBytes, hmod, rmTailBytes]
  have h2 : encodePacket (patchPktRipRel d32 pkt) = pre ++ u32LE d32 ++ encodeImm pkt.imm := by
    rw [encodePacket_split]
    have hmod' : (patchPktRipRel d32 pkt).modrm? = some (r3, .mem (.ripRel d32)) := by
      simp [patchPktRipRel, hmod, patchRm, patchMemAddr]
    rw [show srmBytes (patchPktRipRel d32 pkt) = srmBytes pkt from rfl]
    dsimp only [modrmHeadBytes, modrmTailBytes]; rw [hmod']; rfl
  have hsz : (encodePacket pkt).length = pre.length + 4 + (encodeImm pkt.imm).length := by
    rw [h1, List.length_append, List.length_append]; rfl
  have hpre : (encodePacket pkt).length - 4 - (encodeImm pkt.imm).length = pre.length := by
    rw [hsz, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_sub_cancel]
  refine ⟨?_, by rw [h2, hsz, List.length_append, List.length_append]; rfl⟩
  rw [h2, hpre, spliceU32LE, h1, List.append_assoc pre (u32LE d0) (encodeImm pkt.imm),
    list_take_append_exact pre _ rfl, ← List.append_assoc pre (u32LE d0) (encodeImm pkt.imm),
    list_drop_append_exact (pre ++ u32LE d0) (encodeImm pkt.imm) (by rw [List.length_append]; rfl)]

private theorem drop_take4_of_extract {bytes : ByteArray} {bs : List UInt8} {curPc off : Nat}
    (hext : (bytes.extract curPc (curPc + bs.length)).data.toList = bs)
    (hlo : curPc ≤ off) (hhi : off + 4 ≤ curPc + bs.length) :
    (bytes.data.toList.drop off).take 4 = (bs.drop (off - curPc)).take 4 := by
  rw [← hext, byteArray_toList_extract, List.drop_take, List.drop_drop, List.take_take,
    Nat.add_sub_of_le hlo, Nat.add_sub_cancel_left, Nat.min_eq_left (Nat.le_sub_of_add_le
      (Nat.add_comm 4 _ ▸ Nat.le_of_add_le_add_left (by
        rwa [← Nat.add_assoc, Nat.add_sub_of_le hlo])))]

private theorem bind_ok_inv {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem lowerNonLabelItem_relBranch_ext_sound
    {baseAddr : Int64} {labels : Kraken.Label → Int64} {curPc : Nat} {ins : Instr}
    {isJcc : Bool} {cc : CondCode} {sym : String} {pkt : EncPacket}
    (hneSym : sym.isEmpty = false)
    (hkindBr : (isJcc = true ∧ ins = .regular .W64 .W64 (.jcc cc sym)) ∨
      (isJcc = false ∧ ∃ disp, extractRelLabel? disp = some sym ∧
        ins = .regular .W64 .W64 (.jmp (.rel disp))))
    (hp : resolveBranchPacket isJcc false cc 0 = .ok pkt)
    {bytes : ByteArray} (hle : curPc + (encodePacket pkt).length ≤ bytes.size)
    (hext : (bytes.extract curPc (curPc + (encodePacket pkt).length)).data.toList =
      encodePacket pkt) :
    X64RelocInstrSound bytes baseAddr labels curPc ins (encodePacket pkt).length
      (some { offset := curPc + (if isJcc then 2 else 1), sym,
              kind := .x86_64Plt32, addend := -4 }) := by
  have hpktSz : (encodePacket pkt).length = if isJcc then 6 else 5 := by
    unfold resolveBranchPacket checkSignedBits at hp
    simp only [bind, Except.bind, pure, Except.pure] at hp; cases hp; cases isJcc <;> rfl
  have hzeros : ((encodePacket pkt).drop (if isJcc then 2 else 1)).take 4 = [0, 0, 0, 0] := by
    unfold resolveBranchPacket checkSignedBits at hp
    simp only [bind, Except.bind, pure, Except.pure] at hp; cases hp; cases isJcc <;> rfl
  have hro2 : curPc + (if isJcc then 2 else 1) + 4 = curPc + (encodePacket pkt).length := by
    rw [hpktSz, Nat.add_assoc]; cases isJcc <;> rfl
  refine ⟨by rw [hpktSz]; cases isJcc <;> decide, by rw [hpktSz]; cases isJcc <;> decide,
    hle, Nat.le_add_right _ _, Nat.le_of_eq hro2, ?_, hneSym, Or.inl ⟨rfl, rfl, hro2, ?_⟩, ?_⟩
  · dsimp only
    rw [drop_take4_of_extract hext (Nat.le_add_right _ _) (Nat.le_of_eq hro2),
      Nat.add_sub_cancel_left]; exact hzeros
  · rcases hkindBr with ⟨rfl, rfl⟩ | ⟨rfl, disp, hel, rfl⟩
    · exact Or.inl ⟨cc, rfl, rfl, hpktSz⟩
    · exact Or.inr (Or.inl ⟨disp, hel, rfl, rfl, hpktSz⟩)
  · intro d32 tail; dsimp only; rw [hext, Nat.add_sub_cancel_left]
    let pkt' : EncPacket :=
      if isJcc then
        { iclass := "J" ++ condIclass cc, spine := .legacy false false none,
          opcodes := [0x0F, UInt8.ofNat (0x80 + (encCond cc).toNat)], imm := .u32 d32 }
      else
        { iclass := "JMP", spine := .legacy false false none, opcodes := [0xE9], imm := .u32 d32 }
    have hp' : resolveBranchPacket isJcc false cc d32.toInt = .ok pkt' := by
      unfold resolveBranchPacket
      simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [checkSignedBits_32_toInt "near branch" d32]
    have hspl :
        spliceU32LE (encodePacket pkt) (if isJcc then 2 else 1) d32 = encodePacket pkt' := by
      unfold resolveBranchPacket checkSignedBits at hp
      dsimp only [bind, Except.bind, pure, Except.pure] at hp; cases hp; cases isJcc <;> rfl
    have hlen' : (encodePacket pkt').length = (encodePacket pkt).length := by
      rw [hpktSz]; cases isJcc <;> rfl
    rw [hspl]
    obtain ⟨_, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, hp66, he3,
        o0, disp, hopsEq, hlhs, ho0i, hext32⟩ :=
      resolveBranchPacket_sound isJcc false cc d32.toInt hp' tail
    have hbaseEq : baseAddr + Int64.ofNat curPc + Int64.ofNat (encodePacket pkt).length =
        baseAddr + Int64.ofNat (curPc + (if isJcc then 2 else 1)) - (-4 : Int64) := by
      have h1 := int64_pc_add_sz_eq_off_sub_addend baseAddr curPc (encodePacket pkt).length 0
        (by rw [hpktSz]; cases isJcc <;> decide)
      rwa [show (encodePacket pkt).length - 4 - 0 = if isJcc then 2 else 1 from by
        rw [hpktSz]; cases isJcc <;> rfl] at h1
    have hseEq := hext32.trans (bitVec_ofInt_64_toInt_32 d32)
    rcases hkindBr with ⟨rfl, rfl⟩ | ⟨rfl, disp0, hel, rfl⟩ <;> (
      refine ⟨x, hxd, hlen.trans hlen', ⟨hasz, hseg, hlock, hrep⟩, rfl, hic,
        hosz, hp66, he3, o0, hopsEq, ?_⟩
      dsimp only [xedRelMatches]; rw [hdw]
      refine ⟨hlhs, Or.inr rfl, disp, ho0i, ?_⟩
      first | (rw [hel]; dsimp only) | dsimp only [extractRelLabel?]
      rw [beq_self_eq_true, ite_eq_left rfl, hseEq, hbaseEq])

private abbrev callRel0Pkt : EncPacket :=
  { iclass := "CALL_NEAR", spine := .legacy false false none, opcodes := [0xE8], imm := .u32 0#32 }

private theorem lowerNonLabelItem_relCall_ext_sound
    {baseAddr : Int64} {labels : Kraken.Label → Int64} {curPc : Nat} {ins : Instr}
    {sym : String} {disp : ConstExpr}
    (hneSym : sym.isEmpty = false) (hel : extractRelLabel? disp = some sym)
    (hinsEq : ins = .regular .W64 .W64 (.call (.rel disp)))
    {bytes : ByteArray} (hle : curPc + (encodePacket callRel0Pkt).length ≤ bytes.size)
    (hext : (bytes.extract curPc (curPc + (encodePacket callRel0Pkt).length)).data.toList =
      encodePacket callRel0Pkt) :
    X64RelocInstrSound bytes baseAddr labels curPc ins (encodePacket callRel0Pkt).length
      (some ({ offset := curPc + 1, sym := sym,
               kind := .x86_64Plt32, addend := -4 } : ElfReloc)) := by
  have hpktSz : (encodePacket callRel0Pkt).length = 5 := rfl
  have hro : curPc + 1 + 4 = curPc + (encodePacket callRel0Pkt).length := by
    rw [hpktSz, Nat.add_assoc]
  refine ⟨by rw [hpktSz]; decide, by rw [hpktSz]; decide, hle, Nat.le_add_right _ _,
    Nat.le_of_eq hro, ?_, hneSym,
    Or.inl ⟨rfl, rfl, hro, Or.inr (Or.inr ⟨disp, hel, hinsEq, rfl, hpktSz⟩)⟩, ?_⟩
  · dsimp only
    rw [drop_take4_of_extract hext (Nat.le_add_right _ _) (Nat.le_of_eq hro),
      Nat.add_sub_cancel_left]; rfl
  · intro d32 tail; dsimp only; rw [hext, Nat.add_sub_cancel_left]
    have hc' := checkSignedBits_32_toInt "call rel32" d32
    let pkt' : EncPacket :=
      { iclass := "CALL_NEAR", spine := .legacy false false none,
        opcodes := [0xE8], imm := .u32 d32 }
    rw [show spliceU32LE (encodePacket callRel0Pkt) 1 d32 = encodePacket pkt' from rfl]
    obtain ⟨hsz', x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, hp66, he3,
        o0, dispVal, hopsEq, hlhs, ho0i, hext32⟩ := encodeCallRel32_sound d32.toInt hc' tail
    have hbaseEq : baseAddr + Int64.ofNat curPc + Int64.ofNat 5 =
        baseAddr + Int64.ofNat (curPc + 1) - (-4 : Int64) :=
      int64_pc_add_sz_eq_off_sub_addend baseAddr curPc 5 0 (by decide)
    have hseEq := hext32.trans (bitVec_ofInt_64_toInt_32 d32)
    rw [hinsEq, hpktSz]
    refine ⟨x, hxd, hlen.trans hsz', ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hdw,
      hosz, hp66, he3, o0, hopsEq, ?_⟩
    dsimp only [xedRelMatches]; rw [hdw]; refine ⟨hlhs, Or.inr rfl, dispVal, ho0i, ?_⟩
    rw [hel]; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; rw [hseEq, hbaseEq]

private theorem lowerNonLabelItem_localRip_sound
    {labelsMap : Std.HashMap String Nat} {baseAddr : Int64} {labels : Kraken.Label → Int64}
    (hlbl : ∀ sym off, labelsMap.get? sym = some off → labels sym = baseAddr + Int64.ofNat off)
    {curPc : Nat} {ins : Instr} {encLen : Nat} {ripTgt? : Option String} {dummyPkt : EncPacket}
    {near : Bool} {bs : List UInt8} {r? : Option ElfReloc}
    (hnl : lowerNonLabelItem labelsMap curPc
      (.ripInstr ins encLen ripTgt? false dummyPkt) near = .ok (bs, r?))
    {bytes : ByteArray} (hle : curPc + bs.length ≤ bytes.size)
    (hext : (bytes.extract curPc (curPc + bs.length)).data.toList = bs) :
    X64RelocInstrSound bytes baseAddr labels curPc ins bs.length r? := by
  unfold lowerNonLabelItem at hnl
  let resRip : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
    match extractRelLabel? disp with
    | some sym' =>
      match labelsMap.get? sym' with
      | some tpc => checkSignedBits "ripRel32" 32 ((tpc : Int) - ((curPc + len : Nat) : Int))
      | none => .error s!"undefined RIP-relative target '{sym'}'"
    | none => do checkSignedBits "ripRel32" 32 (← evalConstInt disp)
  obtain ⟨pkt2, hpk2, hnl⟩ := bind_ok_inv
    (show (encodeNonBranchPacket resRip ins >>= fun pkt => .ok (encodePacket pkt, none)) =
      .ok (bs, r?) from hnl)
  simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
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
      rw [helc] at hr; dsimp only at hr ⊢
      obtain ⟨v, hev, hr⟩ := bind_ok_inv hr
      obtain ⟨_, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hr
      exact ⟨v, hev, hse⟩
  have hdec := fun tail => encodeNonBranchPacket_sound tail hpk2 hripInv
  have ⟨h1, h15⟩ := xedKrakenDecodeRel_len_bounds (hdec [])
  exact ⟨h1, h15, hle, fun tail => hext.symm ▸ hdec tail⟩

private theorem lowerNonLabelItem_extRip_sound
    {labelsMap : Std.HashMap String Nat} {baseAddr : Int64} {labels : Kraken.Label → Int64}
    {curPc : Nat} {ins : Instr} {a : AddrExpr} {sym : String} {pkt : EncPacket}
    {r3 : BitVec 3} {d0 : BitVec 32} {near : Bool} {bs : List UInt8} {r? : Option ElfReloc}
    (hrip : ripAddrOfInstr? ins = some a) (hbaseRip : a.base = some .rip)
    (hel : extractRelLabel? a.disp = some sym) (hneSym : sym.isEmpty = false)
    (hpk : encodeNonBranchPacket (resRipZeroFor sym) ins = .ok pkt)
    (hmod : pkt.modrm? = some (r3, .mem (.ripRel d0)))
    (hnl : lowerNonLabelItem labelsMap curPc
      (.ripInstr ins (encodePacket pkt).length (some sym) true pkt) near = .ok (bs, r?))
    {bytes : ByteArray} (hle : curPc + bs.length ≤ bytes.size)
    (hext : (bytes.extract curPc (curPc + bs.length)).data.toList = bs) :
    X64RelocInstrSound bytes baseAddr labels curPc ins bs.length r? := by
  unfold lowerNonLabelItem at hnl; dsimp only at hnl
  by_cases hge : (encodePacket pkt).length < 4 + (encodeImm pkt.imm).length
  · rw [ite_eq_left hge] at hnl; cases hnl
  rw [ite_eq_right hge] at hnl
  by_cases hzb :
      (((encodePacket pkt).drop ((encodePacket pkt).length - 4 - (encodeImm pkt.imm).length)).take 4
        != [0, 0, 0, 0]) = true
  · rw [ite_eq_left hzb] at hnl; cases hnl
  rw [ite_eq_right hzb] at hnl
  simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
  let sz := (encodePacket pkt).length
  let tlen := (encodeImm pkt.imm).length
  let dispOff := sz - 4 - tlen
  have h4t : 4 + tlen ≤ sz := Nat.le_of_not_lt hge
  have hoff4 : curPc + dispOff + 4 ≤ curPc + sz := by
    have h1 : dispOff + (4 + tlen) = sz := by
      dsimp only [dispOff]; rw [← Nat.sub_add_eq, Nat.sub_add_cancel h4t]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 4 tlen) _)
      (Nat.le_of_eq h1)) curPc
  have hzeros : ((encodePacket pkt).drop dispOff).take 4 = [0, 0, 0, 0] := by
    have hf : (((encodePacket pkt).drop dispOff).take 4 != [0, 0, 0, 0]) = false :=
      Bool.eq_false_iff.mpr hzb
    simpa [bne, beq_iff_eq] using hf
  have hdecPatch : ∀ (d32 : BitVec 32) (tail : List UInt8),
      XedKrakenDecodeRel (spliceU32LE (encodePacket pkt) dispOff d32 ++ tail) sz ins
        (baseAddr + Int64.ofNat curPc)
        (fun l => if l == sym then
          baseAddr + Int64.ofNat (curPc + dispOff) -
            Int64.ofInt (-((4 + tlen : Nat) : Int)) + Int64.ofBitVec (d32.signExtend 64)
         else labels l) := by
    intro d32 tail
    have hpk' := encodeNonBranchPacket_patchRipRel sym d32 ins pkt hpk
    have ⟨hspl, hlen'⟩ := encodePacket_patchPktRipRel hmod d32
    have hripInv : RipResInv (resRipConstFor sym d32) (baseAddr + Int64.ofNat curPc)
        (encodePacket (patchPktRipRel d32 pkt)).length
        (fun l => if l == sym then
          baseAddr + Int64.ofNat (curPc + dispOff) -
            Int64.ofInt (-((4 + tlen : Nat) : Int)) + Int64.ofBitVec (d32.signExtend 64)
         else labels l) := by
      intro c dv hr; unfold resRipConstFor at hr
      by_cases heq : (extractRelLabel? c == some sym) = true
      · simp only [heq, ↓reduceIte, Except.ok.injEq] at hr; subst hr
        rw [beq_iff_eq.mp heq]; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hlen', int64_pc_add_sz_eq_off_sub_addend baseAddr curPc sz tlen h4t]
      · simp [heq] at hr
    have hd := encodeNonBranchPacket_sound tail hpk' hripInv
    rwa [hlen', hspl] at hd
  have ⟨h1, h15⟩ := xedKrakenDecodeRel_len_bounds (hdecPatch 0#32 [])
  refine ⟨h1, h15, hle, Nat.le_add_right _ _, hoff4, ?_, hneSym,
    Or.inr ⟨rfl, a, tlen, hrip, hbaseRip, hel, h4t, rfl, rfl, pkt, hpk, rfl⟩,
    fun d32 tail => by dsimp only; rw [hext, Nat.add_sub_cancel_left]; exact hdecPatch d32 tail⟩
  dsimp only
  rw [drop_take4_of_extract hext (Nat.le_add_right _ _) hoff4, Nat.add_sub_cancel_left]
  exact hzeros

private theorem modrm_ripRel_of_ok {α : Type} {pkt : EncPacket} {v : α} {msg : String}
    {f : BitVec 32 → Except String α}
    (h : (match pkt.modrm? with
      | some (_, .mem (.ripRel d)) => f d | _ => .error msg) = .ok v) :
    ∃ r3 d0, pkt.modrm? = some (r3, .mem (.ripRel d0)) ∧ f d0 = .ok v := by
  cases hmod : pkt.modrm? with
  | none => rw [hmod] at h; cases h
  | some p =>
    rcases p with ⟨r3, rm⟩; cases rm with
    | reg _ => rw [hmod] at h; cases h
    | mem ma => cases ma with
      | baseDisp _ _ | sib _ _ _ _ | idxOnly _ _ _ => rw [hmod] at h; cases h
      | ripRel d0 => rw [hmod] at h; exact ⟨r3, d0, rfl, h⟩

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
  have ofEnc : ∀ {rc1 br'} (henc : encodeDirectiveAt rc1 (fun s => labelsMap.get? s) curPc 0
      (.instr ins) = .ok (bs, br')),
      X64RelocInstrSound bytes baseAddr labels curPc ins bs.length none := fun henc =>
    have hs := encodeDirectiveAt_instr_sound baseAddr hlbl henc
    ⟨hs.1.2.1, hs.1.2.2, hle, fun tail => hext.symm ▸ hs.2 tail⟩
  unfold directiveToItem at hit; dsimp only at hit
  cases hbr : isRelBranchInstr ins with
  | some br =>
    rcases br with ⟨isJcc, cc, res⟩; rw [hbr] at hit; dsimp only [bind, Except.bind] at hit
    cases res with | error _ => cases hit | ok tgt =>
    cases tgt with
    | inl sym =>
      cases hit; obtain ⟨hneSym, hkindBr⟩ := isRelBranchInstr_inl_elim hbr
      unfold lowerNonLabelItem at hnl
      cases hExt : isExtSym sym with
      | false =>
        simp only [hExt, Bool.false_eq_true, ↓reduceIte] at hnl
        cases hlkp : labelsMap.get? sym with | none => rw [hlkp] at hnl; cases hnl | some tpc =>
        rw [hlkp] at hnl; dsimp only at hnl
        obtain ⟨pkt, hp, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
        let rc1 : RelaxChoices := { shortBranches := #[!near], alignLoopHeaders := false }
        have hlenEq : (if rc1.isShortBranch 0 then 2 else if isJcc then 6 else 5) =
            branchLen isJcc near := by unfold branchLen; cases near <;> cases isJcc <;> rfl
        refine ofEnc (rc1 := rc1) (br' := 1) ?_
        unfold encodeDirectiveAt; dsimp only; rw [hbr]; dsimp only [bind, Except.bind]
        rw [hlkp]; dsimp only; rw [hlenEq]
        change (resolveBranchPacket isJcc (!near) cc _ >>=
          fun p => .ok (encodePacket p, 1)) = .ok (encodePacket pkt, 1); rw [hp]; rfl
      | true =>
        simp only [hExt, ↓reduceIte] at hnl
        obtain ⟨pkt, hp, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
        exact lowerNonLabelItem_relBranch_ext_sound hneSym hkindBr hp hle hext
    | inr delta =>
      cases hit; unfold lowerNonLabelItem at hnl; dsimp only at hnl
      obtain ⟨pkt, hp, hnl⟩ := bind_ok_inv hnl
      simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
      refine ofEnc (rc1 := { shortBranches := #[!near], alignLoopHeaders := false }) (br' := 1) ?_
      unfold encodeDirectiveAt; dsimp only; rw [hbr]; dsimp only [bind, Except.bind]
      change (resolveBranchPacket isJcc (!near) cc delta >>=
        fun p => .ok (encodePacket p, 1)) = .ok (encodePacket pkt, 1); rw [hp]; rfl
  | none =>
    rw [hbr] at hit; dsimp only at hit
    cases hrc : isRelCallInstr ins with
    | some res =>
      rw [hrc] at hit; dsimp only [bind, Except.bind] at hit
      cases res with | error _ => cases hit | ok tgt =>
      cases tgt with
      | inl sym =>
        cases hit; obtain ⟨hneSym, disp, hel, hinsEq⟩ := isRelCallInstr_inl_elim hrc
        unfold lowerNonLabelItem at hnl
        cases hExt : isExtSym sym with
        | false =>
          simp only [hExt, Bool.false_eq_true, ↓reduceIte] at hnl
          cases hlkp : labelsMap.get? sym with | none => rw [hlkp] at hnl; cases hnl | some tpc =>
          rw [hlkp] at hnl; dsimp only at hnl
          obtain ⟨d32, hc32, hnl⟩ := bind_ok_inv hnl
          simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
          refine ofEnc (rc1 := .allRel32) (br' := 0) ?_
          unfold encodeDirectiveAt; dsimp only; rw [hbr, hrc]
          dsimp only [bind, Except.bind]; rw [hlkp]; dsimp only; rw [hc32]
        | true =>
          simp only [hExt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hnl
          rcases hnl with ⟨rfl, rfl⟩
          exact lowerNonLabelItem_relCall_ext_sound hneSym hel hinsEq hle hext
      | inr delta =>
        cases hit; unfold lowerNonLabelItem at hnl; dsimp only at hnl
        obtain ⟨d32, hc32, hnl⟩ := bind_ok_inv hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
        refine ofEnc (rc1 := .allRel32) (br' := 0) ?_
        unfold encodeDirectiveAt; dsimp only; rw [hbr, hrc]
        dsimp only [bind, Except.bind]; rw [hc32]
    | none =>
      rw [hrc] at hit; dsimp only at hit
      cases hrip : ripAddrOfInstr? ins with
      | none =>
        rw [hrip] at hit; dsimp only at hit
        obtain ⟨pkt, hpk, hit⟩ := bind_ok_inv hit; cases hit
        unfold lowerNonLabelItem at hnl
        simp only [Except.ok.injEq, Prod.mk.injEq] at hnl; rcases hnl with ⟨rfl, rfl⟩
        have hdec := fun tail => encodeNonBranchPacket_sound (pc := baseAddr + Int64.ofNat curPc)
          (labels := labels) tail hpk (fun _ _ hr => nomatch hr)
        have ⟨h1, h15⟩ := xedKrakenDecodeRel_len_bounds (hdec [])
        exact ⟨h1, h15, hle, fun tail => hext.symm ▸ hdec tail⟩
      | some a =>
        rw [hrip] at hit; dsimp only at hit
        have hbaseRip : a.base = some .rip := ripAddrOfInstr?_base_rip hrip
        cases hel : extractRelLabel? a.disp with
        | some sym =>
          rw [hel] at hit; dsimp only at hit
          by_cases hem : sym.isEmpty = true; · simp [hem] at hit
          simp only [hem, Bool.false_eq_true, ↓reduceIte] at hit
          obtain ⟨pkt, hpk, hit⟩ := bind_ok_inv hit
          obtain ⟨r3, d0, hmod, hok⟩ := modrm_ripRel_of_ok hit; cases hok
          cases hExt : isExtSym sym with
          | false => rw [hExt] at hnl; exact lowerNonLabelItem_localRip_sound hlbl hnl hle hext
          | true =>
            rw [hExt] at hnl
            exact lowerNonLabelItem_extRip_sound hrip hbaseRip hel (Bool.eq_false_iff.mpr hem)
              hpk hmod hnl hle hext
        | none =>
          rw [hel] at hit; dsimp only at hit
          obtain ⟨pkt, _, hit⟩ := bind_ok_inv hit
          obtain ⟨_, _, _, hok⟩ := modrm_ripRel_of_ok hit; cases hok
          exact lowerNonLabelItem_localRip_sound hlbl hnl hle hext

private theorem lowerItemsAux_map_acc
    (lh lg : String → Bool) (lm : Std.HashMap String Nat) (ce : Nat) (si : String → Bool) :
    ∀ (pairs : List (LowerAsmItem × Bool)) (buf : ByteArray)
      (lblAcc : List ElfLabel) (relAcc : List ElfReloc),
      lowerItemsAux lh lg lm ce buf lblAcc relAcc pairs si =
        (lowerItemsAux lh lg lm ce buf [] [] pairs si).map
          (fun (b, ls, rs) => (b, lblAcc.reverse ++ ls, relAcc.reverse ++ rs)) := by
  intro pairs; induction pairs with
  | nil =>
    intro buf lblAcc relAcc; dsimp only [lowerItemsAux]
    cases (buf.size == ce); · rfl
    simp only [↓reduceIte, Except.map, List.reverse_nil, List.append_nil]
  | cons p rest ih =>
    rcases p with ⟨it, near⟩; intro buf lblAcc relAcc; cases it with
    | label l =>
      dsimp only [lowerItemsAux]
      cases lm.get? l != some (pushBytes buf (encodeNop (alignPadForLabel lh l buf.size si))).size
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih _ (_ :: lblAcc) relAcc, ih _ [_] []]
        cases lowerItemsAux lh lg lm ce
            (pushBytes buf (encodeNop (alignPadForLabel lh l buf.size si))) [] [] rest si with
        | error _ => rfl
        | ok _ =>
          simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc]
      · rfl
    | _ =>
      dsimp only [lowerItemsAux, bind, Except.bind]
      cases lowerNonLabelItem lm buf.size _ near with
      | error _ => rfl
      | ok res =>
        rcases res with ⟨bs, r?⟩; cases r? with
        | none => exact ih _ lblAcc relAcc
        | some r0 =>
          dsimp only; rw [ih _ lblAcc (r0 :: relAcc), ih _ [] [r0]]
          cases lowerItemsAux lh lg lm ce (pushBytes buf bs) [] [] rest si with
          | error _ => rfl
          | ok _ =>
            simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.append_assoc]

private theorem lowerItemsAux_prefix_bytes
    (lh lg : String → Bool) (lm : Std.HashMap String Nat) (ce : Nat) (si : String → Bool) :
    ∀ (pairs : List (LowerAsmItem × Bool)) (buf : ByteArray)
      (lblAcc : List ElfLabel) (relAcc : List ElfReloc)
      (outBuf : ByteArray) (outLbls : List ElfLabel) (outRelocs : List ElfReloc),
      lowerItemsAux lh lg lm ce buf lblAcc relAcc pairs si = .ok (outBuf, outLbls, outRelocs) →
      buf.size ≤ outBuf.size ∧ ∃ tail, outBuf.data.toList = buf.data.toList ++ tail := by
  intro pairs; induction pairs with
  | nil =>
    intro buf _ _ _ _ _ h; dsimp only [lowerItemsAux] at h
    cases hc : (buf.size == ce) with
    | false => rw [hc, ite_eq_right Bool.false_ne_true] at h; cases h
    | true =>
      rw [hc, ite_eq_left rfl] at h; cases h; exact ⟨Nat.le_refl _, [], (List.append_nil _).symm⟩
  | cons p rest ih =>
    rcases p with ⟨it, near⟩; intro buf _ _ _ _ _ h; cases it with
    | label l =>
      dsimp only [lowerItemsAux] at h
      let nopBs := encodeNop (alignPadForLabel lh l buf.size si)
      cases hc : (lm.get? l != some (pushBytes buf nopBs).size) with
      | true => rw [hc, ite_eq_left rfl] at h; cases h
      | false =>
        rw [hc, ite_eq_right Bool.false_ne_true] at h
        have ⟨hle, tail, htl⟩ := ih _ _ _ _ _ _ h
        change (pushBytes buf nopBs).size ≤ _ at hle
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) (pushBytes_size buf nopBs ▸ hle),
          nopBs ++ tail, by rw [htl, pushBytes_data_toList, List.append_assoc]⟩
    | _ =>
      dsimp only [lowerItemsAux] at h
      obtain ⟨⟨bs, _⟩, _, h⟩ := bind_ok_inv h
      have ⟨hle, tail, htl⟩ := ih _ _ _ _ _ _ h
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) (pushBytes_size buf bs ▸ hle), bs ++ tail,
        by rw [htl, pushBytes_data_toList, List.append_assoc]⟩

private theorem extract_of_pushBytes_prefix {buf outBuf : ByteArray} {bs tail : List UInt8}
    (htl : outBuf.data.toList = (pushBytes buf bs).data.toList ++ tail) :
    buf.size + bs.length ≤ outBuf.size ∧
    (outBuf.extract buf.size (buf.size + bs.length)).data.toList = bs := by
  have hlenOut : outBuf.size = outBuf.data.toList.length := by
    rw [ByteArray.size, Array.size_eq_length_toList]
  have hlenBuf : buf.size = buf.data.toList.length := by
    rw [ByteArray.size, Array.size_eq_length_toList]
  rw [pushBytes_data_toList, List.append_assoc] at htl
  refine ⟨by rw [hlenOut, htl, List.length_append, List.length_append, ← hlenBuf, ← Nat.add_assoc]
             exact Nat.le_add_right _ _, ?_⟩
  rw [byteArray_toList_extract, htl, hlenBuf, List.drop_append_of_le_length (Nat.le_refl _),
    List.drop_length, List.nil_append, Nat.add_sub_cancel_left,
    List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem directiveToItem_instr_ne_label {isExtSym : String → Bool} {ins : Instr}
    {it : LowerAsmItem} (hit : directiveToItem isExtSym (.instr ins) = .ok it) :
    ∀ l, it ≠ .label l := by
  intro l heq; subst heq; unfold directiveToItem at hit; dsimp only at hit
  cases hbr : isRelBranchInstr ins with
  | some br =>
    rcases br with ⟨_, _, res⟩; rw [hbr] at hit; dsimp only [bind, Except.bind] at hit
    cases res with | error _ => cases hit | ok tgt => cases tgt <;> cases hit
  | none =>
    rw [hbr] at hit; dsimp only at hit
    cases hrc : isRelCallInstr ins with
    | some res =>
      rw [hrc] at hit; dsimp only [bind, Except.bind] at hit
      cases res with | error _ => cases hit | ok tgt => cases tgt <;> cases hit
    | none =>
      rw [hrc] at hit; dsimp only at hit
      cases hrip : ripAddrOfInstr? ins with
      | none =>
        rw [hrip] at hit; dsimp only at hit; obtain ⟨_, _, hit⟩ := bind_ok_inv hit; cases hit
      | some a =>
        rw [hrip] at hit; dsimp only at hit
        cases hel : extractRelLabel? a.disp with
        | none =>
          rw [hel] at hit; dsimp only at hit; obtain ⟨_, _, hit⟩ := bind_ok_inv hit
          obtain ⟨_, _, _, hok⟩ := modrm_ripRel_of_ok hit; cases hok
        | some sym =>
          rw [hel] at hit; dsimp only at hit
          cases hem : sym.isEmpty with
          | true => rw [hem, ite_eq_left rfl] at hit; cases hit
          | false =>
            rw [hem, ite_eq_right Bool.false_ne_true] at hit
            obtain ⟨_, _, hit⟩ := bind_ok_inv hit
            obtain ⟨_, _, _, hok⟩ := modrm_ripRel_of_ok hit; cases hok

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
      X64RelocDirsSound outBuf baseAddr labels dirs outLbls outRelocs buf.size outBuf.size := by
  have hprefExt : ∀ {pairs buf bs outB ls rs},
      lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd (pushBytes buf bs) [] [] pairs
        isSmallInner = .ok (outB, ls, rs) →
      (pushBytes buf bs).size ≤ outB.size ∧ buf.size + bs.length ≤ outB.size ∧
      (outB.extract buf.size (buf.size + bs.length)).data.toList = bs := by
    intro pairs buf bs outB ls rs hrec
    have ⟨hle, _, htl⟩ := lowerItemsAux_prefix_bytes isLoopHdr isGlobal labelsMap codeEnd
      isSmallInner _ _ _ _ _ _ _ hrec
    have ⟨hsLe, hsEq⟩ := extract_of_pushBytes_prefix (buf := buf) (bs := bs) htl
    exact ⟨hle, hsLe, hsEq⟩
  intro dirs; induction dirs with
  | nil =>
    intro items nears buf outBuf outLbls outRelocs hb _ hl
    dsimp only [buildItemsAux, List.reverse_nil] at hb; cases hb
    dsimp only [List.zip_nil_left, lowerItemsAux] at hl
    cases hc : (buf.size == codeEnd) with
    | false => rw [hc, ite_eq_right Bool.false_ne_true] at hl; cases hl
    | true =>
      rw [hc, ite_eq_left rfl] at hl; cases hl
      exact ⟨rfl, (fun _ hm => by cases hm), .nil buf.size⟩
  | cons d rest ih =>
    intro items nears buf outBuf outLbls outRelocs hb hlen hl
    obtain ⟨it, its', hit, hrest, rfl⟩ := buildItemsAux_cons_inv hb
    cases nears with | nil => cases hlen | cons near nears' =>
    have hlen' : nears'.length = its'.length := Nat.succ.inj hlen
    dsimp only [List.zip_cons_cons] at hl
    cases d with
    | label l =>
      dsimp only [directiveToItem] at hit; cases hit; dsimp only [lowerItemsAux] at hl
      let pad := alignPadForLabel isLoopHdr l buf.size isSmallInner
      let nopBytes := encodeNop pad; let buf' := pushBytes buf nopBytes
      cases hlblEq : (labelsMap.get? l != some buf'.size) with
      | true => rw [hlblEq, ite_eq_left rfl] at hl; cases hl
      | false =>
        rw [hlblEq, ite_eq_right Bool.false_ne_true] at hl
        let lbl0 : ElfLabel :=
          { name := l, offset := buf'.size, isGlobal := isGlobal l,
            isLocalBlock := !isGlobal l && LeanQbe.T.PrintAlignCommon.isLocalLabel l }
        have hgetL : labelsMap.get? l = some buf'.size := by simpa [bne, beq_iff_eq] using hlblEq
        rw [lowerItemsAux_map_acc isLoopHdr isGlobal labelsMap codeEnd isSmallInner
          (its'.zip nears') buf' [lbl0] []] at hl
        cases hrec : lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' [] []
            (its'.zip nears') isSmallInner with
        | error _ => rw [hrec] at hl; cases hl
        | ok rres =>
          rcases rres with ⟨outBuf', restLbls, restRels⟩; rw [hrec] at hl
          simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append] at hl
          obtain ⟨houtEq, rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hl); subst houtEq
          have ⟨hlePref, hsliceLe, hsliceEq⟩ := hprefExt hrec
          have hpadLe := alignPadForLabel_le_31 isLoopHdr l buf.size isSmallInner
          have hpadLen := encodeNop_length_eq pad hpadLe
          have hksSum := splitNopPad_sum pad
          have hnopEq : nopBytes = (splitNopPad pad).flatMap encodeNopOne := by
            dsimp only [nopBytes, encodeNop]; rw [ite_eq_left hpadLe]
          have hnopSnd := nopPad_sound_of_slice outBuf' baseAddr labels (splitNopPad pad) buf.size
            (splitNopPad_bounds pad) (by rw [hksSum, ← hpadLen]; exact hsliceLe)
            (by rw [← hnopEq, hksSum, ← hpadLen]; exact hsliceEq)
          have hbuf'Sz : buf'.size = buf.size + (splitNopPad pad).sum := by
            rw [pushBytes_size, hpadLen, hksSum]
          have ⟨hmap, hoffs, hrestSnd⟩ :=
            ih its' nears' buf' outBuf' restLbls outRelocs hrest hlen' hrec
          refine ⟨congrArg (l :: ·) hmap, fun lbl hmem => ?_,
            .label l (splitNopPad pad) lbl0 rest restLbls outRelocs buf.size outBuf'.size
              hnopSnd rfl hbuf'Sz (by rw [← hbuf'Sz]; exact hlbl l buf'.size hgetL)
              (hbuf'Sz ▸ hrestSnd)⟩
          rcases List.mem_cons.mp hmem with rfl | hmemR
          · exact ⟨hlePref, hlbl l buf'.size hgetL⟩
          · exact hoffs lbl hmemR
    | byteArray a =>
      dsimp only [directiveToItem] at hit; cases hit
      dsimp only [lowerItemsAux, lowerNonLabelItem, bind, Except.bind] at hl
      have ⟨_, hsliceLe, hsliceEq⟩ := hprefExt hl
      have hlenA : a.data.toList.length = a.size := Array.length_toList
      have hbuf'Sz : (pushBytes buf a.data.toList).size = buf.size + a.size := by
        rw [pushBytes_size, hlenA]
      have ⟨hmap, hoffs, hrestSnd⟩ := ih its' nears' _ outBuf outLbls outRelocs hrest hlen' hl
      exact ⟨hmap, hoffs, .byteArray a rest outLbls outRelocs buf.size outBuf.size
        (hlenA ▸ hsliceLe) (hlenA ▸ hsliceEq) (hbuf'Sz ▸ hrestSnd)⟩
    | word n e =>
      dsimp only [directiveToItem] at hit
      cases hew : evalWordBytesX64 n e with
      | none => rw [hew] at hit; cases hit
      | some wbs =>
        rw [hew] at hit; cases hit
        dsimp only [lowerItemsAux, lowerNonLabelItem, bind, Except.bind] at hl
        have ⟨_, hsliceLe, hsliceEq⟩ := hprefExt hl
        have ⟨hmap, hoffs, hrestSnd⟩ := ih its' nears' _ outBuf outLbls outRelocs hrest hlen' hl
        exact ⟨hmap, hoffs, .word n e wbs rest outLbls outRelocs buf.size outBuf.size
          hew hsliceLe hsliceEq (pushBytes_size buf wbs ▸ hrestSnd)⟩
    | align _ _ | nop _ | nops _ => dsimp only [directiveToItem] at hit; cases hit
    | instr ins =>
      have hlStep : (do
          let (bs, rel?) ← lowerNonLabelItem labelsMap buf.size it near
          let buf' := pushBytes buf bs
          let relAcc' := match rel? with | some r => [r] | none => []
          lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' [] relAcc'
            (its'.zip nears') isSmallInner) = .ok (outBuf, outLbls, outRelocs) := by
        cases it with
        | label l => exact absurd rfl (directiveToItem_instr_ne_label hit l)
        | fixed _ | relBranch _ _ _ _ | relImmBranch _ _ _ | callSym _ _ | callImm _
        | ripInstr _ _ _ _ _ => exact hl
      obtain ⟨⟨bs, r?⟩, hnl, hlStep⟩ := bind_ok_inv hlStep
      dsimp only at hlStep
      let buf' := pushBytes buf bs
      have hbuf'Sz : buf'.size = buf.size + bs.length := pushBytes_size buf bs
      cases r? with
      | none =>
        have ⟨_, hsliceLe, hsliceEq⟩ := hprefExt hlStep
        have ⟨hmap, hoffs, hrestSnd⟩ :=
          ih its' nears' buf' outBuf outLbls outRelocs hrest hlen' hlStep
        exact ⟨hmap, hoffs, .instrNoReloc ins bs.length rest outLbls outRelocs buf.size
          outBuf.size (lowerNonLabelItem_instr_sound hlbl hit hnl hsliceLe hsliceEq)
          (hbuf'Sz ▸ hrestSnd)⟩
      | some r0 =>
        rw [lowerItemsAux_map_acc isLoopHdr isGlobal labelsMap codeEnd isSmallInner
          (its'.zip nears') buf' [] [r0]] at hlStep
        cases hrec : lowerItemsAux isLoopHdr isGlobal labelsMap codeEnd buf' [] []
            (its'.zip nears') isSmallInner with
        | error _ => rw [hrec] at hlStep; cases hlStep
        | ok rres =>
          rcases rres with ⟨outBuf', restLbls, restRels⟩; rw [hrec] at hlStep
          simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at hlStep
          rcases hlStep with ⟨houtEq, rfl, rfl⟩; subst houtEq
          have ⟨_, hsliceLe, hsliceEq⟩ := hprefExt hrec
          have ⟨hmap, hoffs, hrestSnd⟩ :=
            ih its' nears' buf' outBuf' restLbls restRels hrest hlen' hrec
          exact ⟨hmap, hoffs, .instrReloc ins bs.length r0 rest restLbls restRels buf.size
            outBuf'.size (lowerNonLabelItem_instr_sound hlbl hit hnl hsliceLe hsliceEq)
            (hbuf'Sz ▸ hrestSnd)⟩

private theorem nopPad_sound_of_codeBlobRefines {rc : RelaxChoices} {prog : Kraken.X64.Program}
    {baseAddr : Int64} {bytes : ByteArray}
    (href : CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
      prog (mkX64V2Layout rc prog baseAddr) (CodeBlob.mkChecked .x86_64 bytes)) :
    ∀ (ks : List Nat) (i : Nat),
      (∀ k ∈ ks, 1 ≤ k ∧ k ≤ 9) → i + ks.length ≤ prog.length →
      (∀ (j : Nat) (hj : j < ks.length), prog[i + j]? = some (nopDir ks[j])) →
      let exe := (mkX64V2Layout rc prog baseAddr).apply prog
      exe.sizeBefore (i + ks.length) = exe.sizeBefore i + ks.sum ∧
      X64NopPadSound bytes baseAddr (x64LabelsOf exe) (exe.sizeBefore i) ks := by
  intro ks; induction ks with
  | nil => intro _ _ _ _; exact ⟨by simp, trivial⟩
  | cons k rest ih =>
    intro i hks hle hget
    let lay := mkX64V2Layout rc prog baseAddr
    let exe := lay.apply prog
    have ⟨hk1, hk9⟩ := hks k List.mem_cons_self
    have hi : i < prog.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) hle
    have hgi : prog[i]? = some (nopDir k) := hget 0 (Nat.zero_lt_succ _)
    have hprogI : prog[i] = nopDir k :=
      Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hgi)
    have hcur := href.2.2 i hi; simp only [hprogI, nopDir] at hcur
    have hlaySz : lay.size (nopDir k) i = k := by
      change v2InstrSize rc prog i = k; dsimp only [v2InstrSize]; rw [hgi]
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega
    have hsb1 : exe.sizeBefore (i + 1) = exe.sizeBefore i + k := by
      rw [exe_sizeBefore_succ (rc := rc) (baseAddr := baseAddr) hi, hprogI, hlaySz]
    have hleBytes : exe.sizeBefore i + k ≤ bytes.size := by
      have hpl : exe.program.length = prog.length := by
        simp [exe, Kraken.LayoutSpec.apply, Kraken.Layout.apply]
      have hsz : bytes.size = exe.sizeBefore prog.length := href.1
      rw [← hsb1, hsz, ← hpl]; exact Kraken.Executable.sizeBefore_le_total _ (i + 1)
    have hdec : ∀ tail : List UInt8,
        XedKrakenDecodeRel ((bytes.extract (exe.sizeBefore i) (exe.sizeBefore i + k)).data.toList
          ++ tail) k (let p := nopWidths k; .regular p.1 p.2 .nop)
          (baseAddr + Int64.ofNat (exe.sizeBefore i))
          (x64LabelsOf exe) := fun tail => by
      have h1 := hcur.2.2 tail; dsimp only [CodeBlob.mkChecked, Kraken.Executable.addrOf] at h1
      rwa [show lay.size (.instr (let p := nopWidths k; .regular p.1 p.2 .nop)) i = k
        from hlaySz] at h1
    have haddEq : i + (k :: rest).length = i + 1 + rest.length := by
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
    have ⟨hsbRest, hpadRest⟩ := ih (i + 1)
      (fun j hj => hks j (List.mem_cons_of_mem _ hj)) (haddEq ▸ hle)
      (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hget (j + 1) (Nat.succ_lt_succ hj))
    refine ⟨by rw [haddEq, hsbRest, hsb1, List.sum_cons, Nat.add_assoc],
      hk1, hk9, hleBytes, hdec, hsb1 ▸ hpadRest⟩

private theorem closed_dirs_to_relocDirsSound {rc : RelaxChoices} {prog : Kraken.X64.Program}
    {baseAddr : Int64} {bytes : ByteArray}
    {lbls : Std.HashMap String Nat} {totalSz : Nat} {isGlobal : String → Bool}
    (hp1 : pass1Layout rc prog = .ok (lbls, totalSz))
    (ha : assembleX64With rc prog none = .ok (CodeBlob.mkChecked .x86_64 bytes))
    (hhu : ∃ hsmall : ((mkX64V2Layout rc prog baseAddr).apply prog).sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64V2Host prog (mkX64V2Layout rc prog baseAddr) hsmall))
    (href : CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
      prog (mkX64V2Layout rc prog baseAddr) (CodeBlob.mkChecked .x86_64 bytes)) :
    ∀ {dirs subProg : Kraken.X64.Program} {i : Nat} {subLbls : List ElfLabel},
      DirsNopPadded dirs subProg →
      i ≤ prog.length →
      subProg = prog.drop i →
      collectLabelsFromDirs isGlobal lbls subProg = .ok subLbls →
      let exe := (mkX64V2Layout rc prog baseAddr).apply prog
      X64RelocDirsSound bytes baseAddr (x64LabelsOf exe) dirs subLbls []
        (exe.sizeBefore i) bytes.size := by
  intro dirs subProg i subLbls hpad hi hdrop hcol exe
  have hcolLbl : ∀ {l rest' idx subLbls'},
      idx < prog.length → prog[idx]? = some (.label l) →
      collectLabelsFromDirs isGlobal lbls (.label l :: rest') = .ok subLbls' →
      ∃ lbl tailLbls, subLbls' = lbl :: tailLbls ∧
        collectLabelsFromDirs isGlobal lbls rest' = .ok tailLbls ∧
        lbl.name = l ∧ lbl.offset = exe.sizeBefore idx ∧
        x64LabelsOf exe l = baseAddr + Int64.ofNat (exe.sizeBefore idx) ∧
        exe.sizeBefore (idx + 1) = exe.sizeBefore idx := by
    intro l rest' idx subLbls' hidx hgetL hcl
    dsimp only [collectLabelsFromDirs] at hcl
    cases hg : lbls.get? l with | none => rw [hg] at hcl; cases hcl | some off =>
    rw [hg] at hcl; dsimp only at hcl
    obtain ⟨tailLbls, hct, hcl⟩ := bind_ok_inv hcl; cases hcl
    have hlEq := pass1Layout_label_eq_sizeBefore hp1 ha baseAddr idx l hgetL
    rw [show lbls.get? l = lbls[l]? from rfl, hlEq, Option.some.injEq] at hg
    obtain ⟨hsmall, hu⟩ := hhu
    have haddr := x64V2Host_label_eq_addrOf_of_unique prog (mkX64V2Layout rc prog baseAddr)
      hsmall hu hgetL
    have hsb := exe_sizeBefore_succ (rc := rc) (baseAddr := baseAddr) hidx
    rw [Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hgetL)] at hsb
    exact ⟨_, tailLbls, rfl, hct, rfl, hg.symm, by rw [haddr, Kraken.Executable.addrOf]; rfl,
      by simpa only [Kraken.LayoutSpec.size, Nat.add_zero] using hsb⟩
  induction hpad generalizing i subLbls with
  | nil =>
    dsimp only [collectLabelsFromDirs] at hcol; cases hcol
    have heq : i = prog.length := Nat.le_antisymm hi (List.drop_eq_nil_iff.mp hdrop.symm)
    have hsz : bytes.size = exe.sizeBefore prog.length := href.1
    subst heq; rw [hsz]; exact .nil _
  | @label l ks hks rest rest' hpadRest ih =>
    have hlenDrop : ks.length + (rest'.length + 1) = prog.length - i := by
      simpa only [List.length_append, List.length_map, List.length_cons] using
        (show (ks.map nopDir ++ .label l :: rest').length = prog.length - i by
          rw [hdrop, List.length_drop])
    have hik : i + ks.length < prog.length := by
      have h2 := Nat.add_le_add_left (show ks.length + 1 ≤ prog.length - i by
        rw [← hlenDrop]; exact Nat.add_le_add_left (Nat.le_add_left 1 _) _) i
      rwa [Nat.add_sub_of_le hi, ← Nat.add_assoc] at h2
    have hgetKs : ∀ (j : Nat) (hj : j < ks.length), prog[i + j]? = some (nopDir ks[j]) := by
      intro j hj
      simpa [List.getElem?_drop] using (show (prog.drop i)[j]? = some (nopDir ks[j]) by
        rw [← hdrop, List.getElem?_append_left (by simp [hj]), List.getElem?_map,
          List.getElem?_eq_getElem hj]; rfl)
    have ⟨hsbPad, hpadSnd⟩ :=
      nopPad_sound_of_codeBlobRefines href ks i hks (Nat.le_of_lt hik) hgetKs
    have hcolDrop : collectLabelsFromDirs isGlobal lbls (.label l :: rest') = .ok subLbls := by
      have hskip : ∀ (ms : List Nat) (tl : List Directive),
          collectLabelsFromDirs isGlobal lbls (ms.map nopDir ++ tl) =
            collectLabelsFromDirs isGlobal lbls tl := fun ms tl => by
        induction ms with | nil => rfl | cons _ _ ihms => exact ihms
      rwa [hskip] at hcol
    have hgetL : prog[i + ks.length]? = some (.label l) := by
      simpa [List.getElem?_drop] using (show (prog.drop i)[ks.length]? = some (.label l) by
        rw [← hdrop, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl)
    obtain ⟨lbl, tailLbls, rfl, hcolTail, hnm, hoff, haddr, hsbL⟩ := hcolLbl hik hgetL hcolDrop
    have hdropRest : rest' = prog.drop (i + ks.length + 1) := by
      have hd1 := congrArg (List.drop (ks.length + 1)) hdrop
      have hmapLen : (ks.map nopDir).length = ks.length := List.length_map (f := nopDir)
      rw [List.drop_drop, List.drop_append, List.drop_eq_nil_of_le (hmapLen ▸ Nat.le_succ _),
        List.nil_append, hmapLen, Nat.add_sub_cancel_left, List.drop_succ_cons,
        List.drop_zero] at hd1
      exact hd1
    exact .label l ks lbl rest tailLbls [] (exe.sizeBefore i) bytes.size
      hpadSnd hnm (hoff.trans hsbPad) (hsbPad ▸ haddr)
      ((hsbL.trans hsbPad) ▸ ih (Nat.succ_le_of_lt hik) hdropRest hcolTail)
  | @cons d rest rest' hpadRest ih =>
    have hi_lt : i < prog.length := by
      cases Nat.lt_or_ge i prog.length with
      | inl h => exact h | inr h => rw [List.drop_of_length_le h] at hdrop; cases hdrop
    rw [List.drop_eq_getElem_cons hi_lt] at hdrop; injection hdrop with hdi hdrop'
    have hgi : prog[i]? = some d := by rw [List.getElem?_eq_getElem hi_lt, hdi]
    have hsbStep : exe.sizeBefore (i + 1) =
        exe.sizeBefore i + (mkX64V2Layout rc prog baseAddr).size d i := by
      rw [exe_sizeBefore_succ (rc := rc) (baseAddr := baseAddr) hi_lt, ← hdi]
    have hleNext : exe.sizeBefore (i + 1) ≤ bytes.size := by
      have hpl : exe.program.length = prog.length := by
        simp [exe, Kraken.LayoutSpec.apply, Kraken.Layout.apply]
      have hsz : bytes.size = exe.sizeBefore prog.length := href.1
      rw [hsz, ← hpl]; exact Kraken.Executable.sizeBefore_le_total _ (i + 1)
    cases d with
    | label l =>
      obtain ⟨lbl, tailLbls, rfl, hcolTail, hnm, hoff, haddr, hsbL⟩ := hcolLbl hi_lt hgi hcol
      exact .label l [] lbl rest tailLbls [] (exe.sizeBefore i) bytes.size trivial hnm
        (by simpa using hoff) (by simpa using haddr)
        (by simpa [hsbL] using ih (Nat.succ_le_of_lt hi_lt) hdrop' hcolTail)
    | byteArray a =>
      dsimp only [collectLabelsFromDirs] at hcol
      have hcur := href.2.2 i hi_lt; simp only [← hdi] at hcur
      have hsb1 : exe.sizeBefore (i + 1) = exe.sizeBefore i + a.size := hsbStep
      exact .byteArray a rest subLbls [] (exe.sizeBefore i) bytes.size (hsb1 ▸ hleNext) hcur
        (hsb1 ▸ ih (Nat.succ_le_of_lt hi_lt) hdrop' hcol)
    | word n e =>
      dsimp only [collectLabelsFromDirs] at hcol
      have hcur := href.2.2 i hi_lt; simp only [← hdi] at hcur
      obtain ⟨wbs, hew, hext⟩ := hcur
      have hwlen : wbs.length = n := evalWordBytesX64_length hew
      have hsb1 : exe.sizeBefore (i + 1) = exe.sizeBefore i + wbs.length := by
        simpa only [Kraken.LayoutSpec.size, hwlen] using hsbStep
      exact .word n e wbs rest subLbls [] (exe.sizeBefore i) bytes.size
        hew (hsb1 ▸ hleNext) (hwlen.symm ▸ hext) (hsb1 ▸ ih (Nat.succ_le_of_lt hi_lt) hdrop' hcol)
    | align _ _ | nop _ | nops _ =>
      have hcur := href.2.2 i hi_lt; rw [← hdi] at hcur; exact False.elim hcur
    | instr ins =>
      dsimp only [collectLabelsFromDirs] at hcol
      have hcur := href.2.2 i hi_lt; simp only [← hdi] at hcur
      let sz := (mkX64V2Layout rc prog baseAddr).size (.instr ins) i
      exact .instrNoReloc ins sz rest subLbls [] (exe.sizeBefore i) bytes.size
        ⟨hcur.1, hcur.2.1, hsbStep ▸ hleNext, fun tail => hcur.2.2 tail⟩
        (hsbStep ▸ ih (Nat.succ_le_of_lt hi_lt) hdrop' hcol)

private theorem dirDefinedLabels_eq_definedLabels :
    ∀ dirs : Kraken.X64.Program, dirDefinedLabels dirs = _root_.Program.definedLabels dirs := by
  intro dirs; induction dirs with
  | nil => rfl
  | cons d _ ih => cases d with | label l => exact congrArg (l :: ·) ih | _ => exact ih

private theorem dirsNopPadded_refl : ∀ dirs : Kraken.X64.Program, DirsNopPadded dirs dirs := by
  intro dirs; induction dirs with | nil => exact .nil | cons d _ ih => exact .cons d ih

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
  have hClosed : ∀ {rc dirs' lbls totalSz isGlobal},
      DirsNopPadded dirs dirs' → lm.relocs = [] →
      pass1Layout rc dirs' = .ok (lbls, totalSz) →
      assembleX64With rc dirs' none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) →
      collectLabelsFromDirs isGlobal lbls dirs' = .ok lm.labels →
      (lm.labels.map (·.name)).Nodup ∧
      (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
      ∃ labels : Kraken.Label → Int64,
        (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
        X64RelocDirsSound lm.bytes baseAddr labels dirs lm.labels lm.relocs 0 lm.bytes.size := by
    intro rc dirs' lbls totalSz isGlobal hpad hno hp1 ha hcol
    obtain ⟨hhu, href, hnd, hmem, _⟩ := closed_labels_sound_core hp1 ha hcol baseAddr
    have hds := closed_dirs_to_relocDirsSound hp1 ha hhu href hpad (Nat.zero_le _) rfl hcol
    rw [hno]
    refine ⟨hnd, fun lbl hlbl => let ⟨_, _, _, _, _, hle⟩ := hmem lbl hlbl; hle,
      x64LabelsOf ((mkX64V2Layout rc dirs' baseAddr).apply dirs'),
      fun lbl hlbl => let ⟨_, _, _, _, haddr, _⟩ := hmem lbl hlbl; haddr, ?_⟩
    simpa [Kraken.Executable.sizeBefore] using hds
  rcases lowerDirectives_cases globals dirs loopAlign bindLocal lm h with
    ⟨_, hno, _, rc, lbls, totalSz, isGlobal, hp1, ha, hcol⟩ |
    ⟨_, hno, _, rc, dirsAligned, lbls, totalSz, isGlobal, hpad, hp1, ha, hcol⟩ |
    ⟨_, _, isExtSym, itemsList, isNear, isLoopHdr, isGlobal, isSmallInner, labelsMap, codeEnd,
      hndDirs, hbuild, hszEq, hl⟩
  · exact hClosed (dirsNopPadded_refl dirs) hno hp1 ha hcol
  · exact hClosed hpad hno hp1 ha hcol
  · let labels : Kraken.Label → Int64 := fun sym =>
      match labelsMap.get? sym with | some off => baseAddr + Int64.ofNat off | none => baseAddr
    have hlbl : ∀ sym off, labelsMap.get? sym = some off →
        labels sym = baseAddr + Int64.ofNat off := fun sym off hs => by dsimp only [labels]; rw [hs]
    have ⟨hmap, hoffs, hds⟩ := lowerItemsAux_dirs_sound hlbl dirs itemsList isNear.toList
      (ByteArray.emptyWithCapacity codeEnd) lm.bytes lm.labels lm.relocs hbuild
      (by simpa [Array.length_toList] using hszEq) hl
    rw [show (ByteArray.emptyWithCapacity codeEnd).size = 0 from by
      change (Array.emptyWithCapacity codeEnd).size = 0; simp] at hds
    rw [dirDefinedLabels_eq_definedLabels] at hndDirs
    exact ⟨hmap ▸ hndDirs, fun lbl hlbl => (hoffs lbl hlbl).1, labels,
      fun lbl hlbl => (hoffs lbl hlbl).2, hds⟩

end LeanQbe.T.Amd64.AsmV2
