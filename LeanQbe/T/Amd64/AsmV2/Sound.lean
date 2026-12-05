module

public import Kraken.Layout
public import Kraken.ToBytes
public import Kraken.X64.WP.Host
public import LeanQbe.T.Asm.CodeBlob
public import LeanQbe.T.Amd64.AsmV2.Codec
public import LeanQbe.T.Amd64.AsmV2.XedMatchesKraken
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.LinkRec
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import Std.Data.HashMap.Lemmas

/-!
# Soundness of Parameterized x86-64 `CodeBlob` Assembler (`AsmV2.Sound`, `<= std3`)

Zero `sorry`, zero `bv_decide`, zero `native_decide`, zero `maxHeartbeats`. Connects
`assembleX64With rc prog entry?` directly to:
1. `mkX64V2Layout rc prog baseAddr` (`Kraken.Layout` + `Host.ofLayout` + `Host.LabelsUnique`).
2. `CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf`.
3. `x64AsmArch : AsmArch _root_.Instr ConstExpr`.
4. `linkedCert_codeBlob_sound` / `linkedCertScc_codeBlob_sound`: closed `LinkedCert` &
   `LinkedCertScc` end-to-end lifting onto both `Host.ofLayout` (`FnSpec`) and `CodeBlob` bytes.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.LinkRec
open LeanQbe.T.Amd64

/-! ## 1. `Kraken.Layout` / `Host.ofLayout` Adapter & Branch-Index Tracking -/

/-- Branch choice index update matching `dirByteLen` / `encodeDirectiveAt`. -/
@[expose] def brIdxStep : _root_.Directive → Nat → Nat
  | .instr ins, br => if (isRelBranchInstr ins).isSome then br + 1 else br
  | _, br => br

/-- Accumulated branch index at directive index `i` of `prog` starting from `br`. -/
@[expose] def brIdxAt : List _root_.Directive → Nat → Nat → Nat
  | [], _, br => br
  | _, 0, br => br
  | d :: rest, i + 1, br => brIdxAt rest i (brIdxStep d br)

theorem brIdxAt_succ (prog : List _root_.Directive) :
    ∀ (i br : Nat) (hi : i < prog.length),
      brIdxAt prog (i + 1) br = brIdxStep prog[i] (brIdxAt prog i br) := by
  induction prog with
  | nil => intro _ _ hi; simp at hi
  | cons d rest ih =>
    intro i br hi
    cases i with
    | zero => cases rest <;> rfl
    | succ k =>
      simp only [List.length_cons] at hi
      exact ih k (brIdxStep d br) (Nat.lt_of_succ_lt_succ hi)

theorem dirByteLen_brIdx {rc : RelaxChoices} {brIdx : Nat} {d : _root_.Directive}
    {sz brIdx' : Nat} (h : dirByteLen rc brIdx d = .ok (sz, brIdx')) :
    brIdx' = brIdxStep d brIdx := by
  cases d with
  | label l =>
    unfold dirByteLen at h
    by_cases hem : l.isEmpty = true <;> simp [hem] at h
    exact h.2.symm
  | byteArray _ =>
    simp only [dirByteLen, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | word n e =>
    unfold dirByteLen at h; dsimp only at h
    cases hew : evalWordBytesX64 n e <;> simp [hew] at h
    exact h.2.symm
  | instr ins =>
    unfold dirByteLen at h; dsimp only at h
    dsimp only [brIdxStep]
    cases hbr : isRelBranchInstr ins with
    | some br =>
      rcases br with ⟨isJcc, cc, res⟩
      rw [hbr] at h; dsimp only at h
      cases res with
      | error _ => simp [bind, Except.bind] at h
      | ok _ =>
        simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
        simp [h.2.symm]
    | none =>
      rw [hbr] at h; dsimp only [Option.isSome] at h ⊢
      cases hrc : isRelCallInstr ins with
      | some res =>
        rw [hrc] at h; dsimp only at h
        cases res with
        | error _ => simp [bind, Except.bind] at h
        | ok _ =>
          simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
          exact h.2.symm
      | none =>
        rw [hrc] at h; dsimp only at h
        cases hpk : encodeNonBranchPacket (fun _ _ => .ok 0#32) ins with
        | error _ => simp [hpk, bind, Except.bind] at h
        | ok _ =>
          simp only [hpk, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
          exact h.2.symm

/-- Exact per-instruction byte length at directive index `i`, defaulting to `1`. -/
@[expose] def v2InstrSize (rc : RelaxChoices) (prog : _root_.Program) (i : Nat) : Nat :=
  match prog[i]? with
  | some d =>
    match dirByteLen rc (brIdxAt prog i 0) d with
    | .ok (sz, _) => if sz = 0 then 1 else sz
    | .error _ => 1
  | none => 1

theorem v2InstrSize_pos (rc : RelaxChoices) (prog : _root_.Program) (i : Nat) :
    0 < v2InstrSize rc prog i := by
  dsimp only [v2InstrSize]
  cases prog[i]? with
  | none => exact Nat.zero_lt_one
  | some d =>
    dsimp only
    cases dirByteLen rc (brIdxAt prog i 0) d with
    | error _ => exact Nat.zero_lt_one
    | ok r =>
      dsimp only
      split <;> omega

/-- Variable-length `1..15`B `Kraken.Layout` matching `assembleX64With rc prog`. -/
@[expose, instance_reducible] def mkX64V2Layout (rc : RelaxChoices) (prog : _root_.Program)
    (baseAddr : Int64) : _root_.Layout where
  start := baseAddr
  instrSize := v2InstrSize rc prog
  instrSize_pos := v2InstrSize_pos rc prog

/-- Concrete `_root_.Host` from `prog`, `layout`, and `< 2^64` byte-size bound. -/
@[reducible, expose] def mkX64V2Host (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (Kraken.Layout.apply layout prog).sizeBefore prog.length < 2 ^ 64) : _root_.Host :=
  _root_.Host.ofLayout prog layout hsmall

/-- Label lookup function extracted from a concrete `Kraken.Executable`. -/
@[expose] def x64LabelsOf (exe : _root_.Executable) : Kraken.Label → Int64 :=
  (_root_.Executable.labels exe).label

theorem x64V2Host_labelsUnique_of_nodup (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (Kraken.Layout.apply layout prog).sizeBefore prog.length < 2 ^ 64)
    (hnd : (_root_.Program.definedLabels prog).Nodup) :
    @_root_.Host.LabelsUnique (mkX64V2Host prog layout hsmall) :=
  @_root_.Host.labelsUnique_of_nodup (mkX64V2Host prog layout hsmall) hnd

theorem x64V2Host_label_eq_addrOf_of_unique (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (Kraken.Layout.apply layout prog).sizeBefore prog.length < 2 ^ 64)
    (hu : @_root_.Host.LabelsUnique (mkX64V2Host prog layout hsmall))
    {l : Kraken.Label} {k : Nat} (hk : prog[k]? = some (.label l)) :
    x64LabelsOf (Kraken.Layout.apply layout prog) l =
      (Kraken.Layout.apply layout prog).addrOf k := by
  letI : _root_.Host := mkX64V2Host prog layout hsmall
  exact _root_.Host.label_eq_addrOf_of_unique hu hk

/-! ## 2. `pushBytes` & `ByteArray.extract` Readback Lemmas -/

theorem pushBytes_data_toList (buf : ByteArray) (bs : List UInt8) :
    (pushBytes buf bs).data.toList = buf.data.toList ++ bs := by
  induction bs generalizing buf with
  | nil => simp [pushBytes]
  | cons b bs ih =>
    simp only [pushBytes, List.foldl_cons] at ih ⊢
    rw [ih]
    have hp : (buf.push b).data.toList = buf.data.toList ++ [b] := by
      simp [ByteArray.push, Array.toList_push]
    rw [hp, List.append_assoc]
    rfl

theorem pushBytes_size (buf : ByteArray) (bs : List UInt8) :
    (pushBytes buf bs).size = buf.size + bs.length := by
  have hlen : ∀ a : ByteArray, a.size = a.data.toList.length := by
    intro a; rw [Array.length_toList]; rfl
  rw [hlen, hlen, pushBytes_data_toList, List.length_append]

theorem pushBytes_append (buf : ByteArray) (bs₁ bs₂ : List UInt8) :
    pushBytes (pushBytes buf bs₁) bs₂ = pushBytes buf (bs₁ ++ bs₂) := by
  simp only [pushBytes, List.foldl_append]

theorem byteArray_toList_extract (bs : ByteArray) (lo hi : Nat) :
    (bs.extract lo hi).data.toList = (bs.data.toList.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · have h1 : (bs.extract lo hi).data.toList.length = (bs.extract lo hi).size :=
      Array.length_toList
    have h2 : bs.data.toList.length = bs.size := Array.length_toList
    rw [h1, ByteArray.size_extract, List.length_take, List.length_drop, h2]
    omega
  · intro i h1 _
    have h1' : i < (bs.extract lo hi).size := by
      change i < (bs.extract lo hi).data.size
      rwa [← Array.length_toList]
    have hget := ByteArray.getElem_extract h1'
    change (bs.extract lo hi)[i] = ((bs.data.toList.drop lo).take (hi - lo))[i]
    rw [hget, List.getElem_take, List.getElem_drop]
    rfl

theorem pushBytes_extract_exact (acc : ByteArray) (bs tailBytes : List UInt8)
    {off : Nat} (hoff : acc.size = off) :
    ((pushBytes acc (bs ++ tailBytes)).extract off (off + bs.length)).data.toList = bs := by
  have hlen : acc.data.toList.length = off := by
    rw [Array.length_toList]; exact hoff
  rw [byteArray_toList_extract, pushBytes_data_toList, ← hlen, List.drop_left,
    Nat.add_sub_cancel_left, List.take_left]

/-! ## 3. Pass-1 Label Uniqueness & Dual-Pass Alignment -/

private theorem pass1Aux_preserves_not_mem (rc : RelaxChoices) :
    ∀ (rest : List _root_.Directive) (pc brIdx : Nat) (map lbls : Std.HashMap String Nat)
      (totalSz : Nat),
      pass1Aux rc rest pc brIdx map = .ok (lbls, totalSz) →
      ∀ s : String, map.contains s = true →
        lbls[s]? = map[s]? ∧ s ∉ _root_.Program.definedLabels rest
  | [], _, _, map, lbls, totalSz, h, s, _ => by
    simp only [pass1Aux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨rfl, by simp [_root_.Program.definedLabels]⟩
  | d :: rest, pc, brIdx, map, lbls, totalSz, h, s, hs => by
    unfold pass1Aux at h
    dsimp only [bind, Except.bind] at h
    cases d with
    | label l =>
      dsimp only at h
      by_cases hem : l.isEmpty = true
      · simp [hem] at h
      · by_cases hdup : map.contains l = true
        · simp [hem, hdup] at h
        · simp only [hem, hdup, Bool.false_eq_true, ↓reduceIte] at h
          cases hdbl : dirByteLen rc brIdx (.label l) with
          | error e => rw [hdbl] at h; cases h
          | ok r =>
            rw [hdbl] at h; dsimp only at h
            have hne : l ≠ s := by
              intro hls; subst hls; exact hdup hs
            have hcon' : (map.insert l pc).contains s = true := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert]
              have hbeq : (l == s) = false := beq_false_of_ne hne
              rw [hbeq]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rwa [← Std.HashMap.contains_eq_isSome_getElem?]
            have ih := pass1Aux_preserves_not_mem rc rest (pc + r.1) r.2 (map.insert l pc)
              lbls totalSz h s hcon'
            rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne] at ih
            refine ⟨ih.1, ?_⟩
            change s ∉ l :: _root_.Program.definedLabels rest
            rw [List.mem_cons, not_or]
            exact ⟨hne.symm, ih.2⟩
    | byteArray bs =>
      cases hdbl : dirByteLen rc brIdx (.byteArray bs) with
      | error e => rw [hdbl] at h; cases h
      | ok r =>
        rw [hdbl] at h; dsimp only at h
        have ih := pass1Aux_preserves_not_mem rc rest (pc + r.1) r.2 map lbls totalSz h s hs
        exact ⟨ih.1, by simpa [_root_.Program.definedLabels] using ih.2⟩
    | word n e =>
      cases hdbl : dirByteLen rc brIdx (.word n e) with
      | error e' => rw [hdbl] at h; cases h
      | ok r =>
        rw [hdbl] at h; dsimp only at h
        have ih := pass1Aux_preserves_not_mem rc rest (pc + r.1) r.2 map lbls totalSz h s hs
        exact ⟨ih.1, by simpa [_root_.Program.definedLabels] using ih.2⟩
    | instr ins =>
      cases hdbl : dirByteLen rc brIdx (.instr ins) with
      | error e => rw [hdbl] at h; cases h
      | ok r =>
        rw [hdbl] at h; dsimp only at h
        have ih := pass1Aux_preserves_not_mem rc rest (pc + r.1) r.2 map lbls totalSz h s hs
        exact ⟨ih.1, by simpa [_root_.Program.definedLabels] using ih.2⟩

private theorem pass1Aux_nodup (rc : RelaxChoices) :
    ∀ (rest : List _root_.Directive) (pc brIdx : Nat) (map lbls : Std.HashMap String Nat)
      (totalSz : Nat),
      pass1Aux rc rest pc brIdx map = .ok (lbls, totalSz) →
      (_root_.Program.definedLabels rest).Nodup
  | [], _, _, _, _, _, _ => by simp [_root_.Program.definedLabels]
  | d :: rest, pc, brIdx, map, lbls, totalSz, h => by
    unfold pass1Aux at h
    dsimp only [bind, Except.bind] at h
    cases d with
    | label l =>
      dsimp only at h
      by_cases hem : l.isEmpty = true
      · simp [hem] at h
      · by_cases hdup : map.contains l = true
        · simp [hem, hdup] at h
        · simp only [hem, hdup, Bool.false_eq_true, ↓reduceIte] at h
          cases hdbl : dirByteLen rc brIdx (.label l) with
          | error e => rw [hdbl] at h; cases h
          | ok r =>
            rw [hdbl] at h; dsimp only at h
            have hcon : (map.insert l pc).contains l = true := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert]
              simp
            have hnot := (pass1Aux_preserves_not_mem rc rest (pc + r.1) r.2 (map.insert l pc)
              lbls totalSz h l hcon).2
            have hnd := pass1Aux_nodup rc rest (pc + r.1) r.2 (map.insert l pc) lbls totalSz h
            change (l :: _root_.Program.definedLabels rest).Nodup
            exact List.nodup_cons.mpr ⟨hnot, hnd⟩
    | byteArray bs =>
      cases hdbl : dirByteLen rc brIdx (.byteArray bs) with
      | error e => rw [hdbl] at h; cases h
      | ok r =>
        rw [hdbl] at h; dsimp only at h
        change (_root_.Program.definedLabels rest).Nodup
        exact pass1Aux_nodup rc rest (pc + r.1) r.2 map lbls totalSz h
    | word n e =>
      cases hdbl : dirByteLen rc brIdx (.word n e) with
      | error e' => rw [hdbl] at h; cases h
      | ok r =>
        rw [hdbl] at h; dsimp only at h
        change (_root_.Program.definedLabels rest).Nodup
        exact pass1Aux_nodup rc rest (pc + r.1) r.2 map lbls totalSz h
    | instr ins =>
      cases hdbl : dirByteLen rc brIdx (.instr ins) with
      | error e => rw [hdbl] at h; cases h
      | ok r =>
        rw [hdbl] at h; dsimp only at h
        change (_root_.Program.definedLabels rest).Nodup
        exact pass1Aux_nodup rc rest (pc + r.1) r.2 map lbls totalSz h

private theorem layout_size_of_dirByteLen {rc : RelaxChoices} {prog : _root_.Program}
    {baseAddr : Int64} {i : Nat} {d : _root_.Directive} {sz brIdx' : Nat}
    (hgi : prog[i]? = some d)
    (hdir : dirByteLen rc (brIdxAt prog i 0) d = .ok (sz, brIdx'))
    (hpos : ∀ ins, d = .instr ins → 1 ≤ sz) :
    @Kraken.Layout.size _root_.Instr ConstExpr (mkX64V2Layout rc prog baseAddr) d i = sz := by
  cases d with
  | label l =>
    unfold dirByteLen at hdir; dsimp only at hdir
    by_cases hem : l.isEmpty = true <;> simp [hem] at hdir
    dsimp only [Kraken.Layout.size]
    exact hdir.1
  | byteArray bs =>
    simp only [dirByteLen, Except.ok.injEq, Prod.mk.injEq] at hdir
    dsimp only [Kraken.Layout.size]
    exact hdir.1
  | word n e =>
    unfold dirByteLen at hdir; dsimp only at hdir
    cases hew : evalWordBytesX64 n e with
    | none => rw [hew] at hdir; cases hdir
    | some wbs =>
      rw [hew] at hdir; simp only [Except.ok.injEq, Prod.mk.injEq] at hdir
      dsimp only [evalWordBytesX64] at hew
      split at hew
      · cases hew
      · cases hev : evalConstInt e with
        | error _ => rw [hev] at hew; cases hew
        | ok v =>
          rw [hev] at hew; simp only [Option.some.injEq] at hew
          have hwlen : wbs.length = n := by rw [← hew, Int.toBytes_length]
          dsimp only [Kraken.Layout.size]
          omega
  | instr ins =>
    have h1 := hpos ins rfl
    change v2InstrSize rc prog i = sz
    dsimp only [v2InstrSize]
    rw [hgi]; dsimp only
    rw [hdir]
    have hne : sz ≠ 0 := by omega
    simp [hne]

private theorem dualPass_step_dir {rc : RelaxChoices} {prog : _root_.Program}
    {i brIdx : Nat} {d : _root_.Directive} {rest' : List _root_.Directive}
    {map lbls : Std.HashMap String Nat}
    {totalSz pc : Nat} {bs : List UInt8} {brEm : Nat} {exe : _root_.Executable}
    (hsz_eq : ∀ sym tpc, map[sym]? = some tpc →
      ∃ k < i, prog[k]? = some (.label sym) ∧ Kraken.Executable.sizeBefore exe k = tpc)
    (hgi : prog[i]? = some d)
    (hp1 : pass1Aux rc (d :: rest') pc brIdx map = .ok (lbls, totalSz))
    (hemit : encodeDirectiveAt rc (fun s => lbls[s]?) pc brIdx d = .ok (bs, brEm)) :
    dirByteLen rc brIdx d = .ok (bs.length, brEm) ∧
    (∀ ins, d = .instr ins → 1 ≤ bs.length ∧ bs.length ≤ 15) ∧
    ∃ map' : Std.HashMap String Nat,
      pass1Aux rc rest' (pc + bs.length) brEm map' = .ok (lbls, totalSz) ∧
      (∀ sym tpc, map'[sym]? = some tpc →
        ∃ k < i + 1, prog[k]? = some (.label sym) ∧
          (if k = i then pc else Kraken.Executable.sizeBefore exe k) = tpc) := by
  unfold pass1Aux at hp1
  dsimp only [bind, Except.bind] at hp1
  cases d with
  | label l =>
    unfold encodeDirectiveAt at hemit
    simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
    rcases hemit with ⟨rfl, rfl⟩
    dsimp only at hp1
    by_cases hem : l.isEmpty = true
    · simp [hem] at hp1
    · by_cases hdup : map.contains l = true
      · simp [hem, hdup] at hp1
      · simp only [hem, hdup, Bool.false_eq_true, ↓reduceIte] at hp1
        have hd0 : dirByteLen rc brIdx (.label l) = .ok (0, brIdx) := by
          simp [dirByteLen, hem]
        rw [hd0] at hp1; dsimp only at hp1
        refine ⟨hd0, (fun _ h => by cases h), map.insert l pc, hp1, fun sym tpc hget => ?_⟩
        rw [Std.HashMap.getElem?_insert] at hget
        by_cases hls : (l == sym) = true
        · simp only [hls, ↓reduceIte, Option.some.injEq] at hget
          have hleq : l = sym := beq_iff_eq.mp hls
          subst hleq; subst hget
          exact ⟨i, Nat.lt_succ_self i, hgi, by simp⟩
        · simp only [hls, Bool.false_eq_true, ↓reduceIte] at hget
          obtain ⟨k, hk, hgk, hof⟩ := hsz_eq sym tpc hget
          exact ⟨k, Nat.lt_succ_of_lt hk, hgk, by simp [Nat.ne_of_lt hk, hof]⟩
  | byteArray a =>
    unfold encodeDirectiveAt at hemit
    simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
    rcases hemit with ⟨rfl, rfl⟩
    have hlen : a.data.toList.length = a.size := Array.length_toList
    have hd0 : dirByteLen rc brIdx (.byteArray a) = .ok (a.data.toList.length, brIdx) := by
      dsimp only [dirByteLen]; rw [hlen]
    rw [hd0] at hp1; dsimp only at hp1
    refine ⟨hd0, (fun _ h => by cases h), map, hp1, fun sym tpc hget => ?_⟩
    obtain ⟨k, hk, hgk, hof⟩ := hsz_eq sym tpc hget
    exact ⟨k, Nat.lt_succ_of_lt hk, hgk, by simp [Nat.ne_of_lt hk, hof]⟩
  | word n e =>
    unfold encodeDirectiveAt at hemit; dsimp only at hemit
    cases hew : evalWordBytesX64 n e with
    | none => rw [hew] at hemit; cases hemit
    | some wbs =>
      rw [hew] at hemit; simp only [Except.ok.injEq, Prod.mk.injEq] at hemit
      rcases hemit with ⟨rfl, rfl⟩
      have hd0 : dirByteLen rc brIdx (.word n e) = .ok (wbs.length, brIdx) := by
        simp [dirByteLen, hew]
      rw [hd0] at hp1; dsimp only at hp1
      refine ⟨hd0, (fun _ h => by cases h), map, hp1, fun sym tpc hget => ?_⟩
      obtain ⟨k, hk, hgk, hof⟩ := hsz_eq sym tpc hget
      exact ⟨k, Nat.lt_succ_of_lt hk, hgk, by simp [Nat.ne_of_lt hk, hof]⟩
  | instr ins =>
    let dummyLbls : Kraken.Label → Int64 := fun s =>
      match lbls[s]? with | some t => Int64.ofNat t | none => 0
    have hdum : ∀ sym tpc, lbls[sym]? = some tpc →
        dummyLbls sym = (0 : Int64) + Int64.ofNat tpc := by
      intro sym tpc hs; simp [dummyLbls, hs]
    have hst := (encodeDirectiveAt_instr_sound (0 : Int64) hdum hemit).1
    rw [hst.1] at hp1; dsimp only at hp1
    refine ⟨hst.1, (fun ins' hins => by cases hins; exact hst.2), map, hp1, fun sym tpc hget => ?_⟩
    obtain ⟨k, hk, hgk, hof⟩ := hsz_eq sym tpc hget
    exact ⟨k, Nat.lt_succ_of_lt hk, hgk, by simp [Nat.ne_of_lt hk, hof]⟩

private theorem dualPass_aux (rc : RelaxChoices) (prog : _root_.Program) (baseAddr : Int64)
    (lbls : Std.HashMap String Nat) (totalSz : Nat) (out : ByteArray) :
    ∀ (rest : List _root_.Directive) (i brIdx : Nat) (map : Std.HashMap String Nat)
      (acc : ByteArray),
      let layout := mkX64V2Layout rc prog baseAddr
      let exe := Kraken.Layout.apply layout prog
      i ≤ prog.length →
      rest = prog.drop i →
      brIdx = brIdxAt prog i 0 →
      acc.size = exe.sizeBefore i →
      pass1Aux rc rest (exe.sizeBefore i) brIdx map = .ok (lbls, totalSz) →
      emitProgAux rc (fun s => lbls[s]?) rest (exe.sizeBefore i) brIdx acc = .ok out →
      (∀ sym tpc, map[sym]? = some tpc →
        ∃ k < i, prog[k]? = some (.label sym) ∧ exe.sizeBefore k = tpc) →
      totalSz = exe.sizeBefore prog.length ∧
      (∃ restBytes : List UInt8,
        out = pushBytes acc restBytes ∧ acc.size + restBytes.length = totalSz) ∧
      (∀ sym tpc, lbls[sym]? = some tpc →
        ∃ k < prog.length, prog[k]? = some (.label sym) ∧ exe.sizeBefore k = tpc) ∧
      (∀ j (hj : j < prog.length), i ≤ j →
        ∃ bs brJ,
          encodeDirectiveAt rc (fun s => lbls[s]?) (exe.sizeBefore j)
            (brIdxAt prog j 0) prog[j] = .ok (bs, brJ) ∧
          bs.length = @Kraken.Layout.size _root_.Instr ConstExpr layout prog[j] j ∧
          (out.extract (exe.sizeBefore j)
            (exe.sizeBefore j +
              @Kraken.Layout.size _root_.Instr ConstExpr layout prog[j] j)).data.toList = bs) := by
  intro rest
  induction rest with
  | nil =>
    intro i brIdx map acc layout exe hi hdrop _ hacc hp1 hem hmap
    have hle : prog.length ≤ i := List.drop_eq_nil_iff.mp hdrop.symm
    have heq : i = prog.length := Nat.le_antisymm hi hle
    subst heq
    simp only [pass1Aux, Except.ok.injEq, Prod.mk.injEq] at hp1
    simp only [emitProgAux, Except.ok.injEq] at hem
    rcases hp1 with ⟨rfl, rfl⟩
    subst hem
    refine ⟨rfl, ⟨[], by simp [pushBytes], by simp [hacc]⟩, ?_, fun j hj hle' => by omega⟩
    intro sym tpc hs
    exact hmap sym tpc hs
  | cons d rest' ih =>
    intro i brIdx map acc layout exe hi hdrop hbr hacc hp1 hem hmap
    have hi_lt : i < prog.length := by
      cases Nat.lt_or_ge i prog.length with
      | inl h => exact h
      | inr h =>
        have hnil : prog.drop i = [] := List.drop_of_length_le h
        rw [hnil] at hdrop; cases hdrop
    have hdrop_cons : prog.drop i = prog[i] :: prog.drop (i + 1) :=
      List.drop_eq_getElem_cons hi_lt
    rw [hdrop_cons] at hdrop
    injection hdrop with hdi hdrop'
    have hgi : prog[i]? = some d := by rw [List.getElem?_eq_getElem hi_lt, hdi]
    unfold emitProgAux at hem
    dsimp only [bind, Except.bind] at hem
    cases hemit : encodeDirectiveAt rc (fun s => lbls[s]?) (exe.sizeBefore i) brIdx d with
    | error e => rw [hemit] at hem; cases hem
    | ok resEm =>
      rw [hemit] at hem; dsimp only at hem
      rcases resEm with ⟨bs, brEm⟩
      obtain ⟨hdir, hpos, map', hp1', hmap'_raw⟩ :=
        dualPass_step_dir (rest' := rest') hmap hgi hp1 hemit
      have hdir_pos : ∀ ins, d = .instr ins → 1 ≤ bs.length := fun ins hi => (hpos ins hi).1
      have hlayout_sz : @Kraken.Layout.size _root_.Instr ConstExpr layout d i = bs.length :=
        layout_size_of_dirByteLen hgi (hbr ▸ hdir) hdir_pos
      have hbr' : brEm = brIdxAt prog (i + 1) 0 := by
        rw [brIdxAt_succ prog i 0 hi_lt, ← hdi, ← hbr]
        exact dirByteLen_brIdx hdir
      have hsb_succ : exe.sizeBefore (i + 1) = exe.sizeBefore i + bs.length := by
        have hs := Kraken.Executable.sizeBefore_succ exe
          (c := ⟨prog[i], @Kraken.Layout.size _root_.Instr ConstExpr layout prog[i] i⟩)
          (by rw [_root_.Layout.apply_getElem?, List.getElem?_eq_getElem hi_lt]; rfl)
        rw [hs]; dsimp only; rw [← hdi, hlayout_sz]
      have hacc' : (pushBytes acc bs).size = exe.sizeBefore (i + 1) := by
        rw [pushBytes_size, hacc, hsb_succ]
      have hmap' : ∀ sym tpc, map'[sym]? = some tpc →
          ∃ k < i + 1, prog[k]? = some (.label sym) ∧ exe.sizeBefore k = tpc := by
        intro sym tpc hs
        obtain ⟨k, hk, hgk, hkpc⟩ := hmap'_raw sym tpc hs
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte] at hkpc; exact ⟨k, hk, hgk, hkpc⟩
        · simp only [hki, ↓reduceIte] at hkpc; exact ⟨k, hk, hgk, hkpc⟩
      rw [← hsb_succ] at hp1' hem
      have hrec := ih (i + 1) brEm map' (pushBytes acc bs)
        (Nat.succ_le_of_lt hi_lt) hdrop' hbr' hacc' hp1' hem hmap'
      rcases hrec with ⟨htot, ⟨tailBs, hout, hsz_tot⟩, hlbls, hind⟩
      have hout' : out = pushBytes acc (bs ++ tailBs) := by rw [hout, pushBytes_append]
      refine ⟨htot, ⟨bs ++ tailBs, hout', ?_⟩, hlbls, ?_⟩
      · rw [List.length_append, ← Nat.add_assoc, ← pushBytes_size]; exact hsz_tot
      · intro j hj hle_j
        by_cases hji : j = i
        · subst hji
          refine ⟨bs, brEm, ?_, by rw [← hdi, hlayout_sz], ?_⟩
          · rwa [← hbr, ← hdi]
          · rw [← hdi, hlayout_sz, hout']
            exact pushBytes_extract_exact acc bs tailBs hacc
        · exact hind j hj (by omega)

/-! ## 4. `placeEntryZero`, `assembleX64With` & `AsmArch` Soundness -/

theorem placeEntryZero_sound {rc : RelaxChoices} {prog effProg : _root_.Program}
    {entry? : Option String} {k₀ : Nat}
    (h : placeEntryZero rc prog entry? = .ok (effProg, k₀)) :
    prog.IsInfixAt effProg k₀ ∧
    ((k₀ = 0 ∧ effProg = prog) ∨
      ∃ entryLbl : String, entry? = some entryLbl ∧ k₀ = 1 ∧
        effProg = .instr (.regular .W64 .W64 (.jmp (.rel (.label entryLbl)))) :: prog) := by
  unfold placeEntryZero at h
  cases entry? with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨List.prefix_refl prog, Or.inl ⟨rfl, rfl⟩⟩
  | some entryLbl =>
    dsimp only [bind, Except.bind] at h
    cases hp1 : pass1Layout rc prog with
    | error e => rw [hp1] at h; cases h
    | ok res =>
      rw [hp1] at h; dsimp only at h
      cases hlkp : res.1[entryLbl]? with
      | none => rw [hlkp] at h; cases h
      | some off =>
        rw [hlkp] at h; dsimp only at h
        by_cases hoff : (off == 0) = true
        · simp only [hoff, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨List.prefix_refl prog, Or.inl ⟨rfl, rfl⟩⟩
        · simp only [hoff, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨?_, Or.inr ⟨entryLbl, rfl, rfl, rfl⟩⟩
          change prog.IsPrefix ((_ :: prog).drop 1)
          exact List.prefix_refl prog

/-- Main soundness theorem for `assembleX64With`: for EVERY `baseAddr : Int64` and `RelaxChoices`,
a successful assembly yields:
- valid `CodeBlob` (`arch = .x86_64`, `verifyDigest = true`),
- `prog.IsInfixAt effProg k₀` (`0` or `1` with entry-0 `jmp rel32` trampoline),
- `Host.LabelsUnique`, and
- `CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf effProg layout blob`. -/
theorem assembleX64With_refines {rc : RelaxChoices} {prog : _root_.Program}
    {entry? : Option String} {blob : CodeBlob}
    (h : assembleX64With rc prog entry? = .ok blob) (baseAddr : Int64) :
    ∃ (effProg : _root_.Program) (k₀ : Nat),
      placeEntryZero rc prog entry? = .ok (effProg, k₀) ∧
      prog.IsInfixAt effProg k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      let layout := mkX64V2Layout rc effProg baseAddr
      let exe := Kraken.Layout.apply layout effProg
      (∃ hsmall : exe.sizeBefore effProg.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host effProg layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg layout blob := by
  unfold assembleX64With at h
  dsimp only [bind, Except.bind] at h
  by_cases hal : rc.alignLoopHeaders = true
  · simp [hal] at h
  · simp only [hal, Bool.false_eq_true, ↓reduceIte] at h
    cases hpl : placeEntryZero rc prog entry? with
    | error e => rw [hpl] at h; cases h
    | ok pres =>
      rw [hpl] at h; dsimp only at h
      rcases pres with ⟨effProg, k₀⟩
      cases hp1 : pass1Layout rc effProg with
      | error e => rw [hp1] at h; cases h
      | ok lres =>
        rw [hp1] at h; dsimp only at h
        rcases lres with ⟨lbls, totalSz⟩
        by_cases hlt : (totalSz < 2 ^ 64)
        · have hchk : (!(decide (totalSz < 2 ^ 64))) = false := by simp [hlt]
          simp only [hchk, Bool.false_eq_true, ↓reduceIte] at h
          cases hem : emitProgAux rc (fun s => lbls[s]?) effProg 0 0
              (ByteArray.emptyWithCapacity totalSz) with
          | error e => rw [hem] at h; cases h
          | ok out =>
            rw [hem] at h
            simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h
            let layout := mkX64V2Layout rc effProg baseAddr
            let exe := Kraken.Layout.apply layout effProg
            have hinf := (placeEntryZero_sound hpl).1
            have hacc0 : (ByteArray.emptyWithCapacity totalSz).size = exe.sizeBefore 0 := by
              change (Array.emptyWithCapacity totalSz).size = 0
              simp
            have hp1_eq : pass1Aux rc (effProg.drop 0) (exe.sizeBefore 0) 0 {} =
                .ok (lbls, totalSz) := by
              simpa [Kraken.Executable.sizeBefore, pass1Layout] using hp1
            have hem_eq : emitProgAux rc (fun s => lbls[s]?) (effProg.drop 0)
                (exe.sizeBefore 0) 0 (ByteArray.emptyWithCapacity totalSz) = .ok out := by
              simpa [Kraken.Executable.sizeBefore] using hem
            have hdual := dualPass_aux rc effProg baseAddr lbls totalSz out
              (effProg.drop 0) 0 0 {} (ByteArray.emptyWithCapacity totalSz)
              (Nat.zero_le _) rfl (by cases effProg <;> rfl) hacc0 hp1_eq hem_eq
              (fun _ _ h0 => by simp at h0)
            rcases hdual with ⟨htot, ⟨restBytes, hout, hsz_tot⟩, hlbls, hstep⟩
            have hsmall : exe.sizeBefore effProg.length < 2 ^ 64 := by rwa [← htot]
            have hnd : (_root_.Program.definedLabels effProg).Nodup :=
              pass1Aux_nodup rc effProg 0 0 {} lbls totalSz hp1
            have hu : @_root_.Host.LabelsUnique (mkX64V2Host effProg layout hsmall) :=
              x64V2Host_labelsUnique_of_nodup effProg layout hsmall hnd
            have hout_sz : out.size = exe.sizeBefore effProg.length := by
              rw [← htot, ← hsz_tot, hout, pushBytes_size]
            have hlbl_real : ∀ sym tpc, lbls[sym]? = some tpc →
                x64LabelsOf exe sym = baseAddr + Int64.ofNat tpc := by
              intro sym tpc hs
              obtain ⟨k, _, hget, hoff⟩ := hlbls sym tpc hs
              have hlab := x64V2Host_label_eq_addrOf_of_unique effProg layout hsmall hu hget
              rw [hlab, Kraken.Executable.addrOf, hoff]
              rfl
            refine ⟨effProg, k₀, rfl, hinf, rfl, CodeBlob.verifyDigest_mkChecked .x86_64 out,
              ⟨hsmall, hu⟩, hout_sz, hsmall, fun i hi => ?_⟩
            obtain ⟨bs, brJ, henc, hlen_eq, hext⟩ := hstep i hi (Nat.zero_le i)
            dsimp only
            cases hd : effProg[i] with
            | label l => rfl
            | byteArray a =>
              rw [hd] at henc hlen_eq hext
              unfold encodeDirectiveAt at henc
              simp only [Except.ok.injEq, Prod.mk.injEq] at henc
              rcases henc with ⟨rfl, rfl⟩
              exact hext
            | word n e =>
              rw [hd] at henc hlen_eq hext
              unfold encodeDirectiveAt at henc; dsimp only at henc
              cases hew : evalWordBytesX64 n e with
              | none => rw [hew] at henc; cases henc
              | some wbs =>
                rw [hew] at henc; simp only [Except.ok.injEq, Prod.mk.injEq] at henc
                rcases henc with ⟨rfl, rfl⟩
                exact ⟨wbs, hew, hext⟩
            | instr ins =>
              rw [hd] at henc hlen_eq hext
              have hins := encodeDirectiveAt_instr_sound baseAddr hlbl_real henc
              refine ⟨by rw [← hlen_eq]; exact hins.1.2.1,
                      by rw [← hlen_eq]; exact hins.1.2.2, fun tail => ?_⟩
              dsimp only [CodeBlob.mkChecked, Kraken.Executable.addrOf]
              rw [hext, ← hlen_eq]
              exact hins.2 tail
        · have hchk : (!(decide (totalSz < 2 ^ 64))) = true := by simp [hlt]
          simp only [hchk, ↓reduceIte] at h
          cases h

/-- Target-generic `AsmArch` instance for x86-64 backed verbatim by Intel XED. -/
@[expose] def x64AsmArch : AsmArch _root_.Instr ConstExpr where
  arch := .x86_64
  maxInsnSize := 15
  DecodeRel := XedKrakenDecodeRel
  evalWord := evalWordBytesX64
  assemble := fun rc prog => assembleX64With rc prog none

theorem x64AsmArch_assemble_refines {rc : RelaxChoices} {prog : _root_.Program} {blob : CodeBlob}
    (h : x64AsmArch.assemble rc prog = .ok blob) (baseAddr : Int64) :
    blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
    let layout := mkX64V2Layout rc prog baseAddr
    let exe := Kraken.Layout.apply layout prog
    (∃ hsmall : exe.sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64V2Host prog layout hsmall)) ∧
    CodeBlobRefinesProg x64AsmArch.DecodeRel x64AsmArch.maxInsnSize x64AsmArch.evalWord
      x64LabelsOf prog layout blob := by
  obtain ⟨effProg, k₀, hpl, _, har, hdig, hu, href⟩ := assembleX64With_refines h baseAddr
  rcases (placeEntryZero_sound hpl).2 with ⟨rfl, rfl⟩ | ⟨_, hne, _⟩
  · exact ⟨har, hdig, hu, href⟩
  · cases hne

/-! ## 5. End-to-End `LinkedCert` & `LinkedCertScc` Composition -/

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
theorem linkedCert_codeBlob_sound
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
theorem linkedCertScc_codeBlob_sound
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

/-- Assemble `prog` after inserting Option-A `1..9`-byte `.nop` pads according to
`padNopsBeforeLabel`, keeping `{ rc with alignLoopHeaders := false }` for closed decoding. -/
@[expose] def assembleX64Aligned (rc : RelaxChoices)
    (padNopsBeforeLabel : String → List Nat) (prog : _root_.Program)
    (entry? : Option String := none) : Except String CodeBlob :=
  assembleX64With { rc with alignLoopHeaders := false }
    (insertPadNops padNopsBeforeLabel prog) entry?

/-- Refinement soundness for `assembleX64Aligned` (`<= std3`): when `padNopsBeforeLabel` yields
lengths in `1..9`, the emitted `CodeBlob` refines `insertPadNops padNopsBeforeLabel prog`
(`DirsNopPadded`) under `XedKrakenDecodeRel` and `Host.ofLayout`. -/
theorem assembleX64Aligned_refines {rc : RelaxChoices}
    {padNopsBeforeLabel : String → List Nat}
    (hbounds : ∀ l k, k ∈ padNopsBeforeLabel l → 1 ≤ k ∧ k ≤ 9)
    {prog : _root_.Program} {entry? : Option String} {blob : CodeBlob}
    (hasm : assembleX64Aligned rc padNopsBeforeLabel prog entry? = .ok blob)
    (baseAddr : Int64) :
    let progAligned := insertPadNops padNopsBeforeLabel prog
    let rc0 := { rc with alignLoopHeaders := false }
    DirsNopPadded prog progAligned ∧
    ∃ (effProg : _root_.Program) (k₀ : Nat),
      placeEntryZero rc0 progAligned entry? = .ok (effProg, k₀) ∧
      progAligned.IsInfixAt effProg k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      (∃ hsmall :
          (Kraken.Layout.apply (mkX64V2Layout rc0 effProg baseAddr) effProg).sizeBefore
            effProg.length < 2 ^ 64,
        @_root_.Host.LabelsUnique
          (mkX64V2Host effProg (mkX64V2Layout rc0 effProg baseAddr) hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg (mkX64V2Layout rc0 effProg baseAddr) blob :=
  ⟨insertPadNops_dirsNopPadded padNopsBeforeLabel hbounds prog,
    assembleX64With_refines hasm baseAddr⟩

end LeanQbe.T.Amd64.AsmV2
