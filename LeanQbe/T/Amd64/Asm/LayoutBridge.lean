module

public import Kraken.Layout
public import Kraken.X64.WP.Host
public import Kraken.ToBytes
public import LeanQbe.T.Amd64.Asm.Lower
public import LeanQbe.T.Amd64.Asm.LowerSound
public import LeanQbe.T.Amd64.Asm.Decode
public import LeanQbe.T.Amd64.Asm.LayoutCheck
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.LinkRec
import LeanQbe.T.Amd64.Asm.Roundtrip
import Std.Data.HashMap.Lemmas

/-!
# Kraken.Layout / Host.ofLayout / LinkedCert Bridge (`LayoutBridge`)

Connects the pure verified x86-64 assembler (`Lower`, `Encode`, `Decode`, `Roundtrip`, `LowerSound`)
to `Kraken.Layout`, `Host.ofLayout`, and `LeanQbe.T.LinkedCert` / `LinkedCertScc`:

1. **Kraken.Layout Adapter (`section KrakenLayoutAdapter`)**: cleanly factored adapter over
   `Kraken.Layout`, `Host.ofLayout`, `sizeBefore`, `addrOf`, and `Host.LabelsUnique`.
2. **`LoweredModule.toLayout`**: variable-length 1..15B `Kraken.Layout` constructed from
   `LoweredModuleWf`, replacing synthetic 4-byte `x64UniformLayout`.
3. **`CodeImageRefinesHost`**: parametric over an abstract `DecodeRel` relation so M0/M1 `decode`
   instantiates immediately and Intel XED (`XedDb.Decodes ∧ XedMatchesKraken`) plugs in with zero
   edits to this module.
4. **Theorem B (`assemble_layout_sound` / `assembleLit_layout_sound`)**: exact `sizeBefore`,
   `addrOf = baseAddr + off`, `Host.LabelsUnique`, and `CodeImageRefinesHost` (`∀ baseAddr`).
5. **Theorem C (`linkedCert_assembled_sound` / `linkedCertScc_assembled_sound`)**: zero-reproof
   composition upgrading any `LinkedCert` / `LinkedCertScc` onto variable-length `Host.ofLayout`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

open Kraken.X64
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.Amd64
open LeanQbe.T.Asm

/-! ## 1. `Kraken.Layout` / `Host.ofLayout` Adapter Lemmas -/

section KrakenLayoutAdapter

/-- Construct an x86-64 `Kraken.Layout` from a start address, per-index instruction sizes,
and positivity proof. -/
@[expose, instance_reducible] public def mkX64Layout (baseAddr : Int64) (instrSize : Nat → Nat)
    (instrSize_pos : ∀ i, 0 < instrSize i) : _root_.Layout where
  start := baseAddr
  instrSize := instrSize
  instrSize_pos := instrSize_pos

/-- Construct a concrete x86-64 `Host` from a program, layout, and `< 2^64` size bound. -/
@[reducible, expose] public def mkX64Host (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) : _root_.Host :=
  _root_.Host.ofLayout prog layout hsmall

public theorem mkX64Host_prog (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) :
    (mkX64Host prog layout hsmall).prog = prog := rfl

public theorem mkX64Host_layout (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) :
    (mkX64Host prog layout hsmall).layout = layout := rfl

private theorem definedLabels_eq_filterMap_x64LabelOf? (prog : _root_.Program) :
    _root_.Program.definedLabels prog = prog.filterMap x64LabelOf? := by
  unfold _root_.Program.definedLabels
  rfl

public theorem mkX64Host_labelsUnique_of_nodup (prog : _root_.Program)
    (layout : _root_.Layout)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64)
    (hnd : labelsNodupBy x64LabelOf? prog = true) :
    @_root_.Host.LabelsUnique (mkX64Host prog layout hsmall) :=
  @_root_.Host.labelsUnique_of_nodup (mkX64Host prog layout hsmall) <| by
    change (_root_.Program.definedLabels prog).Nodup
    rw [definedLabels_eq_filterMap_x64LabelOf?]
    exact labelsNodupBy_nodup x64LabelOf? hnd

public theorem x64Executable_addrOf_eq (layout : _root_.Layout) (prog : _root_.Program)
    (i : Nat) :
    (layout.apply prog).addrOf i =
      layout.start + Int64.ofNat ((layout.apply prog).sizeBefore i) := rfl

public theorem x64Executable_sizeBefore_zero (layout : _root_.Layout)
    (prog : _root_.Program) :
    (layout.apply prog).sizeBefore 0 = 0 := by
  simp [Kraken.Executable.sizeBefore]

public theorem x64Executable_sizeBefore_succ (layout : _root_.Layout)
    (prog : _root_.Program) {i : Nat} (hi : i < prog.length) :
    (layout.apply prog).sizeBefore (i + 1) =
      (layout.apply prog).sizeBefore i + layout.size prog[i] i :=
  Kraken.Executable.sizeBefore_succ (layout.apply prog)
    (c := { directive := prog[i], size := layout.size prog[i] i })
    (by rw [_root_.Layout.apply_getElem?, List.getElem?_eq_getElem hi]; rfl)

public theorem x64Host_label_eq_addrOf_of_unique (prog : _root_.Program)
    (layout : _root_.Layout)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64)
    (hu : @_root_.Host.LabelsUnique (mkX64Host prog layout hsmall))
    {l : Kraken.Label} {k : Nat} (hk : prog[k]? = some (.label l)) :
    (_root_.Executable.labels (layout.apply prog)).label l = (layout.apply prog).addrOf k := by
  letI : _root_.Host := mkX64Host prog layout hsmall
  exact _root_.Host.label_eq_addrOf_of_unique hu hk

end KrakenLayoutAdapter

/-! ## 2. `LoweredModule.toLayout` (`1..15` Bytes per Instruction) -/

/-- Exact per-directive instruction byte size pulled from `lm.items`, defaulting to `1` for
non-instruction or out-of-range positions. -/
@[expose] public def LoweredModule.instrSizeAt (lm : LoweredModule)
    (prog : _root_.Program) (i : Nat) : Nat :=
  match prog[i]? with
  | some (.instr _) =>
    match lm.items[countNonLabelDirs (prog.take i)]? with
    | some (.insn li) => (encodeResolved li.resolved).length
    | _ => 1
  | _ => 1

public theorem LoweredModule.instrSizeAt_pos (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (prog : _root_.Program) (i : Nat) : 0 < lm.instrSizeAt prog i := by
  dsimp only [LoweredModule.instrSizeAt]
  cases hp : prog[i]? with
  | none => exact Nat.zero_lt_one
  | some d =>
    cases d with
    | label _ | byteArray _ | word _ _ => exact Nat.zero_lt_one
    | instr ins =>
      dsimp only
      cases hit : lm.items[countNonLabelDirs (prog.take i)]? with
      | none => exact Nat.zero_lt_one
      | some it =>
        cases it with
        | data _ _ => exact Nat.zero_lt_one
        | insn li =>
          have hlt : countNonLabelDirs (prog.take i) < lm.items.length :=
            (List.getElem?_eq_some_iff.mp hit).1
          have hliWf := (hwf.2.1 _ hlt).2
          rw [(List.getElem?_eq_some_iff.mp hit).2] at hliWf
          exact (encodeResolved_length_bounds li.resolved hliWf.1).1

/-- Construct a real variable-length `Kraken.Layout` (`1..15`B per instruction) from a
well-formed `LoweredModule`, replacing synthetic 4-byte `x64UniformLayout`. -/
@[expose, instance_reducible] public def LoweredModule.toLayout (lm : LoweredModule)
    (hwf : LoweredModuleWf lm) (prog : _root_.Program) (baseAddr : Int64) : _root_.Layout :=
  mkX64Layout baseAddr (lm.instrSizeAt prog) (lm.instrSizeAt_pos hwf prog)

/-! ## 3. Instruction Matching (`M0MatchesKraken` / `M0DecodeRel`) & Semantic Check -/

/-- Structural/address relation between a decoded `ResolvedInstr` and a `Kraken.X64.Instr`
evaluated at runtime address `pc` and label environment `labels`. -/
@[expose] public def M0MatchesKraken (ri : ResolvedInstr) (inst : _root_.Instr)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  match inst with
  | .regular .W64 .W64 (.jcc cc l) =>
    (∃ d8 : BitVec 8, ri = .jcc8 cc d8 ∧ sz = 2 ∧
      pc + Int64.ofNat 2 + Int64.ofBitVec (d8.signExtend 64) = labels l) ∨
    (∃ d32 : BitVec 32, ri = .jcc32 cc d32 ∧ sz = 6 ∧
      pc + Int64.ofNat 6 + Int64.ofBitVec (d32.signExtend 64) = labels l)
  | .regular .W64 .W64 (.jmp (.rel c)) =>
    match extractRelLabel? c with
    | some l =>
      (∃ d8 : BitVec 8, ri = .jmp8 d8 ∧ sz = 2 ∧
        pc + Int64.ofNat 2 + Int64.ofBitVec (d8.signExtend 64) = labels l) ∨
      (∃ d32 : BitVec 32, ri = .jmp32 d32 ∧ sz = 5 ∧
        pc + Int64.ofNat 5 + Int64.ofBitVec (d32.signExtend 64) = labels l)
    | none =>
      ∃ delta : Int, evalConstInt c = .ok delta ∧
        ((∃ d8 : BitVec 8, ri = .jmp8 d8 ∧ sz = 2 ∧
            d8.signExtend 64 = BitVec.ofInt 64 delta) ∨
         (∃ d32 : BitVec 32, ri = .jmp32 d32 ∧ sz = 5 ∧
            d32.signExtend 64 = BitVec.ofInt 64 delta))
  | .regular .W64 .W64 (.call (.rel c)) =>
    match extractRelLabel? c with
    | some l =>
      ∃ d32 : BitVec 32, ri = .call32 d32 ∧ sz = 5 ∧
        pc + Int64.ofNat 5 + Int64.ofBitVec (d32.signExtend 64) = labels l
    | none =>
      ∃ delta : Int, evalConstInt c = .ok delta ∧
        ∃ d32 : BitVec 32, ri = .call32 d32 ∧ sz = 5 ∧
          d32.signExtend 64 = BitVec.ofInt 64 delta
  | _ =>
    ∃ (resRip : Nat → ConstExpr → Except String (BitVec 32)),
      (∀ len disp d32, resRip len disp = .ok d32 →
        match extractRelLabel? disp with
        | some sym => pc + Int64.ofNat len + Int64.ofBitVec (d32.signExtend 64) = labels sym
        | none => ∃ v : Int, evalConstInt disp = .ok v ∧
            d32.signExtend 64 = BitVec.ofInt 64 v) ∧
      resolveNonBranchInstr resRip inst = .ok ri ∧
      (encodeResolved ri).length = sz

/-- Abstract instruction-decode relation signature for `CodeImageRefinesHost`.
Matches Plan §2.3 (`List UInt8 → Nat → Kraken.X64.Instr → Int64 → (Kraken.Label → Int64) → Prop`)
so both M0/M1 `decode` and Intel XED (`XedDb.Decodes ∧ XedMatchesKraken`) plug in unchanged. -/
public abbrev DecodeRelType : Type :=
  List UInt8 → Nat → _root_.Instr → Int64 → (Kraken.Label → Int64) → Prop

/-- M0/M1 concrete instantiation of `DecodeRelType`. -/
@[expose] public def M0DecodeRel (bs : List UInt8) (sz : Nat) (inst : _root_.Instr)
    (pc : Int64) (labels : Kraken.Label → Int64) : Prop :=
  ∃ ri rest,
    decode bs = some (ri, rest) ∧
    (encodeResolved ri).length = sz ∧
    1 ≤ sz ∧ sz ≤ 15 ∧
    M0MatchesKraken ri inst pc sz labels

/-- RIP-relative offset resolver backed by a precomputed label offset table. -/
@[expose] public def resolveRipFromLookup (lookup : String → Option Nat) (curPc : Nat) :
    Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
  match extractRelLabel? disp with
  | some sym =>
    match lookup sym with
    | some targetPc =>
      checkSignedBits "ripRel32" 32 ((targetPc : Int) - ((curPc + len : Nat) : Int))
    | none => .error "undefined RIP-relative target"
  | none => do
    checkSignedBits "ripRel32" 32 (← evalConstInt disp)

/-- Boolean checker verifying that `ri` matches `inst` at byte offset `curPc` under label
lookup function `lookup`. -/
@[expose] public def checkInsnMatches (lookup : String → Option Nat)
    (inst : _root_.Instr) (ri : ResolvedInstr) (curPc : Nat) : Bool :=
  let sz := (encodeResolved ri).length
  match inst with
  | .regular .W64 .W64 (.jcc cc l) =>
    match lookup l with
    | none => false
    | some targetPc =>
      match ri with
      | .jcc8 cc' d8 =>
        (cc == cc') && (sz == 2) &&
          (d8.signExtend 64 == BitVec.ofInt 64 ((targetPc : Int) - ((curPc + 2 : Nat) : Int)))
      | .jcc32 cc' d32 =>
        (cc == cc') && (sz == 6) &&
          (d32.signExtend 64 == BitVec.ofInt 64 ((targetPc : Int) - ((curPc + 6 : Nat) : Int)))
      | _ => false
  | .regular .W64 .W64 (.jmp (.rel c)) =>
    match extractRelLabel? c with
    | some l =>
      match lookup l with
      | none => false
      | some targetPc =>
        match ri with
        | .jmp8 d8 =>
          (sz == 2) &&
            (d8.signExtend 64 == BitVec.ofInt 64 ((targetPc : Int) - ((curPc + 2 : Nat) : Int)))
        | .jmp32 d32 =>
          (sz == 5) &&
            (d32.signExtend 64 == BitVec.ofInt 64 ((targetPc : Int) - ((curPc + 5 : Nat) : Int)))
        | _ => false
    | none =>
      match evalConstInt c with
      | .error _ => false
      | .ok delta =>
        match ri with
        | .jmp8 d8 => (sz == 2) && (d8.signExtend 64 == BitVec.ofInt 64 delta)
        | .jmp32 d32 => (sz == 5) && (d32.signExtend 64 == BitVec.ofInt 64 delta)
        | _ => false
  | .regular .W64 .W64 (.call (.rel c)) =>
    match extractRelLabel? c with
    | some l =>
      match lookup l, ri with
      | some targetPc, .call32 d32 =>
        (sz == 5) &&
          (d32.signExtend 64 == BitVec.ofInt 64 ((targetPc : Int) - ((curPc + 5 : Nat) : Int)))
      | _, _ => false
    | none =>
      match evalConstInt c, ri with
      | .ok delta, .call32 d32 => (sz == 5) && (d32.signExtend 64 == BitVec.ofInt 64 delta)
      | _, _ => false
  | _ =>
    match resolveNonBranchInstr (resolveRipFromLookup lookup curPc) inst with
    | .ok ri' => ri' == ri
    | .error _ => false

/-- Linear pass checking `checkInsnMatches` for every instruction in `prog` / `items`. -/
@[expose] public def checkProgInsnSemantics (lookup : String → Option Nat) :
    List Directive → List LoweredItem → Nat → Bool
  | [], [], _ => true
  | .label _ :: rest, items, curPc => checkProgInsnSemantics lookup rest items curPc
  | .byteArray _ :: rest, .data _ bs :: itemsRest, curPc =>
    checkProgInsnSemantics lookup rest itemsRest (curPc + bs.length)
  | .word _ _ :: rest, .data _ bs :: itemsRest, curPc =>
    checkProgInsnSemantics lookup rest itemsRest (curPc + bs.length)
  | .instr inst :: rest, .insn li :: itemsRest, curPc =>
    checkInsnMatches lookup inst li.resolved curPc &&
      checkProgInsnSemantics lookup rest itemsRest (curPc + (encodeResolved li.resolved).length)
  | _, _, _ => false

/-- Linear list-based label lookup (kernel-reducible without `Std.HashMap`). -/
@[expose] public def lookupLabelList (lbls : List (String × Nat)) (k : String) : Option Nat :=
  (lbls.find? (fun p => p.1 == k)).map Prod.snd

/-- Runtime O(N) validator combining `progItemsAligned`, label uniqueness, and
`checkProgInsnSemantics` with an $O(1)$ `Std.HashMap` label table. -/
@[expose] public def checkProgLowered (prog : _root_.Program) (lm : LoweredModule) : Bool :=
  let lblList := progLabelOffsets prog lm.items 0
  let lblMap := lblList.foldl (fun (acc : Std.HashMap String Nat) p => acc.insert p.1 p.2) ∅
  labelsNodupBy x64LabelOf? prog &&
  progItemsAligned prog lm.items 0 &&
  checkProgInsnSemantics (fun s => lblMap[s]?) prog lm.items 0

/-- Kernel-reducible literal validator checking `LoweredModuleWf` + `checkProgLowered` without
`Std.HashMap` or `Lower.lowerDirectives` reduction. -/
@[expose] public def checkLoweredLit (prog : _root_.Program) (lm : LoweredModule) : Bool :=
  let lblList := progLabelOffsets prog lm.items 0
  labelsNodupBy x64LabelOf? prog &&
  (lm.codeEnd == (lm.items.map LoweredItem.byteLen).sum) &&
  checkItemsWf lm.items 0 &&
  (lm.labels.all (fun lbl => Nat.ble lbl.offset lm.codeEnd)) &&
  progItemsAligned prog lm.items 0 &&
  checkProgInsnSemantics (lookupLabelList lblList) prog lm.items 0 &&
  Nat.ble lm.codeEnd (2 ^ 64 - 1)

/-- Runtime closed-program assembler (`loopAlign = false`, empty globals) validating layout,
offsets, semantics, and `< 2^64` code bound in O(N). -/
@[expose] public def assembleValidated (prog : _root_.Program) :
    Except String LoweredModule := do
  let lm ← lowerDirectives [] prog false
  if !lm.relocs.isEmpty then
    throw "assembleValidated: unexpected unresolved relocations"
  if !checkProgLowered prog lm then
    throw "assembleValidated: layout/semantic validation failed"
  if !(lm.codeEnd < 2 ^ 64) then
    throw "assembleValidated: executable exceeds 2^64 bytes"
  pure lm

/-! ## 5. `CodeImageRefinesHost` Definition & Transfer Lemma -/

/-- Code-image refinement invariant (Plan §2.3), parametric over `DecodeRel`:
the assembled `ByteArray` matches `layout.apply prog` at every directive index, and every
instruction slice decodes prefix-freely under `DecodeRel (slice ++ tail)` at exact `pc` and
`Executable.labels exe`. -/
@[expose] public def CodeImageRefinesHost
    (DecodeRel : DecodeRelType)
    (prog : _root_.Program)
    (layout : _root_.Layout)
    (image : ByteArray) : Prop :=
  let exe := layout.apply prog
  image.size = exe.sizeBefore prog.length ∧
  exe.sizeBefore prog.length < 2 ^ 64 ∧
  ∀ (i : Nat) (hi : i < prog.length),
    let off := exe.sizeBefore i
    let sz := layout.size prog[i] i
    let pc := exe.addrOf i
    let slice := image.extract off (off + sz)
    match prog[i] with
    | .label _ => sz = 0
    | .byteArray bs => slice.data.toList = bs.data.toList
    | .word n e =>
      ∃ v : Int, evalConstInt e = .ok v ∧ slice.data.toList = Int.toBytes n v
    | .instr inst =>
      1 ≤ sz ∧ sz ≤ 15 ∧
      ∀ tail : List UInt8,
        DecodeRel (slice.data.toList ++ tail) sz inst pc
          (_root_.Executable.labels exe).label

/-- Generic monotonicity transfer: upgrading `DecodeRel₁` to `DecodeRel₂` (e.g. from M0 `decode`
to Intel XED `XedDb.Decodes ∧ XedMatchesKraken`) requires zero changes to `LayoutBridge`. -/
public theorem CodeImageRefinesHost.mono
    {DecodeRel₁ DecodeRel₂ : DecodeRelType}
    (himpl : ∀ bs sz inst pc labels,
      DecodeRel₁ bs sz inst pc labels → DecodeRel₂ bs sz inst pc labels)
    {prog : _root_.Program} {layout : _root_.Layout} {image : ByteArray}
    (h : CodeImageRefinesHost DecodeRel₁ prog layout image) :
    CodeImageRefinesHost DecodeRel₂ prog layout image := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hcur := h.2.2 i hi
  cases hd : prog[i] with
  | label _ => simpa only [hd] using hcur
  | byteArray _ => simpa only [hd] using hcur
  | word _ _ => simpa only [hd] using hcur
  | instr _ =>
    simp only [hd] at hcur ⊢
    exact ⟨hcur.1, hcur.2.1, fun tail => himpl _ _ _ _ _ (hcur.2.2 tail)⟩

/-! ## 6. Supporting Soundness Proofs -/

public theorem checkLoweredLit_wf (prog : _root_.Program) (lm : LoweredModule)
    (h : checkLoweredLit prog lm = true) : LoweredModuleWf lm := by
  simp only [checkLoweredLit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, hce⟩, hit⟩, hlbl⟩, _⟩, _⟩, _⟩
  refine ⟨hce, fun i hi => ?_, fun lbl hl => Nat.le_of_ble_eq_true (hlbl lbl hl)⟩
  have h' := checkItemsWf_spec lm.items 0 hit i hi
  exact ⟨by simpa using h'.1, h'.2⟩

public theorem assembleValidated_wf {prog : _root_.Program} {lm : LoweredModule}
    (hok : assembleValidated prog = .ok lm) : LoweredModuleWf lm := by
  unfold assembleValidated at hok
  simp only [bind, Except.bind] at hok
  cases hl : lowerDirectives [] prog false with
  | error _ => rw [hl] at hok; cases hok
  | ok lm0 =>
    rw [hl] at hok; dsimp only at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · simp only [pure, Except.pure, Except.ok.injEq] at hok
          rcases hok with rfl
          exact lowerDirectives_wf [] prog false lm0 hl

/-! ## 7. Structural Induction for `sizeBefore`, `progLabelOffsets`, & `checkProgInsnSemantics` -/

private theorem list_take_succ_of_getElem? {α : Type _} {xs : List α} {j : Nat} {x : α}
    (hx : xs[j]? = some x) : xs.take (j + 1) = xs.take j ++ [x] := by
  have hlt : j < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hget : xs[j] = x := (List.getElem?_eq_some_iff.mp hx).2
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, hget]
  rfl

public theorem sizeBefore_toLayout (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (prog : _root_.Program) (baseAddr : Int64)
    (ha : progItemsAligned prog lm.items 0 = true) :
    ∀ i, i ≤ prog.length →
      ((lm.toLayout hwf prog baseAddr).apply prog).sizeBefore i = progByteOffset prog lm i := by
  intro i hi
  have hspec := (progItemsAligned_spec prog lm.items 0 ha).2
  induction i with
  | zero =>
    rw [x64Executable_sizeBefore_zero]
    simp [progByteOffset, countNonLabelDirs]
  | succ k ih =>
    have hk_lt : k < prog.length := hi
    have hk_le : k ≤ prog.length := Nat.le_of_lt hk_lt
    have ihk := ih hk_le
    rw [x64Executable_sizeBefore_succ (lm.toLayout hwf prog baseAddr) prog hk_lt, ihk]
    dsimp only [progByteOffset]
    rw [countNonLabelDirs_take_succ prog hk_lt]
    have hs := hspec k hk_lt
    dsimp only at hs
    cases hd : prog[k] with
    | label l =>
      simp [isNonLabelDir, Kraken.Layout.size]
    | byteArray bs =>
      rw [hd] at hs
      rcases hs with ⟨off, hit, _⟩
      simp only [isNonLabelDir, ↓reduceIte, Kraken.Layout.size, ByteArray.size]
      rw [list_take_succ_of_getElem? hit, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, LoweredItem.byteLen, Array.length_toList]
    | word n e =>
      rw [hd] at hs
      rcases hs with ⟨off, dbs, hit, hlen, _, _⟩
      simp only [isNonLabelDir, ↓reduceIte, Kraken.Layout.size]
      rw [list_take_succ_of_getElem? hit, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, LoweredItem.byteLen, hlen]
    | instr inst =>
      rw [hd] at hs
      rcases hs with ⟨li, hit, _⟩
      simp only [isNonLabelDir, ↓reduceIte]
      change progByteOffset prog lm k + lm.instrSizeAt prog k = _
      dsimp only [LoweredModule.instrSizeAt, progByteOffset]
      rw [List.getElem?_eq_getElem hk_lt, hd, hit]
      dsimp only
      rw [list_take_succ_of_getElem? hit, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, LoweredItem.byteLen]

public theorem sizeBefore_toLayout_end (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (prog : _root_.Program) (baseAddr : Int64)
    (ha : progItemsAligned prog lm.items 0 = true) :
    ((lm.toLayout hwf prog baseAddr).apply prog).sizeBefore prog.length = lm.codeEnd := by
  rw [sizeBefore_toLayout lm hwf prog baseAddr ha prog.length (Nat.le_refl _)]
  dsimp only [progByteOffset]
  rw [List.take_length, ← (progItemsAligned_spec prog lm.items 0 ha).1, List.take_length, ← hwf.1]

public theorem addrOf_toLayout (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (prog : _root_.Program) (baseAddr : Int64)
    (ha : progItemsAligned prog lm.items 0 = true) {i : Nat} (hi : i ≤ prog.length) :
    ((lm.toLayout hwf prog baseAddr).apply prog).addrOf i =
      baseAddr + Int64.ofNat (progByteOffset prog lm i) := by
  rw [x64Executable_addrOf_eq, sizeBefore_toLayout lm hwf prog baseAddr ha i hi]
  rfl

private theorem progLabelOffsets_spec :
    ∀ (prog : List Directive) (items : List LoweredItem) (curPc : Nat)
      (l : String) (off : Nat),
      progItemsAligned prog items curPc = true →
      (l, off) ∈ progLabelOffsets prog items curPc →
      ∃ k : Nat, k < prog.length ∧ prog[k]? = some (.label l) ∧
        off = curPc + ((items.take (countNonLabelDirs (prog.take k))).map LoweredItem.byteLen).sum
  | [], _, _, _, _, _, hmem => by simp [progLabelOffsets] at hmem
  | .label l' :: rest, items, curPc, l, off, ha, hmem => by
    dsimp only [progItemsAligned] at ha
    simp only [progLabelOffsets, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · exact ⟨0, by simp, rfl, by simp [countNonLabelDirs]⟩
    · obtain ⟨k, hk, hget, hoff⟩ := progLabelOffsets_spec rest items curPc l off ha hmem'
      refine ⟨k + 1, Nat.succ_lt_succ hk, hget, ?_⟩
      simpa [List.take_succ_cons, countNonLabelDirs, isNonLabelDir] using hoff
  | .byteArray bs :: rest, [], _, _, _, ha, _ => by simp [progItemsAligned] at ha
  | .byteArray bs :: rest, .insn _ :: _, _, _, _, ha, _ => by simp [progItemsAligned] at ha
  | .byteArray bs :: rest, .data dOff dbs :: itemsRest, curPc, l, off, ha, hmem => by
    simp only [progItemsAligned, Bool.and_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨⟨_, hdbs⟩, hrest⟩
    dsimp only [progLabelOffsets, LoweredItem.byteLen] at hmem
    obtain ⟨k, hk, hget, hoff⟩ :=
      progLabelOffsets_spec rest itemsRest (curPc + dbs.length) l off hrest hmem
    refine ⟨k + 1, Nat.succ_lt_succ hk, hget, ?_⟩
    simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir, ↓reduceIte]
    rw [Nat.add_comm 1]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, LoweredItem.byteLen]
    omega
  | .word n e :: rest, [], _, _, _, ha, _ => by simp [progItemsAligned] at ha
  | .word n e :: rest, .insn _ :: _, _, _, _, ha, _ => by simp [progItemsAligned] at ha
  | .word n e :: rest, .data dOff dbs :: itemsRest, curPc, l, off, ha, hmem => by
    simp only [progItemsAligned, Bool.and_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨_, hrest⟩
    dsimp only [progLabelOffsets, LoweredItem.byteLen] at hmem
    obtain ⟨k, hk, hget, hoff⟩ :=
      progLabelOffsets_spec rest itemsRest (curPc + dbs.length) l off hrest hmem
    refine ⟨k + 1, Nat.succ_lt_succ hk, hget, ?_⟩
    simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir, ↓reduceIte]
    rw [Nat.add_comm 1]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, LoweredItem.byteLen]
    omega
  | .instr _ :: rest, [], _, _, _, ha, _ => by simp [progItemsAligned] at ha
  | .instr _ :: rest, .data _ _ :: _, _, _, _, ha, _ => by simp [progItemsAligned] at ha
  | .instr _ :: rest, .insn li :: itemsRest, curPc, l, off, ha, hmem => by
    simp only [progItemsAligned, Bool.and_eq_true] at ha
    dsimp only [progLabelOffsets, LoweredItem.byteLen] at hmem
    obtain ⟨k, hk, hget, hoff⟩ :=
      progLabelOffsets_spec rest itemsRest (curPc + (encodeResolved li.resolved).length) l off
        ha.2 hmem
    refine ⟨k + 1, Nat.succ_lt_succ hk, hget, ?_⟩
    simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir, ↓reduceIte]
    rw [Nat.add_comm 1]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, LoweredItem.byteLen]
    omega

private theorem lookupLabelList_mem {lbls : List (String × Nat)} {s : String} {off : Nat}
    (h : lookupLabelList lbls s = some off) : (s, off) ∈ lbls := by
  dsimp only [lookupLabelList] at h
  cases hf : lbls.find? (fun p => p.1 == s) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    have : (s, off) = p := Prod.ext hp.symm h.symm
    rwa [this]

private theorem hashMap_insert_mem_of_getElem?_eq_some
    (l : List (String × Nat)) (m : Std.HashMap String Nat)
    (hm : ∀ k v, m[k]? = some v → (k, v) ∈ l) :
    ∀ k v, ∀ a ∈ l, (m.insert a.1 a.2)[k]? = some v → (k, v) ∈ l := by
  intro k v a ha hget
  rw [Std.HashMap.getElem?_insert] at hget
  split at hget
  · next heq =>
    simp only [beq_iff_eq] at heq
    simp only [Option.some.injEq] at hget
    have : (k, v) = a := Prod.ext heq.symm hget.symm
    rwa [this]
  · exact hm k v hget

private theorem hashMap_foldl_mem (l : List (String × Nat)) (s : String) (off : Nat)
    (h : (l.foldl (fun (acc : Std.HashMap String Nat) p => acc.insert p.1 p.2) ∅)[s]? =
      some off) : (s, off) ∈ l := by
  have hfold : ∀ (xs : List (String × Nat)) (m : Std.HashMap String Nat),
      (∀ k v, m[k]? = some v → (k, v) ∈ l) →
      (∀ x, x ∈ xs → x ∈ l) →
      ∀ k v, (xs.foldl (fun acc (p : String × Nat) => acc.insert p.1 p.2) m)[k]? = some v →
        (k, v) ∈ l := by
    intro xs
    induction xs with
    | nil => intro m hm _ k v hkv; exact hm k v hkv
    | cons x xs ih =>
      intro m hm hsub k v hkv
      simp only [List.foldl_cons] at hkv
      exact ih (m.insert x.1 x.2)
        (fun k' v' h' => hashMap_insert_mem_of_getElem?_eq_some l m hm k' v' x
          (hsub x List.mem_cons_self) h')
        (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        k v hkv
  exact hfold l ∅ (fun _ _ h0 => by simp at h0) (fun _ hx => hx) s off h

private theorem pc_rel_int64_eq {m : Nat} (baseAddr : Int64) (curPc sz targetPc : Nat)
    (bv : BitVec m)
    (hbv : bv.signExtend 64 = BitVec.ofInt 64 ((targetPc : Int) - ((curPc + sz : Nat) : Int))) :
    (baseAddr + Int64.ofNat curPc) + Int64.ofNat sz + Int64.ofBitVec (bv.signExtend 64) =
      baseAddr + Int64.ofNat targetPc := by
  have hbv_eq : ((baseAddr + Int64.ofNat curPc) + Int64.ofNat sz +
      Int64.ofBitVec (bv.signExtend 64)).toBitVec = (baseAddr + Int64.ofNat targetPc).toBitVec := by
    have hof : ∀ n : Nat, (Int64.ofNat n).toBitVec = BitVec.ofInt 64 (n : Int) := by
      intro n
      apply BitVec.eq_of_toNat_eq
      simp [Int64.ofNat, Int64.toBitVec]
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, hof]
    rw [hbv, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    omega
  cases a : (baseAddr + Int64.ofNat curPc) + Int64.ofNat sz + Int64.ofBitVec (bv.signExtend 64)
  cases b : baseAddr + Int64.ofNat targetPc
  rw [a, b] at hbv_eq
  congr 1
  exact UInt64.eq_of_toBitVec_eq hbv_eq

private theorem checkSignedBits_32_signExtend (name : String) (v : Int) (d32 : BitVec 32)
    (h : checkSignedBits name 32 v = .ok d32) :
    d32.signExtend 64 = BitVec.ofInt 64 v := by
  dsimp only [checkSignedBits] at h
  split at h
  · cases h
  · next hrng =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hrng
    simp only [Except.ok.injEq] at h
    subst h
    apply BitVec.eq_of_toInt_eq
    have hlo : -(2 ^ 31 : Int) ≤ v := by simpa using hrng.1
    have hhi : v < (2 ^ 31 : Int) := by
      have : v ≤ 2147483647 := by simpa using hrng.2
      omega
    rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    have h1 : v.bmod (2 ^ 32) = v := by simp [Int.bmod]; omega
    have h2 : v.bmod (2 ^ 64) = v := by simp [Int.bmod]; omega
    simp [h1, h2]

private theorem condCode_beq_iff (c1 c2 : CondCode) : (c1 == c2) = true ↔ c1 = c2 := by
  cases c1 <;> cases c2 <;> decide

private theorem resolvedInstr_beq_iff (a b : ResolvedInstr) : (a == b) = true ↔ a = b :=
  beq_iff_eq

private theorem resolveRipFromLookup_sound
    {lookup : String → Option Nat} {baseAddr : Int64} {labels : Kraken.Label → Int64}
    (hlookup : ∀ s off, lookup s = some off → labels s = baseAddr + Int64.ofNat off)
    (curPc : Nat) :
    ∀ len disp d32, resolveRipFromLookup lookup curPc len disp = .ok d32 →
      match extractRelLabel? disp with
      | some sym =>
        (baseAddr + Int64.ofNat curPc) + Int64.ofNat len +
          Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt disp = .ok v ∧
          d32.signExtend 64 = BitVec.ofInt 64 v := by
  intro len disp d32 hd
  dsimp only [resolveRipFromLookup] at hd
  cases hex : extractRelLabel? disp with
  | none =>
    rw [hex] at hd
    simp only [bind, Except.bind] at hd
    cases hev : evalConstInt disp with
    | error _ => rw [hev] at hd; cases hd
    | ok v =>
      rw [hev] at hd
      exact ⟨v, rfl, checkSignedBits_32_signExtend _ v d32 hd⟩
  | some sym =>
    rw [hex] at hd
    dsimp only at hd ⊢
    cases hl : lookup sym with
    | none => rw [hl] at hd; cases hd
    | some targetPc =>
      rw [hl] at hd
      rw [hlookup sym targetPc hl]
      exact pc_rel_int64_eq baseAddr curPc len targetPc d32
        (checkSignedBits_32_signExtend _ _ d32 hd)

private theorem checkNonBranchMatches_sound
    {lookup : String → Option Nat} {baseAddr : Int64} {labels : Kraken.Label → Int64}
    (hlookup : ∀ s off, lookup s = some off → labels s = baseAddr + Int64.ofNat off)
    (inst : _root_.Instr) (ri : ResolvedInstr) (curPc : Nat)
    (h : (match resolveNonBranchInstr (resolveRipFromLookup lookup curPc) inst with
          | .ok ri' => ri' == ri
          | .error _ => false) = true) :
    ∃ (resRip : Nat → ConstExpr → Except String (BitVec 32)),
      (∀ len disp d32, resRip len disp = .ok d32 →
        match extractRelLabel? disp with
        | some sym => (baseAddr + Int64.ofNat curPc) + Int64.ofNat len +
            Int64.ofBitVec (d32.signExtend 64) = labels sym
        | none => ∃ v : Int, evalConstInt disp = .ok v ∧
            d32.signExtend 64 = BitVec.ofInt 64 v) ∧
      resolveNonBranchInstr resRip inst = .ok ri ∧
      (encodeResolved ri).length = (encodeResolved ri).length := by
  cases hres : resolveNonBranchInstr (resolveRipFromLookup lookup curPc) inst with
  | error _ => rw [hres] at h; cases h
  | ok ri' =>
    rw [hres] at h
    simp only [beq_iff_eq] at h
    subst h
    exact ⟨resolveRipFromLookup lookup curPc, resolveRipFromLookup_sound hlookup curPc, hres, rfl⟩

private theorem checkInsnMatches_sound
    {lookup : String → Option Nat} {baseAddr : Int64} {labels : Kraken.Label → Int64}
    (hlookup : ∀ s off, lookup s = some off → labels s = baseAddr + Int64.ofNat off)
    {inst : _root_.Instr} {ri : ResolvedInstr} {curPc : Nat}
    (h : checkInsnMatches lookup inst ri curPc = true) :
    M0MatchesKraken ri inst (baseAddr + Int64.ofNat curPc) (encodeResolved ri).length labels := by
  dsimp only [checkInsnMatches] at h
  dsimp only [M0MatchesKraken]
  split at h
  · next cc l =>
    cases hl : lookup l with
    | none => rw [hl] at h; cases h
    | some targetPc =>
      rw [hl] at h
      cases ri with
      | jcc8 cc' d8 =>
        simp only [Bool.and_eq_true, condCode_beq_iff, beq_iff_eq] at h
        rcases h with ⟨⟨rfl, hsz⟩, hbv⟩
        rw [hlookup l targetPc hl]
        exact Or.inl ⟨d8, rfl, hsz, pc_rel_int64_eq baseAddr curPc 2 targetPc d8 hbv⟩
      | jcc32 cc' d32 =>
        simp only [Bool.and_eq_true, condCode_beq_iff, beq_iff_eq] at h
        rcases h with ⟨⟨rfl, hsz⟩, hbv⟩
        rw [hlookup l targetPc hl]
        exact Or.inr ⟨d32, rfl, hsz, pc_rel_int64_eq baseAddr curPc 6 targetPc d32 hbv⟩
      | _ => cases h
  · next c =>
    cases hex : extractRelLabel? c with
    | some l =>
      rw [hex] at h
      dsimp only at h ⊢
      cases hl : lookup l with
      | none => rw [hl] at h; cases h
      | some targetPc =>
        rw [hl] at h
        cases ri with
        | jmp8 d8 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [hlookup l targetPc hl]
          exact Or.inl ⟨d8, rfl, h.1, pc_rel_int64_eq baseAddr curPc 2 targetPc d8 h.2⟩
        | jmp32 d32 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [hlookup l targetPc hl]
          exact Or.inr ⟨d32, rfl, h.1, pc_rel_int64_eq baseAddr curPc 5 targetPc d32 h.2⟩
        | _ => cases h
    | none =>
      rw [hex] at h
      dsimp only at h ⊢
      cases hev : evalConstInt c with
      | error _ => rw [hev] at h; cases h
      | ok delta =>
        rw [hev] at h
        cases ri with
        | jmp8 d8 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨delta, rfl, Or.inl ⟨d8, rfl, h.1, h.2⟩⟩
        | jmp32 d32 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨delta, rfl, Or.inr ⟨d32, rfl, h.1, h.2⟩⟩
        | _ => cases h
  · next c =>
    cases hex : extractRelLabel? c with
    | some l =>
      rw [hex] at h
      dsimp only at h ⊢
      cases hl : lookup l with
      | none => rw [hl] at h; cases h
      | some targetPc =>
        rw [hl] at h
        cases ri with
        | call32 d32 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [hlookup l targetPc hl]
          exact ⟨d32, rfl, h.1, pc_rel_int64_eq baseAddr curPc 5 targetPc d32 h.2⟩
        | _ => cases h
    | none =>
      rw [hex] at h
      dsimp only at h ⊢
      cases hev : evalConstInt c with
      | error _ => rw [hev] at h; cases h
      | ok delta =>
        rw [hev] at h
        cases ri with
        | call32 d32 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨delta, rfl, d32, rfl, h.1, h.2⟩
        | _ => cases h
  · exact checkNonBranchMatches_sound hlookup inst ri curPc h

private theorem checkProgInsnSemantics_spec :
    ∀ (lookup : String → Option Nat) (prog : List Directive)
      (items : List LoweredItem) (curPc : Nat),
      progItemsAligned prog items curPc = true →
      checkProgInsnSemantics lookup prog items curPc = true →
      ∀ (i : Nat) (hi : i < prog.length) (inst : _root_.Instr),
        prog[i] = .instr inst →
        ∃ li, items[countNonLabelDirs (prog.take i)]? = some (.insn li) ∧
          li.offset = curPc + ((items.take (countNonLabelDirs (prog.take i))).map
            LoweredItem.byteLen).sum ∧
          checkInsnMatches lookup inst li.resolved li.offset = true
  | _, [], _, _, _, _, _, hi, _, _ => by contradiction
  | lookup, .label l :: rest, items, curPc, ha, hsem, i, hi, inst, hdir => by
    dsimp only [progItemsAligned] at ha
    dsimp only [checkProgInsnSemantics] at hsem
    cases i with
    | zero => cases hdir
    | succ k =>
      have hk := checkProgInsnSemantics_spec lookup rest items curPc ha hsem k
        (Nat.lt_of_succ_lt_succ hi) inst hdir
      simpa [List.take_succ_cons, countNonLabelDirs, isNonLabelDir] using hk
  | _, .byteArray _ :: _, [], _, ha, _, _, _, _, _ => by simp [progItemsAligned] at ha
  | _, .byteArray _ :: _, .insn _ :: _, _, ha, _, _, _, _, _ => by simp [progItemsAligned] at ha
  | lookup, .byteArray bs :: rest, .data dOff dbs :: itemsRest, curPc, ha, hsem,
      i, hi, inst, hdir => by
    simp only [progItemsAligned, Bool.and_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨⟨_, hdbs⟩, hrest⟩
    subst dbs
    dsimp only [checkProgInsnSemantics] at hsem
    cases i with
    | zero => cases hdir
    | succ k =>
      have hk := checkProgInsnSemantics_spec lookup rest itemsRest
        (curPc + bs.data.toList.length) hrest hsem k (Nat.lt_of_succ_lt_succ hi) inst hdir
      simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir]
      simpa [Nat.add_comm 1, Nat.add_assoc, LoweredItem.byteLen] using hk
  | _, .word _ _ :: _, [], _, ha, _, _, _, _, _ => by simp [progItemsAligned] at ha
  | _, .word _ _ :: _, .insn _ :: _, _, ha, _, _, _, _, _ => by simp [progItemsAligned] at ha
  | lookup, .word n e :: rest, .data dOff dbs :: itemsRest, curPc, ha, hsem,
      i, hi, inst, hdir => by
    simp only [progItemsAligned, Bool.and_eq_true, beq_iff_eq] at ha
    dsimp only [checkProgInsnSemantics] at hsem
    cases i with
    | zero => cases hdir
    | succ k =>
      have hk := checkProgInsnSemantics_spec lookup rest itemsRest (curPc + dbs.length)
        ha.2 hsem k (Nat.lt_of_succ_lt_succ hi) inst hdir
      simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir]
      simpa [Nat.add_comm 1, Nat.add_assoc, LoweredItem.byteLen] using hk
  | _, .instr _ :: _, [], _, ha, _, _, _, _, _ => by simp [progItemsAligned] at ha
  | _, .instr _ :: _, .data _ _ :: _, _, ha, _, _, _, _, _ => by simp [progItemsAligned] at ha
  | lookup, .instr dInst :: rest, .insn li :: itemsRest, curPc, ha, hsem,
      i, hi, inst, hdir => by
    simp only [progItemsAligned, Bool.and_eq_true, beq_iff_eq] at ha
    simp only [checkProgInsnSemantics, Bool.and_eq_true] at hsem
    cases i with
    | zero =>
      cases hdir
      refine ⟨li, rfl, by simpa [countNonLabelDirs] using ha.1.1.1, ?_⟩
      simpa [ha.1.1.1] using hsem.1
    | succ k =>
      have hk := checkProgInsnSemantics_spec lookup rest itemsRest
        (curPc + (encodeResolved li.resolved).length) ha.2 hsem.2 k
        (Nat.lt_of_succ_lt_succ hi) inst hdir
      simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir]
      simpa [Nat.add_comm 1, Nat.add_assoc, LoweredItem.byteLen] using hk

/-! ## 8. Theorem B: Verified Layout & `CodeImageRefinesHost` (`∀ baseAddr`) -/

private theorem loweredModule_layout_sound_core
    (prog : _root_.Program) (lm : LoweredModule) (baseAddr : Int64)
    (hwf : LoweredModuleWf lm) (hnd : labelsNodupBy x64LabelOf? prog = true)
    (ha : progItemsAligned prog lm.items 0 = true)
    (hsmall : lm.codeEnd < 2 ^ 64)
    {lookup : String → Option Nat}
    (hlookup_mem : ∀ s off, lookup s = some off → (s, off) ∈ progLabelOffsets prog lm.items 0)
    (hsem : checkProgInsnSemantics lookup prog lm.items 0 = true) :
    let layout := lm.toLayout hwf prog baseAddr
    let exe := layout.apply prog
    let image := emitText lm
    (∀ i, i ≤ prog.length → exe.sizeBefore i = progByteOffset prog lm i) ∧
    exe.sizeBefore prog.length = lm.codeEnd ∧
    (∀ i, exe.addrOf i = baseAddr + Int64.ofNat (exe.sizeBefore i)) ∧
    (∃ hsz : exe.sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64Host prog layout hsz)) ∧
    CodeImageRefinesHost M0DecodeRel prog layout image := by
  intro layout exe image
  have hsb := sizeBefore_toLayout lm hwf prog baseAddr ha
  have hend := sizeBefore_toLayout_end lm hwf prog baseAddr ha
  have hsz : exe.sizeBefore prog.length < 2 ^ 64 := by rw [hend]; exact hsmall
  have hu : @_root_.Host.LabelsUnique (mkX64Host prog layout hsz) :=
    mkX64Host_labelsUnique_of_nodup prog layout hsz hnd
  have hlookup_label : ∀ s off, lookup s = some off →
      (_root_.Executable.labels exe).label s = baseAddr + Int64.ofNat off := by
    intro s off hs
    obtain ⟨k, hk, hget, hoff⟩ :=
      progLabelOffsets_spec prog lm.items 0 s off ha (hlookup_mem s off hs)
    have hlab := x64Host_label_eq_addrOf_of_unique prog layout hsz hu hget
    rw [hlab, x64Executable_addrOf_eq, hsb k (Nat.le_of_lt hk)]
    dsimp only [progByteOffset]
    rw [hoff, Nat.zero_add]
    rfl
  have hspec := (progItemsAligned_spec prog lm.items 0 ha).2
  have himg_sz : image.size = exe.sizeBefore prog.length := by
    change (emitText lm).size = exe.sizeBefore prog.length
    rw [emitText_size lm hwf, hend]
  refine ⟨hsb, hend, fun i => x64Executable_addrOf_eq layout prog i, ⟨hsz, hu⟩,
    himg_sz, hsz, fun i hi => ?_⟩
  let j := countNonLabelDirs (prog.take i)
  have hs_i := hspec i hi
  have hoff_eq : exe.sizeBefore i = progByteOffset prog lm i := hsb i (Nat.le_of_lt hi)
  dsimp only
  cases hd : prog[i] with
  | label l =>
    simp [Kraken.Layout.size]
  | byteArray bs =>
    rw [hd] at hs_i
    rcases hs_i with ⟨off, hit, hoff⟩
    have hj_lt : j < lm.items.length := (List.getElem?_eq_some_iff.mp hit).1
    have hj_eq : lm.items[j] = .data off bs.data.toList := (List.getElem?_eq_some_iff.mp hit).2
    have hsz_i : layout.size (.byteArray bs) i = lm.items[j].byteLen := by
      dsimp only [Kraken.Layout.size]
      rw [hj_eq, LoweredItem.byteLen, ByteArray.size, Array.length_toList]
    have hoff_item : exe.sizeBefore i = lm.items[j].offset := by
      rw [hj_eq]
      dsimp only [progByteOffset] at hoff_eq
      rw [Nat.zero_add] at hoff
      exact hoff_eq.trans hoff.symm
    have hext := extract_emitText_item lm hwf j hj_lt
    rw [← hoff_item, ← hsz_i] at hext
    rw [hj_eq] at hext
    exact hext
  | word n e =>
    rw [hd] at hs_i
    rcases hs_i with ⟨off, dbs, hit, hlen, hew, hoff⟩
    have hj_lt : j < lm.items.length := (List.getElem?_eq_some_iff.mp hit).1
    have hj_eq : lm.items[j] = .data off dbs := (List.getElem?_eq_some_iff.mp hit).2
    have hsz_i : layout.size (.word n e) i = lm.items[j].byteLen := by
      rw [hj_eq]; simp [Kraken.Layout.size, LoweredItem.byteLen, hlen]
    have hoff_item : exe.sizeBefore i = lm.items[j].offset := by
      rw [hj_eq]
      dsimp only [progByteOffset] at hoff_eq
      rw [Nat.zero_add] at hoff
      exact hoff_eq.trans hoff.symm
    have hext := extract_emitText_item lm hwf j hj_lt
    rw [← hoff_item, ← hsz_i] at hext
    rw [hj_eq] at hext
    obtain ⟨v, hv, hdbs_eq⟩ := encodeWordBytes_eq_toBytes hew
    exact ⟨v, hv, hext.trans hdbs_eq⟩
  | instr inst =>
    rw [hd] at hs_i
    rcases hs_i with ⟨li, hit, hoff, hrel, h1, h15⟩
    have hj_lt : j < lm.items.length := (List.getElem?_eq_some_iff.mp hit).1
    have hj_eq : lm.items[j] = .insn li := (List.getElem?_eq_some_iff.mp hit).2
    have hsz_i : layout.size (.instr inst) i = (encodeResolved li.resolved).length := by
      change lm.instrSizeAt prog i = (encodeResolved li.resolved).length
      dsimp only [LoweredModule.instrSizeAt]
      rw [List.getElem?_eq_getElem hi, hd, hit]
    have hsz_item : layout.size (.instr inst) i = lm.items[j].byteLen := by
      rw [hj_eq, LoweredItem.byteLen]; exact hsz_i
    have hoff_item : exe.sizeBefore i = lm.items[j].offset := by
      rw [hj_eq]
      dsimp only [progByteOffset] at hoff_eq
      rw [Nat.zero_add] at hoff
      exact hoff_eq.trans hoff.symm
    have hli_off : li.offset = exe.sizeBefore i := by
      rw [hoff_item, hj_eq]; rfl
    have hliWf : LoweredItemWf (.insn li) := by
      have hwfj := (hwf.2.1 j hj_lt).2
      rwa [hj_eq] at hwfj
    have hext := extract_emitText_item lm hwf j hj_lt
    rw [← hoff_item, ← hsz_item, hj_eq] at hext
    change ((image.extract (exe.sizeBefore i)
        (exe.sizeBefore i + layout.size (.instr inst) i)).data.toList) =
        encodeResolved li.resolved at hext
    obtain ⟨li', hit', hli'_off, hmatch⟩ :=
      checkProgInsnSemantics_spec lookup prog lm.items 0 ha hsem i hi inst hd
    rw [hit] at hit'
    simp only [Option.some.injEq, LoweredItem.insn.injEq] at hit'
    subst hit'
    have hm := checkInsnMatches_sound hlookup_label hmatch
    have hpc_eq : exe.addrOf i = baseAddr + Int64.ofNat li.offset := by
      rw [x64Executable_addrOf_eq, hli_off]
      rfl
    refine ⟨by omega, by omega, fun tail => ?_⟩
    refine ⟨li.resolved, tail, ?_, hsz_i.symm, by omega, by omega, ?_⟩
    · rw [hext]
      exact decode_encode_eq_some li.resolved hliWf.1 tail
    · rw [hpc_eq, hsz_i]
      exact hm

/-- **Theorem B (Parametric over `DecodeRel`):** verified assembly produces a real variable-length
`Kraken.Layout` (`1..15`B per instruction) whose `sizeBefore` matches `progByteOffset`,
`addrOf = baseAddr + sizeBefore`, `Host.LabelsUnique` holds, and `CodeImageRefinesHost DecodeRel`
holds for EVERY `baseAddr : Int64`, given any decoder bridge `M0DecodeRel → DecodeRel`. -/
public theorem assemble_layout_sound_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {prog : _root_.Program} {lm : LoweredModule}
    (hok : assembleValidated prog = .ok lm) (baseAddr : Int64) :
    let hwf := assembleValidated_wf hok
    let layout := lm.toLayout hwf prog baseAddr
    let exe := layout.apply prog
    let image := emitText lm
    (∀ i, i ≤ prog.length → exe.sizeBefore i = progByteOffset prog lm i) ∧
    exe.sizeBefore prog.length = lm.codeEnd ∧
    (∀ i, exe.addrOf i = baseAddr + Int64.ofNat (exe.sizeBefore i)) ∧
    (∃ hsz : exe.sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64Host prog layout hsz)) ∧
    CodeImageRefinesHost DecodeRel prog layout image := by
  have hwf := assembleValidated_wf hok
  unfold assembleValidated at hok
  simp only [bind, Except.bind] at hok
  cases hl : lowerDirectives [] prog false with
  | error _ => rw [hl] at hok; cases hok
  | ok lm0 =>
    rw [hl] at hok; dsimp only at hok
    cases hrel : lm0.relocs.isEmpty with
    | false =>
      rw [hrel] at hok
      simp only [Bool.not_false, ↓reduceIte] at hok
      cases hok
    | true =>
      rw [hrel] at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hchk : checkProgLowered prog lm0 with
      | false =>
        rw [hchk] at hok
        simp only [Bool.not_false, ↓reduceIte] at hok
        cases hok
      | true =>
        rw [hchk] at hok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hlt : lm0.codeEnd < 2 ^ 64
        · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            pure, Except.pure, Except.ok.injEq] at hok
          rcases hok with rfl
          simp only [checkProgLowered, Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hnd, ha⟩, hsem⟩
          have hcore := loweredModule_layout_sound_core prog lm0 baseAddr hwf hnd ha hlt
            (fun s off hs => hashMap_foldl_mem (progLabelOffsets prog lm0.items 0) s off hs) hsem
          refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1,
            CodeImageRefinesHost.mono hbridge hcore.2.2.2.2⟩
        · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte] at hok
          cases hok

/-- **Theorem B (`M0DecodeRel` specialization):** runtime verified assembly soundness. -/
public theorem assemble_layout_sound
    {prog : _root_.Program} {lm : LoweredModule}
    (hok : assembleValidated prog = .ok lm) (baseAddr : Int64) :
    let hwf := assembleValidated_wf hok
    let layout := lm.toLayout hwf prog baseAddr
    let exe := layout.apply prog
    let image := emitText lm
    (∀ i, i ≤ prog.length → exe.sizeBefore i = progByteOffset prog lm i) ∧
    exe.sizeBefore prog.length = lm.codeEnd ∧
    (∀ i, exe.addrOf i = baseAddr + Int64.ofNat (exe.sizeBefore i)) ∧
    (∃ hsz : exe.sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64Host prog layout hsz)) ∧
    CodeImageRefinesHost M0DecodeRel prog layout image :=
  assemble_layout_sound_rel M0DecodeRel (fun _ _ _ _ _ h => h) hok baseAddr

/-- **Theorem B (Kernel literal validator, parametric over `DecodeRel`):** proves
`LoweredModuleWf`, `sizeBefore`, `addrOf`, `Host.LabelsUnique`, and `CodeImageRefinesHost`
from `checkLoweredLit prog lm = true` without running `Lower.lowerDirectives` in the kernel. -/
public theorem assembleLit_layout_sound_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {prog : _root_.Program} {lm : LoweredModule}
    (hlit : checkLoweredLit prog lm = true) (baseAddr : Int64) :
    let hwf := checkLoweredLit_wf prog lm hlit
    let layout := lm.toLayout hwf prog baseAddr
    let exe := layout.apply prog
    let image := emitText lm
    (∀ i, i ≤ prog.length → exe.sizeBefore i = progByteOffset prog lm i) ∧
    exe.sizeBefore prog.length = lm.codeEnd ∧
    (∀ i, exe.addrOf i = baseAddr + Int64.ofNat (exe.sizeBefore i)) ∧
    (∃ hsz : exe.sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64Host prog layout hsz)) ∧
    CodeImageRefinesHost DecodeRel prog layout image := by
  have hwf := checkLoweredLit_wf prog lm hlit
  have hlit' := hlit
  simp only [checkLoweredLit, Bool.and_eq_true] at hlit'
  rcases hlit' with ⟨⟨⟨⟨⟨⟨hnd, _⟩, _⟩, _⟩, ha⟩, hsem⟩, hlt_ble⟩
  have hlt : lm.codeEnd < 2 ^ 64 := by
    have hle := Nat.le_of_ble_eq_true hlt_ble
    omega
  have hcore := loweredModule_layout_sound_core prog lm baseAddr hwf hnd ha hlt
    (fun s off hs => lookupLabelList_mem hs) hsem
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1,
    CodeImageRefinesHost.mono hbridge hcore.2.2.2.2⟩

/-- **Theorem B (`checkLoweredLit` specialization to `M0DecodeRel`).** -/
public theorem assembleLit_layout_sound
    {prog : _root_.Program} {lm : LoweredModule}
    (hlit : checkLoweredLit prog lm = true) (baseAddr : Int64) :
    let hwf := checkLoweredLit_wf prog lm hlit
    let layout := lm.toLayout hwf prog baseAddr
    let exe := layout.apply prog
    let image := emitText lm
    (∀ i, i ≤ prog.length → exe.sizeBefore i = progByteOffset prog lm i) ∧
    exe.sizeBefore prog.length = lm.codeEnd ∧
    (∀ i, exe.addrOf i = baseAddr + Int64.ofNat (exe.sizeBefore i)) ∧
    (∃ hsz : exe.sizeBefore prog.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64Host prog layout hsz)) ∧
    CodeImageRefinesHost M0DecodeRel prog layout image :=
  assembleLit_layout_sound_rel M0DecodeRel (fun _ _ _ _ _ h => h) hlit baseAddr

/-! ## 9. Theorem C: Zero-Reproof `LinkedCert` & `LinkedCertScc` Composition -/

private theorem x64Target_labelsUnique_of_host {h : _root_.Host}
    (hu : @_root_.Host.LabelsUnique h) : x64Target.LabelsUnique h :=
  fun i j l hi hj => hu i j l hi hj

private theorem linkedCert_fnSpec_on_assembled
    (DecodeRel : DecodeRelType)
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} (hwfLm : LoweredModuleWf lm)
    (hsnd : ∀ baseAddr : Int64,
      let layout := lm.toLayout hwfLm cert.code baseAddr
      let exe := layout.apply cert.code
      (∃ hsz : exe.sizeBefore cert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64Host cert.code layout hsz)) ∧
      CodeImageRefinesHost DecodeRel cert.code layout (emitText lm))
    (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout hwfLm cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨⟨hsz, hu⟩, href⟩ := hsnd baseAddr
  let layout := lm.toLayout hwfLm cert.code baseAddr
  let h : _root_.Host := mkX64Host cert.code layout hsz
  refine ⟨h, rfl, rfl, hu, href, fun f hf => ?_⟩
  have hc : cert.code.IsInfixAt (x64Target.mach.prog h) 0 := List.prefix_refl cert.code
  exact cert.fnSpec h Γ 0 hc (x64Target_labelsUnique_of_host hu) hacyc hwf hwp
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) hf

/-- **Theorem C (`LinkedCert` -> variable-length `Host.ofLayout`, parametric over `DecodeRel`):**
zero-reproof composition upgrading any closed x64 `LinkedCert` from synthetic 4-byte
`x64UniformLayout` onto real `1..15`B assembled layout for EVERY `baseAddr : Int64`. -/
public theorem linkedCert_assembled_sound_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) :=
  linkedCert_fnSpec_on_assembled DecodeRel cert (assembleValidated_wf hok)
    (fun b => let r := assemble_layout_sound_rel DecodeRel hbridge hok b; ⟨r.2.2.2.1, r.2.2.2.2⟩)
    baseAddr Γ hacyc hwf hwp

/-- **Theorem C (`M0DecodeRel` specialization for `assembleValidated`).** -/
public theorem linkedCert_assembled_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) :=
  linkedCert_assembled_sound_rel M0DecodeRel (fun _ _ _ _ _ h => h) cert hok baseAddr Γ hacyc hwf
    hwp

/-- **Theorem C (Source-level non-exiting `FnSpec` on variable-length `Host.ofLayout`).** -/
public theorem linkedCert_assembled_sound_src
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hleg : LegalSigAll x64LegalTarget mod.fns)
    (hnoex : ∀ f ∈ mod.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX) := by
  obtain ⟨⟨hsz, hu⟩, href⟩ :=
    let r := assemble_layout_sound hok baseAddr; And.intro r.2.2.2.1 r.2.2.2.2
  let layout := lm.toLayout (assembleValidated_wf hok) cert.code baseAddr
  let h : _root_.Host := mkX64Host cert.code layout hsz
  refine ⟨h, rfl, rfl, hu, href, fun f hf => ?_⟩
  have hc : cert.code.IsInfixAt (x64Target.mach.prog h) 0 := List.prefix_refl cert.code
  exact cert.fnSpec_noExit_of_legalSigAll h Γ 0 hc (x64Target_labelsUnique_of_host hu)
    hacyc hwf hleg hwp hf (hnoex f hf)

/-- **Theorem C (`checkLoweredLit` kernel-fast literal certificate composition).** -/
public theorem linkedCertLit_assembled_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} (hlit : checkLoweredLit cert.code lm = true) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout (checkLoweredLit_wf cert.code lm hlit) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) :=
  linkedCert_fnSpec_on_assembled M0DecodeRel cert
    (checkLoweredLit_wf cert.code lm hlit)
    (fun b => let r := assembleLit_layout_sound hlit b; ⟨r.2.2.2.1, r.2.2.2.2⟩)
    baseAddr Γ hacyc hwf hwp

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

private theorem linkedCertScc_fnSpec_on_assembled
    (DecodeRel : DecodeRelType)
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {lm : LoweredModule} (hwfLm : LoweredModuleWf lm)
    (hsnd : ∀ baseAddr : Int64,
      let layout := lm.toLayout hwfLm cert.code baseAddr
      let exe := layout.apply cert.code
      (∃ hsz : exe.sizeBefore cert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64Host cert.code layout hsz)) ∧
      CodeImageRefinesHost DecodeRel cert.code layout (emitText lm))
    (baseAddr : Int64) (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout hwfLm cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨⟨hsz, hu⟩, href⟩ := hsnd baseAddr
  let layout := lm.toLayout hwfLm cert.code baseAddr
  let h : _root_.Host := mkX64Host cert.code layout hsz
  refine ⟨h, rfl, rfl, hu, href, fun f hf => ?_⟩
  have hp := checkLinkSccList_parts cert.linkCheck
  have hnd_fns := (List.nodup_append.mp hp.2.2.2.2.1).1
  have hnd :
      ((sccChunksFns cert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
    simpa using hnd_fns
  have hc : (sccChunksCode cert.chunks).IsInfixAt (x64Target.mach.prog h) 0 :=
    List.prefix_refl cert.code
  obtain ⟨c, hcin, hfcin⟩ := mem_chunk_of_mem_scc (cert.fns_eq ▸ hf)
  have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False)
    cert.chunks 0 hc (x64Target_labelsUnique_of_host hu) hp.1 cert.callsCheck hnd
    (fun g hg => hwf g (cert.fns_eq ▸ hg))
    (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hp.2.1
    (fun _ hx => nomatch hx) c hcin f hfcin
  rw [cert.bound_eq_chunk hcin (List.mem_map_of_mem hfcin)]
  exact hres

/-- **Theorem C (`LinkedCertScc` -> variable-length `Host.ofLayout`, parametric over
`DecodeRel`):** upgrades any mixed acyclic + cyclic budget-SCC x64 `LinkedCertScc` onto
real assembled `1..15`B `Host.ofLayout` for EVERY `baseAddr : Int64`. -/
public theorem linkedCertScc_assembled_sound_rel
    (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) :=
  linkedCertScc_fnSpec_on_assembled DecodeRel cert (assembleValidated_wf hok)
    (fun b => let r := assemble_layout_sound_rel DecodeRel hbridge hok b; ⟨r.2.2.2.1, r.2.2.2.2⟩)
    baseAddr hwf

/-- **Theorem C (`LinkedCertScc` specialization to `M0DecodeRel`).** -/
public theorem linkedCertScc_assembled_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) :=
  linkedCertScc_assembled_sound_rel M0DecodeRel (fun _ _ _ _ _ h => h) cert hok baseAddr hwf

/-- **Theorem C (`LinkedCertScc` kernel-fast literal certificate composition).** -/
public theorem linkedCertSccLit_assembled_sound
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {lm : LoweredModule} (hlit : checkLoweredLit cert.code lm = true) (baseAddr : Int64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ h : _root_.Host,
      h.prog = cert.code ∧
      h.layout = lm.toLayout (checkLoweredLit_wf cert.code lm hlit) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (cert.bound f.name) nX) :=
  linkedCertScc_fnSpec_on_assembled M0DecodeRel cert
    (checkLoweredLit_wf cert.code lm hlit)
    (fun b => let r := assembleLit_layout_sound hlit b; ⟨r.2.2.2.1, r.2.2.2.2⟩)
    baseAddr hwf

end LeanQbe.T.Amd64.Asm
