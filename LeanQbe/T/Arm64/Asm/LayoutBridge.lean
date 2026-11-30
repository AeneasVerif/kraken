module

public import Kraken.Layout
public import Kraken.AArch64.WP.Host
public import LeanQbe.T.Arm64.Asm.Lower
public import LeanQbe.T.Arm64.Asm.LowerSound
public import LeanQbe.T.Arm64.Asm.Decode
public import LeanQbe.T.Arm64.Asm.LayoutBridgePasses
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.LinkRec

/-!
# AArch64 Verified Assembler Layout Bridge (`LayoutBridge`)

Bridges our verified AArch64 assembler (`Lower`, `EmitElf`, `LowerSound`, `Decode`) into
`Kraken.Layout`, `Kraken.AArch64.Host.ofLayout`, `LeanQbe.T.LinkedCert`, and
`LeanQbe.T.LinkedCertScc` with zero edits to `Kraken/`:

1. **Kraken Layout / `Host.ofLayout` Adapter (`section KrakenAdapter`)**: thin, localized
   wrapper lemmas over `Kraken.Layout`, `Kraken.Executable.{sizeBefore, addrOf}`, and
   `Host.ofLayout` so adapting to upstream `Layout p` / `WellFormedLayout` changes touches only
   Section 1.
2. **Lowered Layout & Assembled Host**: `loweredLayout` (4-byte instruction strides proved
   positive directly from `LoweredModuleWf`), `poolTailDirectives`, `assembledProg`,
   `assembledProg_sizeBefore_total`, and `loweredHost`.
3. **Offsets, Addresses, Unique Labels, & `CodeImageRefinesHost`**: exact `sizeBefore`,
   `addrOf i = baseAddr + .ofNat off_i`, `Host.LabelsUnique`, and parametric
   `CodeImageRefinesHost DecodeRel bytes baseAddr lm h` instantiated immediately with
   `Arm64DecodeRel` (`Arm64.Asm.decode`).
4. **Zero-Reproof Certificate Composition**:
   - `linkedCert_assembled_sound` (plus `_noAlignNop`, `_src` variants): upgrades any
     AArch64 `LinkedCert` to `loweredHost` + `CodeImageRefinesHost` + `armTarget.FnSpec`.
   - `linkedCertScc_assembled_sound` (plus `_noAlignNop`, `_src` variants): upgrades any
     AArch64 `LinkedCertScc` to `loweredHost` + `CodeImageRefinesHost` + `armTarget.FnSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Asm

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Asm
open LeanQbe.T.LinkRec

/-! ## 1. `Kraken.Layout` / `Host.ofLayout` Adapter Lemmas -/

section KrakenAdapter

private theorem mapIdx_take_le {α β : Type _} (f : Nat → α → β) :
    ∀ (xs : List α) (k : Nat), (xs.mapIdx f).take k = (xs.take k).mapIdx f
  | [], _ => by simp
  | x :: xs, 0 => by simp
  | x :: xs, k + 1 => by
    simp [List.mapIdx_cons, mapIdx_take_le (fun i => f (i + 1)) xs k]

private theorem mapIdx_append_eq {α β : Type _} (f : Nat → α → β) :
    ∀ (xs ys : List α),
      (xs ++ ys).mapIdx f = xs.mapIdx f ++ ys.mapIdx (fun i y => f (xs.length + i) y)
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.cons_append, List.mapIdx_cons, List.length_cons]
    congr 1
    rw [mapIdx_append_eq (fun i => f (i + 1)) xs ys]
    congr 1
    congr 1
    funext i y
    rw [Nat.add_right_comm]

private theorem map_mapIdx_eq {α β γ : Type _} (f : Nat → α → β) (g : β → γ) :
    ∀ (xs : List α), (xs.mapIdx f).map g = xs.mapIdx (fun i x => g (f i x))
  | [] => rfl
  | x :: xs => by simp [List.mapIdx_cons, map_mapIdx_eq (fun i => f (i + 1)) g xs]

public theorem layoutApply_sizeBefore_zero (layout : _root_.Layout) (prog : _root_.Program) :
    (layout.apply prog).sizeBefore 0 = 0 := by
  simp [Kraken.Executable.sizeBefore]

public theorem layoutApply_sizeBefore_succ (layout : _root_.Layout) (prog : _root_.Program)
    {k : Nat} {d : _root_.Directive} (hk : prog[k]? = some d) :
    (layout.apply prog).sizeBefore (k + 1) =
      (layout.apply prog).sizeBefore k + layout.size d k := by
  exact Kraken.Executable.sizeBefore_succ (layout.apply prog)
    (c := { directive := d, size := layout.size d k })
    (by rw [_root_.Layout.apply_getElem?, hk]; rfl)

public theorem layoutApply_sizeBefore_append_left (layout : _root_.Layout)
    (p₁ p₂ : _root_.Program) {k : Nat} (hk : k ≤ p₁.length) :
    (layout.apply (p₁ ++ p₂)).sizeBefore k = (layout.apply p₁).sizeBefore k := by
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  rw [mapIdx_take_le, mapIdx_take_le, List.take_append_of_le_length hk]

public theorem layoutApply_sizeBefore_append_right (layout : _root_.Layout)
    (p₁ p₂ : _root_.Program) (k : Nat) :
    (layout.apply (p₁ ++ p₂)).sizeBefore (p₁.length + k) =
      (layout.apply p₁).sizeBefore p₁.length +
        (((p₂.take k).mapIdx fun idx d => layout.size d (p₁.length + idx))).sum := by
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  rw [mapIdx_append_eq]
  have hlen :
      (p₁.mapIdx fun idx d =>
        ({ directive := d, size := layout.size d idx } : Kraken.Sized _root_.Directive)).length =
        p₁.length := by simp
  rw [List.take_append, hlen]
  have hsub : p₁.length + k - p₁.length = k := Nat.add_sub_cancel_left _ _
  rw [List.take_of_length_le (by simp), hsub, List.map_append, List.sum_append]
  congr 1
  · rw [List.take_of_length_le (by simp)]
  · rw [mapIdx_take_le, map_mapIdx_eq]

public theorem layoutApply_size_shift (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4)
    (d : _root_.Directive) (idx : Nat) :
    layout.size d idx = layout.size d 0 := by
  cases d with
  | instr ins => rw [h4 ins idx, h4 ins 0]
  | label _ => rfl
  | byteArray _ => rfl
  | word _ _ => rfl

public theorem layoutApply_sizeBefore_append_uniform (layout : _root_.Layout)
    (h4 : ∀ (ins : _root_.Instr) (idx : Nat), layout.size (.instr ins) idx = 4)
    (p₁ p₂ : _root_.Program) (k : Nat) :
    (layout.apply (p₁ ++ p₂)).sizeBefore (p₁.length + k) =
      (layout.apply p₁).sizeBefore p₁.length + (layout.apply p₂).sizeBefore k := by
  rw [layoutApply_sizeBefore_append_right]
  congr 1
  simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply]
  rw [mapIdx_take_le, map_mapIdx_eq]
  congr 1
  congr 1
  funext idx d
  exact (layoutApply_size_shift layout h4 d (p₁.length + idx)).trans
    (layoutApply_size_shift layout h4 d idx).symm

public theorem hostOfLayout_prog (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) :
    @_root_.Host.prog (_root_.Host.ofLayout prog layout hsmall) = prog := rfl

public theorem hostOfLayout_exe (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) :
    @_root_.Host.exe (_root_.Host.ofLayout prog layout hsmall) = layout.apply prog := rfl

public theorem hostOfLayout_addrOf (prog : _root_.Program) (layout : _root_.Layout)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) (k : Nat) :
    @_root_.Host.addrOf (_root_.Host.ofLayout prog layout hsmall) k =
      layout.start + .ofNat ((layout.apply prog).sizeBefore k) := rfl

public theorem hostOfLayout_labelsUnique_of_nodup (prog : _root_.Program)
    (layout : _root_.Layout) (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64)
    (hnd : (_root_.Program.definedLabels prog).Nodup) :
    @_root_.Host.LabelsUnique (_root_.Host.ofLayout prog layout hsmall) :=
  @_root_.Host.labelsUnique_of_nodup (_root_.Host.ofLayout prog layout hsmall) hnd

public theorem hostOfLayout_label_eq_addrOf (prog : _root_.Program)
    (layout : _root_.Layout) (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64)
    (hu : @_root_.Host.LabelsUnique (_root_.Host.ofLayout prog layout hsmall))
    {l : Kraken.Label} {k : Nat} (hk : prog[k]? = some (.label l)) :
    letI : _root_.Host := _root_.Host.ofLayout prog layout hsmall
    Labels.label l = _root_.Host.addrOf k :=
  @_root_.Host.label_eq_addrOf_of_unique (_root_.Host.ofLayout prog layout hsmall) hu l k hk

public theorem hostOfLayout_defined_of_getElem? (prog : _root_.Program)
    (layout : _root_.Layout) (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64)
    {l : Kraken.Label} {k : Nat} (hk : prog[k]? = some (.label l)) :
    armTarget.Defined (_root_.Host.ofLayout prog layout hsmall) l :=
  ⟨k, hk⟩

end KrakenAdapter

/-! ## 2. Exact `Kraken.Layout` & Assembled `Host` from `LoweredModule` -/

/-- Exact byte stride of the `j`-th lowered instruction slot in `lm` (always `4` under
`LoweredModuleWf lm`). -/
@[expose] public def loweredInsnSize (lm : LoweredModule) (j : Nat) : Nat :=
  if h : j < lm.insns.length then
    if h1 : j + 1 < lm.insns.length then
      lm.insns[j + 1].offset - lm.insns[j].offset
    else
      lm.codeEnd - lm.insns[j].offset
  else
    4

public theorem loweredInsnSize_eq_four (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (j : Nat) : loweredInsnSize lm j = 4 := by
  unfold loweredInsnSize
  split
  · next hj =>
    have hoffj := (hwf.2.2.2 j hj).1
    split
    · next hj1 =>
      have hoffj1 := (hwf.2.2.2 (j + 1) hj1).1
      omega
    · have hce := hwf.1
      omega
  · rfl

public theorem loweredInsnSize_pos (lm : LoweredModule) (hwf : LoweredModuleWf lm) (j : Nat) :
    0 < loweredInsnSize lm j := by
  rw [loweredInsnSize_eq_four lm hwf j]
  omega

/-- Construct an exact `Kraken.Layout` at `baseAddr` from a well-formed `LoweredModule`,
proving `instrSize_pos` from `LoweredModuleWf`. -/
@[expose, instance_reducible] public def loweredLayout
    (baseAddr : Int64) (lm : LoweredModule) (hwf : LoweredModuleWf lm) : _root_.Layout where
  start := baseAddr
  instrSize idx := loweredInsnSize lm idx
  instrSize_pos := loweredInsnSize_pos lm hwf

public theorem loweredLayout_size_instr (baseAddr : Int64) (lm : LoweredModule)
    (hwf : LoweredModuleWf lm) (ins : _root_.Instr) (idx : Nat) :
    (loweredLayout baseAddr lm hwf).size (.instr ins) idx = 4 :=
  loweredInsnSize_eq_four lm hwf idx

/-- Exact trailing bytes after `lm.codeEnd` in `emitText lm`: optional 4-byte alignment pad
word (`0#32`) followed by little-endian 64-bit literal pool entries. -/
@[expose] public def emitPoolTailBytes (lm : LoweredModule) : ByteArray :=
  let padBuf := if lm.needPadWord then pushU32LE ByteArray.empty 0#32 else ByteArray.empty
  emitPool lm.poolEntries padBuf

private theorem size_pushU32LE_lb (bs : ByteArray) (w : BitVec 32) :
    (pushU32LE bs w).size = bs.size + 4 := by
  simp [pushU32LE, ByteArray.size_push]

private theorem size_pushU64LE_lb (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by
  simp [pushU64LE, size_pushU32LE_lb]

private theorem emitPool_size_lb (vals : List UInt64) (buf : ByteArray) :
    (emitPool vals buf).size = buf.size + 8 * vals.length := by
  induction vals generalizing buf with
  | nil => simp [emitPool]
  | cons _ _ ih => simp only [emitPool, List.length_cons]; rw [ih, size_pushU64LE_lb]; omega

public theorem emitPoolTailBytes_size (lm : LoweredModule) :
    (emitPoolTailBytes lm).size =
      (if lm.needPadWord then 4 else 0) + 8 * lm.poolEntries.length := by
  unfold emitPoolTailBytes
  rw [emitPool_size_lb]
  cases lm.needPadWord <;> simp [size_pushU32LE_lb]

/-- Trailing Kraken data directive(s) representing `lm.needPadWord` and `lm.poolEntries`. -/
@[expose] public def poolTailDirectives (lm : LoweredModule) : _root_.Program :=
  if lm.poolEntries.isEmpty && !lm.needPadWord then []
  else [.byteArray (emitPoolTailBytes lm)]

private theorem definedLabels_append_lb (p₁ p₂ : _root_.Program) :
    _root_.Program.definedLabels (p₁ ++ p₂) =
      _root_.Program.definedLabels p₁ ++ _root_.Program.definedLabels p₂ := by
  simp [_root_.Program.definedLabels, List.filterMap_append]

private theorem definedLabels_poolTail (lm : LoweredModule) :
    _root_.Program.definedLabels (poolTailDirectives lm) = [] := by
  unfold poolTailDirectives
  split <;> rfl

/-- Complete Kraken `Program` corresponding to `lowerDirectives globals dirs loopAlign = .ok lm`:
aligned instruction/label stream followed by optional pad + literal pool data block. -/
@[expose] public def assembledProg (loopAlign : Bool) (dirs : List _root_.Directive)
    (lm : LoweredModule) : _root_.Program :=
  alignDirs loopAlign dirs ++ poolTailDirectives lm

public theorem assembledProg_sizeBefore_total
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm) :
    let hwf := lowerDirectives_wf globals dirs loopAlign lm hlow
    let layout := loweredLayout baseAddr lm hwf
    let prog := assembledProg loopAlign dirs lm
    (layout.apply prog).sizeBefore prog.length = (emitText lm).size := by
  intro hwf layout prog
  have hspec := lowerDirectives_passes_spec globals dirs loopAlign lm layout
    (loweredLayout_size_instr baseAddr lm hwf) hlow
  have hcode : (layout.apply (alignDirs loopAlign dirs)).sizeBefore
      (alignDirs loopAlign dirs).length = lm.codeEnd := hspec.2.2.1
  have hemit := emitText_size lm hwf
  have ⟨_, hnil, hne, _⟩ := hwf
  dsimp only [prog, assembledProg, poolTailDirectives]
  by_cases htail : (lm.poolEntries.isEmpty && !lm.needPadWord) = true
  · simp only [htail, ↓reduceIte, List.append_nil]
    have hemp : lm.poolEntries = [] :=
      List.isEmpty_iff.mp (Bool.and_eq_true _ _ ▸ htail).1
    have hps := (hnil hemp).2
    rw [hcode, hemit, hemp, hps]
    simp
  · have htailF : (lm.poolEntries.isEmpty && !lm.needPadWord) = false :=
      Bool.eq_false_iff.mpr htail
    simp only [htailF, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
    rw [layoutApply_sizeBefore_append_uniform layout (loweredLayout_size_instr baseAddr lm hwf),
      hcode]
    have htail1 : (layout.apply [.byteArray (emitPoolTailBytes lm)]).sizeBefore 1 =
        (emitPoolTailBytes lm).size := by
      simp [Kraken.Executable.sizeBefore, Kraken.Layout.apply, Kraken.Layout.size]
    rw [htail1, emitPoolTailBytes_size, hemit]
    cases hpe : lm.poolEntries with
    | nil =>
      rcases hnil hpe with ⟨hnw, _⟩
      simp [hpe, hnw] at htailF
    | cons _ _ =>
      have hne' : lm.poolEntries ≠ [] := by rw [hpe]; intro h0; cases h0
      rcases hne hne' with ⟨_, hpad, hps⟩
      rw [hpad, hps]
      by_cases hmod : lm.codeEnd % 8 != 0 <;> simp [hmod] <;> omega

public theorem loweredHost_small
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) :
    ((loweredLayout baseAddr lm (lowerDirectives_wf globals dirs loopAlign lm hlow)).apply
      (assembledProg loopAlign dirs lm)).sizeBefore
      (assembledProg loopAlign dirs lm).length < 2 ^ 64 := by
  rw [assembledProg_sizeBefore_total baseAddr globals dirs loopAlign lm hlow]
  exact hsz

/-- Construct a `Kraken.AArch64.Host` directly via `Host.ofLayout` from a `LoweredModule`,
requiring only `(emitText lm).size < 2 ^ 64`. -/
@[expose, instance_reducible] public noncomputable def loweredHost
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) : _root_.Host :=
  _root_.Host.ofLayout (assembledProg loopAlign dirs lm)
    (loweredLayout baseAddr lm (lowerDirectives_wf globals dirs loopAlign lm hlow))
    (loweredHost_small baseAddr globals dirs loopAlign lm hlow hsz)

/-! ## 3. Labels, Offsets, Addresses, & `CodeImageRefinesHost` -/

public theorem lowerDirectives_labelsUnique
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) :
    @_root_.Host.LabelsUnique (loweredHost baseAddr globals dirs loopAlign lm hlow hsz) := by
  have hwf := lowerDirectives_wf globals dirs loopAlign lm hlow
  have hspec := lowerDirectives_passes_spec globals dirs loopAlign lm
    (loweredLayout baseAddr lm hwf) (loweredLayout_size_instr baseAddr lm hwf) hlow
  unfold loweredHost
  apply hostOfLayout_labelsUnique_of_nodup
  rw [assembledProg, definedLabels_append_lb, definedLabels_poolTail, List.append_nil,
    hspec.1]
  exact hspec.2.1

public theorem lowerDirectives_label_addrOf
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) :
    let h := loweredHost baseAddr globals dirs loopAlign lm hlow hsz
    ∀ lb ∈ lm.labels,
      ∃ k : Nat, h.prog[k]? = some (.label lb.name) ∧
        h.exe.sizeBefore k = lb.offset ∧
        (letI := h; Labels.label lb.name = h.addrOf k) ∧
        h.addrOf k = baseAddr + .ofNat lb.offset := by
  intro h lb hlb
  have hwf := lowerDirectives_wf globals dirs loopAlign lm hlow
  have layout := loweredLayout baseAddr lm hwf
  have hspec := lowerDirectives_passes_spec globals dirs loopAlign lm
    (loweredLayout baseAddr lm hwf) (loweredLayout_size_instr baseAddr lm hwf) hlow
  obtain ⟨k, hk, hoff⟩ := hspec.2.2.2.2.1 lb hlb
  have hkLt : k < (alignDirs loopAlign dirs).length := by
    rcases Nat.lt_or_ge k (alignDirs loopAlign dirs).length with hlt | hge
    · exact hlt
    · have : (alignDirs loopAlign dirs)[k]? = none := List.getElem?_eq_none hge
      rw [this] at hk; cases hk
  have hkProg : h.prog[k]? = some (.label lb.name) := by
    rw [show h.prog = assembledProg loopAlign dirs lm from rfl, assembledProg,
      List.getElem?_append_left hkLt]
    exact hk
  have hsb : h.exe.sizeBefore k = lb.offset := by
    rw [show h.exe = (loweredLayout baseAddr lm hwf).apply (assembledProg loopAlign dirs lm)
      from rfl, assembledProg, layoutApply_sizeBefore_append_left _ _ _ (by omega)]
    exact hoff
  have hu := lowerDirectives_labelsUnique baseAddr globals dirs loopAlign lm hlow hsz
  have hlbl := hostOfLayout_label_eq_addrOf (assembledProg loopAlign dirs lm)
    (loweredLayout baseAddr lm hwf)
    (loweredHost_small baseAddr globals dirs loopAlign lm hlow hsz) hu hkProg
  refine ⟨k, hkProg, hsb, hlbl, ?_⟩
  change baseAddr + .ofNat (h.exe.sizeBefore k) = baseAddr + .ofNat lb.offset
  rw [hsb]

public theorem lowerDirectives_defined
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    {lb : LoweredLabel} (hlb : lb ∈ lm.labels) :
    armTarget.Defined (loweredHost baseAddr globals dirs loopAlign lm hlow hsz) lb.name := by
  obtain ⟨k, hk, _⟩ :=
    lowerDirectives_label_addrOf baseAddr globals dirs loopAlign lm hlow hsz lb hlb
  exact ⟨k, hk⟩

/-- Concrete AArch64 decode relation instantiated by `Arm64.Asm.decode`. -/
@[expose] public def Arm64DecodeRel (word : BitVec 32) (ri : ResolvedInstr) : Prop :=
  decode word = some ri

/-- Code-image refinement invariant relating serialized `.text` bytes (`bytes`) and lowered module
(`lm`) at `baseAddr` to a `Kraken.AArch64.Host` (`h`), parameterized over `DecodeRel`. -/
@[expose] public def CodeImageRefinesHost
    (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (bytes : ByteArray)
    (baseAddr : Int64)
    (lm : LoweredModule)
    (h : _root_.Host) : Prop :=
  (h.exe.sizeBefore h.prog.length = bytes.size ∧
   lm.codeEnd ≤ bytes.size ∧
   lm.poolStart + 8 * lm.poolEntries.length = bytes.size) ∧
  (@_root_.Host.LabelsUnique h ∧
   ∀ lb ∈ lm.labels,
     ∃ k : Nat, h.prog[k]? = some (.label lb.name) ∧
       h.exe.sizeBefore k = lb.offset ∧
       (letI := h; Labels.label lb.name = h.addrOf k) ∧
       h.addrOf k = baseAddr + .ofNat lb.offset) ∧
  (∀ (k : Nat) (ins : _root_.Instr),
    h.prog[k]? = some (.instr ins) →
    ∃ i : Nat, ∃ (_hi : i < lm.insns.length),
      lm.insns[i].offset = 4 * i ∧
      h.exe.sizeBefore k = lm.insns[i].offset ∧
      h.addrOf k = baseAddr + .ofNat lm.insns[i].offset ∧
      DecodeRel (readU32LE bytes lm.insns[i].offset) lm.insns[i].resolved ∧
      InsnRefinesLm lm ins lm.insns[i]) ∧
  (∀ (i : Nat) (_hi : i < lm.insns.length),
    ∃ (k : Nat) (ins : _root_.Instr),
      h.prog[k]? = some (.instr ins) ∧
      lm.insns[i].offset = 4 * i ∧
      h.exe.sizeBefore k = lm.insns[i].offset ∧
      h.addrOf k = baseAddr + .ofNat lm.insns[i].offset ∧
      DecodeRel (readU32LE bytes lm.insns[i].offset) lm.insns[i].resolved ∧
      InsnRefinesLm lm ins lm.insns[i]) ∧
  (∀ (i : Nat) (_hi : i < lm.insns.length) (slot : Nat),
    lm.insns[i].poolSlot? = some slot →
    ∃ (imm19 : BitVec 19) (hsl : slot < lm.poolEntries.length),
      ((∃ w rt, lm.insns[i].resolved = .ldr w rt (.lit imm19)) ∨
       (∃ rt, lm.insns[i].resolved = .ldrsw rt (.lit imm19))) ∧
      lm.poolStart % 8 = 0 ∧
      (lm.insns[i].offset : Int) + (imm19.signExtend 64).toInt * 4 =
        (lm.poolStart + 8 * slot : Int) ∧
      readU64LE bytes (lm.poolStart + 8 * slot) = lm.poolEntries[slot])

private theorem poolTailDirectives_getElem?_ne_instr (lm : LoweredModule) (j : Nat)
    (ins : _root_.Instr) :
    (poolTailDirectives lm)[j]? ≠ some (.instr ins) := by
  unfold poolTailDirectives
  split
  · simp
  · cases j with
    | zero => simp
    | succ j' => simp

/-- Prove `CodeImageRefinesHost DecodeRel (emitText lm) baseAddr lm (loweredHost ...)` for any
`DecodeRel` satisfied by every 4-byte encoded word in `emitText lm`. -/
public theorem codeImageRefinesHost_of_decode
    (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (hdec : ∀ (i : Nat) (_hi : i < lm.insns.length),
      DecodeRel (readU32LE (emitText lm) (4 * i)) lm.insns[i].resolved) :
    CodeImageRefinesHost DecodeRel (emitText lm) baseAddr lm
      (loweredHost baseAddr globals dirs loopAlign lm hlow hsz) := by
  have hwf := lowerDirectives_wf globals dirs loopAlign lm hlow
  have hspec := lowerDirectives_passes_spec globals dirs loopAlign lm
    (loweredLayout baseAddr lm hwf) (loweredLayout_size_instr baseAddr lm hwf) hlow
  have hceLe : lm.codeEnd ≤ (emitText lm).size := by
    rw [emitText_size lm hwf]
    rcases hwf with ⟨_, hnil, hne, _⟩
    cases hpe : lm.poolEntries with
    | nil => rw [(hnil hpe).2]; omega
    | cons _ _ =>
      have hne' : lm.poolEntries ≠ [] := by rw [hpe]; intro h0; cases h0
      rw [(hne hne').2.2]
      split <;> omega
  refine ⟨⟨assembledProg_sizeBefore_total baseAddr globals dirs loopAlign lm hlow,
      hceLe, (emitText_size lm hwf).symm⟩,
    ⟨lowerDirectives_labelsUnique baseAddr globals dirs loopAlign lm hlow hsz,
      lowerDirectives_label_addrOf baseAddr globals dirs loopAlign lm hlow hsz⟩,
    ?_, ?_, ?_⟩
  · intro k ins hk
    change (assembledProg loopAlign dirs lm)[k]? = some (.instr ins) at hk
    have hkLt : k < (alignDirs loopAlign dirs).length := by
      rcases Nat.lt_or_ge k (alignDirs loopAlign dirs).length with hlt | hge
      · exact hlt
      · rw [assembledProg, List.getElem?_append_right hge] at hk
        exact absurd hk (poolTailDirectives_getElem?_ne_instr lm _ ins)
    rw [assembledProg, List.getElem?_append_left hkLt] at hk
    obtain ⟨i, hi, hsb, href⟩ := hspec.2.2.2.2.2.2.1 k ins hk
    have hoff := hspec.2.2.2.2.2.1 i hi
    have hsbFull : (loweredHost baseAddr globals dirs loopAlign lm hlow hsz).exe.sizeBefore k =
        lm.insns[i].offset := by
      change ((loweredLayout baseAddr lm hwf).apply
          (assembledProg loopAlign dirs lm)).sizeBefore k = lm.insns[i].offset
      rw [assembledProg, layoutApply_sizeBefore_append_left _ _ _ (by omega), hsb, hoff]
    have hadFull : (loweredHost baseAddr globals dirs loopAlign lm hlow hsz).addrOf k =
        baseAddr + .ofNat lm.insns[i].offset := by
      change baseAddr + .ofNat
          ((loweredHost baseAddr globals dirs loopAlign lm hlow hsz).exe.sizeBefore k) =
        baseAddr + .ofNat lm.insns[i].offset
      rw [hsbFull]
    exact ⟨i, hi, hoff, hsbFull, hadFull, hoff ▸ hdec i hi, href⟩
  · intro i hi
    obtain ⟨k, ins, hk, hsb, href⟩ := hspec.2.2.2.2.2.2.2.1 i hi
    have hkLt : k < (alignDirs loopAlign dirs).length := by
      rcases Nat.lt_or_ge k (alignDirs loopAlign dirs).length with hlt | hge
      · exact hlt
      · have : (alignDirs loopAlign dirs)[k]? = none := List.getElem?_eq_none hge
        rw [this] at hk; cases hk
    have hkFull : (loweredHost baseAddr globals dirs loopAlign lm hlow hsz).prog[k]? =
        some (.instr ins) := by
      change (assembledProg loopAlign dirs lm)[k]? = some (.instr ins)
      rw [assembledProg, List.getElem?_append_left hkLt]
      exact hk
    have hoff := hspec.2.2.2.2.2.1 i hi
    have hsbFull : (loweredHost baseAddr globals dirs loopAlign lm hlow hsz).exe.sizeBefore k =
        lm.insns[i].offset := by
      change ((loweredLayout baseAddr lm hwf).apply
          (assembledProg loopAlign dirs lm)).sizeBefore k = lm.insns[i].offset
      rw [assembledProg, layoutApply_sizeBefore_append_left _ _ _ (by omega), hsb, hoff]
    have hadFull : (loweredHost baseAddr globals dirs loopAlign lm hlow hsz).addrOf k =
        baseAddr + .ofNat lm.insns[i].offset := by
      change baseAddr + .ofNat
          ((loweredHost baseAddr globals dirs loopAlign lm hlow hsz).exe.sizeBefore k) =
        baseAddr + .ofNat lm.insns[i].offset
      rw [hsbFull]
    exact ⟨k, ins, hkFull, hoff, hsbFull, hadFull, hoff ▸ hdec i hi, href⟩
  · intro i hi slot hslot
    obtain ⟨imm19, hsl, hkind, halign, hdelta, hread⟩ :=
      emitText_pool_sound lm hwf i hi slot hslot
    have hoff := hspec.2.2.2.2.2.1 i hi
    exact ⟨imm19, hsl, hkind, halign, by rw [hoff]; exact hdelta, hread⟩

/-- Immediate instantiation of `CodeImageRefinesHost` with our verified AArch64 decoder
`LeanQbe.T.Arm64.Asm.decode`. -/
public theorem arm64_codeImageRefinesHost
    (baseAddr : Int64) (globals : List String) (dirs : List _root_.Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) :
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm
      (loweredHost baseAddr globals dirs loopAlign lm hlow hsz) :=
  codeImageRefinesHost_of_decode Arm64DecodeRel baseAddr globals dirs loopAlign lm hlow hsz
    (lowerDirectives_decode_insn globals dirs loopAlign lm hlow)

/-! ## 4. Zero-Reproof `LinkedCert` & `LinkedCertScc` Composition -/

private theorem exits_defined_of_assembledProg
    (baseAddr : Int64) (globals : List String)
    (code : List _root_.Directive) (exits : List Sym)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals (code ++ exits.map armTarget.frame.label) loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (hnoalign : alignDirs loopAlign (code ++ exits.map armTarget.frame.label) =
      code ++ exits.map armTarget.frame.label)
    {g : Sym} (hg : g ∈ exits) :
    armTarget.Defined
      (loweredHost baseAddr globals (code ++ exits.map armTarget.frame.label) loopAlign lm hlow hsz)
      g := by
  rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
  refine ⟨code.length + i, ?_⟩
  change (assembledProg loopAlign (code ++ exits.map armTarget.frame.label) lm)[code.length + i]? =
    some (.label exits[i])
  rw [assembledProg, hnoalign, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp; exact hi), List.getElem?_map]
  simp [hi]

private theorem code_infix_assembledProg
    (baseAddr : Int64) (globals : List String)
    (code : List _root_.Directive) (exits : List Sym)
    (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals (code ++ exits.map armTarget.frame.label) loopAlign = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (hnoalign : alignDirs loopAlign (code ++ exits.map armTarget.frame.label) =
      code ++ exits.map armTarget.frame.label) :
    code.IsInfixAt
      (armTarget.mach.prog
        (loweredHost baseAddr globals (code ++ exits.map armTarget.frame.label)
          loopAlign lm hlow hsz)) 0 := by
  refine ⟨exits.map armTarget.frame.label ++ poolTailDirectives lm, ?_⟩
  change code ++ (exits.map armTarget.frame.label ++ poolTailDirectives lm) =
    assembledProg loopAlign (code ++ exits.map armTarget.frame.label) lm
  rw [assembledProg, hnoalign, List.append_assoc]

/-- Zero-reproof composition upgrading ANY AArch64 `LinkedCert` to `Kraken.AArch64.Host.ofLayout`
(`loweredHost`) together with `CodeImageRefinesHost Arm64DecodeRel` and `Host.LabelsUnique`. -/
public theorem linkedCert_assembled_sound
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod ext₀ exits nX maxBound)
    (baseAddr : Int64) (globals : List String)
    (lm : LoweredModule)
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ ext₀,
      armTarget.FnSpec (loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz)
        p.1.1 (legalEnv lt (Env.ofModule mod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    {f : Fn} (hf : f ∈ mod.fns) :
    let h := loweredHost baseAddr globals
      (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
    armTarget.Defined h f.name ∧
    armTarget.FnSpec h f.name
      (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (cert.bound f.name) nX ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h := by
  intro h
  have hnoalign : alignDirs false (cert.code ++ exits.map armTarget.frame.label) =
      cert.code ++ exits.map armTarget.frame.label := alignDirs_false _
  have hu : armTarget.LabelsUnique h :=
    lowerDirectives_labelsUnique baseAddr globals _ false lm hlow hsz
  have hc := code_infix_assembledProg baseAddr globals cert.code exits false lm hlow hsz hnoalign
  have hexits : ∀ g ∈ exits, armTarget.Defined h g := fun g hg =>
    exits_defined_of_assembledProg baseAddr globals cert.code exits false lm hlow hsz hnoalign hg
  obtain ⟨hdef, hspec⟩ :=
    cert.fnSpec h Γ 0 hc hu hacyc hwf hwp hext hext_uniq hexits hf
  exact ⟨hdef, hspec,
    arm64_codeImageRefinesHost baseAddr globals _ false lm hlow hsz, hu⟩

/-- General `loopAlign` variant of `linkedCert_assembled_sound` when `lm` has no `.p2align`
NOP insertions (`lm.insns.all (!·.isAlignNop) = true`). -/
public theorem linkedCert_assembled_sound_noAlignNop
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod ext₀ exits nX maxBound)
    (baseAddr : Int64) (globals : List String) (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) loopAlign =
      .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (hnoNop : lm.insns.all (!·.isAlignNop) = true)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ ext₀,
      armTarget.FnSpec (loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) loopAlign lm hlow hsz)
        p.1.1 (legalEnv lt (Env.ofModule mod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    {f : Fn} (hf : f ∈ mod.fns) :
    let h := loweredHost baseAddr globals
      (cert.code ++ exits.map armTarget.frame.label) loopAlign lm hlow hsz
    armTarget.Defined h f.name ∧
    armTarget.FnSpec h f.name
      (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (cert.bound f.name) nX ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h := by
  intro h
  have hwfLm := lowerDirectives_wf globals _ loopAlign lm hlow
  have hspecLm := lowerDirectives_passes_spec globals _ loopAlign lm
    (loweredLayout baseAddr lm hwfLm) (loweredLayout_size_instr baseAddr lm hwfLm) hlow
  have hnoalign := hspecLm.2.2.2.2.2.2.2.2 hnoNop
  have hu : armTarget.LabelsUnique h :=
    lowerDirectives_labelsUnique baseAddr globals _ loopAlign lm hlow hsz
  have hc := code_infix_assembledProg baseAddr globals cert.code exits loopAlign lm hlow hsz
    hnoalign
  have hexits : ∀ g ∈ exits, armTarget.Defined h g := fun g hg =>
    exits_defined_of_assembledProg baseAddr globals cert.code exits loopAlign lm hlow hsz
      hnoalign hg
  obtain ⟨hdef, hspec⟩ :=
    cert.fnSpec h Γ 0 hc hu hacyc hwf hwp hext hext_uniq hexits hf
  exact ⟨hdef, hspec,
    arm64_codeImageRefinesHost baseAddr globals _ loopAlign lm hlow hsz, hu⟩

/-- Closed source-level `LinkedCert` composition (`ext₀ = []`, `lt.legalSig` fixes
`(f.as, f.rs)`, and `Γ` ignores exits). -/
public theorem linkedCert_assembled_sound_src
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound)
    (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    let h := loweredHost baseAddr globals
      (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
    armTarget.Defined h f.name ∧
    armTarget.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h := by
  intro h
  obtain ⟨hdef, hspec, href, hu⟩ :=
    linkedCert_assembled_sound cert baseAddr globals lm hlow hsz Γ hacyc hwf hwp
      (fun _ hm => nomatch hm) ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩ hf
  exact ⟨hdef,
    fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
      (List.mem_append_left _ (List.mem_map_of_mem hf)) hnoex hspec,
    href, hu⟩

private theorem mem_chunk_of_mem_sccChunksFns_lb {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {f : Fn} :
    ∀ {chunks : List (Chunk T lt exits nX)},
      f ∈ sccChunksFns chunks → ∃ c ∈ chunks, f ∈ c.fns
  | [], h => by simp [sccChunksFns] at h
  | c₀ :: cs, h => by
      dsimp only [sccChunksFns] at h
      rcases List.mem_append.mp h with h0 | hcs
      · exact ⟨c₀, List.mem_cons_self, h0⟩
      · obtain ⟨c', hc', hfc'⟩ := mem_chunk_of_mem_sccChunksFns_lb hcs
        exact ⟨c', List.mem_cons_of_mem _ hc', hfc'⟩

/-- Zero-reproof composition upgrading ANY AArch64 `LinkedCertScc` to
`Kraken.AArch64.Host.ofLayout` (`loweredHost`) together with
`CodeImageRefinesHost Arm64DecodeRel` and `Host.LabelsUnique`. -/
public theorem linkedCertScc_assembled_sound
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym}
    {nX maxBound : Nat} {extSigs : List SigEntry}
    (cert : LinkedCertScc armTarget L lt hcl mod ext₀ exits nX maxBound extSigs)
    (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (Γ₀ : Env) (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_ext : ∀ nm ∈ mod.fns.map Fn.name, nm ∉ extSigs.map Prod.fst)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hext : ∀ p ∈ ext₀,
      armTarget.FnSpec (loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz)
        p.1.1 (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    {f : Fn} (hf : f ∈ mod.fns) :
    let h := loweredHost baseAddr globals
      (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
    armTarget.Defined h f.name ∧
    armTarget.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (cert.bound f.name) nX ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h := by
  intro h
  have hnoalign : alignDirs false (cert.code ++ exits.map armTarget.frame.label) =
      cert.code ++ exits.map armTarget.frame.label := alignDirs_false _
  have hu : armTarget.LabelsUnique h :=
    lowerDirectives_labelsUnique baseAddr globals _ false lm hlow hsz
  have hc := code_infix_assembledProg baseAddr globals cert.code exits false lm hlow hsz hnoalign
  change (sccChunksCode cert.chunks).IsInfixAt (armTarget.mach.prog h) 0 at hc
  have hexits : ∀ g ∈ exits, armTarget.Defined h g := fun g hg =>
    exits_defined_of_assembledProg baseAddr globals cert.code exits false lm hlow hsz hnoalign hg
  have hp := checkLinkSccList_parts cert.linkCheck
  have hndFns := (List.nodup_append.mp hp.2.2.2.2.1).1
  have hndAll : ((sccChunksFns cert.chunks).map Fn.name ++ extSigs.map Prod.fst).Nodup :=
    List.nodup_append.mpr ⟨hndFns, hnd_ext,
      fun a ha b hb he => hdisj_ext a (cert.fns_eq ▸ ha) (he ▸ hb)⟩
  obtain ⟨c, hcin, hfc⟩ := mem_chunk_of_mem_sccChunksFns_lb (cert.fns_eq ▸ hf)
  obtain ⟨hdef, hspec⟩ :=
    linkChunks_fnSpec h ext₀ extSigs Γ₀ cert.chunks 0 hc hu hp.1 cert.callsCheck hndAll
      (fun g hg => hwf g (cert.fns_eq ▸ hg))
      (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
      hext hext_uniq hp.2.1 hexits c hcin f hfc
  rw [← cert.bound_eq_chunk hcin (List.mem_map_of_mem hfc)] at hspec
  exact ⟨hdef, hspec,
    arm64_codeImageRefinesHost baseAddr globals _ false lm hlow hsz, hu⟩

/-- General `loopAlign` variant of `linkedCertScc_assembled_sound` when `lm` has no `.p2align`
NOP insertions (`lm.insns.all (!·.isAlignNop) = true`). -/
public theorem linkedCertScc_assembled_sound_noAlignNop
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym}
    {nX maxBound : Nat} {extSigs : List SigEntry}
    (cert : LinkedCertScc armTarget L lt hcl mod ext₀ exits nX maxBound extSigs)
    (baseAddr : Int64) (globals : List String) (loopAlign : Bool) (lm : LoweredModule)
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) loopAlign =
      .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (hnoNop : lm.insns.all (!·.isAlignNop) = true)
    (Γ₀ : Env) (hnd_ext : (extSigs.map Prod.fst).Nodup)
    (hdisj_ext : ∀ nm ∈ mod.fns.map Fn.name, nm ∉ extSigs.map Prod.fst)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hext : ∀ p ∈ ext₀,
      armTarget.FnSpec (loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) loopAlign lm hlow hsz)
        p.1.1 (legalEnv lt (Env.restrict Γ₀ extSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    {f : Fn} (hf : f ∈ mod.fns) :
    let h := loweredHost baseAddr globals
      (cert.code ++ exits.map armTarget.frame.label) loopAlign lm hlow hsz
    armTarget.Defined h f.name ∧
    armTarget.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (cert.bound f.name) nX ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h := by
  intro h
  have hwfLm := lowerDirectives_wf globals _ loopAlign lm hlow
  have hspecLm := lowerDirectives_passes_spec globals _ loopAlign lm
    (loweredLayout baseAddr lm hwfLm) (loweredLayout_size_instr baseAddr lm hwfLm) hlow
  have hnoalign := hspecLm.2.2.2.2.2.2.2.2 hnoNop
  have hu : armTarget.LabelsUnique h :=
    lowerDirectives_labelsUnique baseAddr globals _ loopAlign lm hlow hsz
  have hc := code_infix_assembledProg baseAddr globals cert.code exits loopAlign lm hlow hsz
    hnoalign
  change (sccChunksCode cert.chunks).IsInfixAt (armTarget.mach.prog h) 0 at hc
  have hexits : ∀ g ∈ exits, armTarget.Defined h g := fun g hg =>
    exits_defined_of_assembledProg baseAddr globals cert.code exits loopAlign lm hlow hsz
      hnoalign hg
  have hp := checkLinkSccList_parts cert.linkCheck
  have hndFns := (List.nodup_append.mp hp.2.2.2.2.1).1
  have hndAll : ((sccChunksFns cert.chunks).map Fn.name ++ extSigs.map Prod.fst).Nodup :=
    List.nodup_append.mpr ⟨hndFns, hnd_ext,
      fun a ha b hb he => hdisj_ext a (cert.fns_eq ▸ ha) (he ▸ hb)⟩
  obtain ⟨c, hcin, hfc⟩ := mem_chunk_of_mem_sccChunksFns_lb (cert.fns_eq ▸ hf)
  obtain ⟨hdef, hspec⟩ :=
    linkChunks_fnSpec h ext₀ extSigs Γ₀ cert.chunks 0 hc hu hp.1 cert.callsCheck hndAll
      (fun g hg => hwf g (cert.fns_eq ▸ hg))
      (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
      hext hext_uniq hp.2.1 hexits c hcin f hfc
  rw [← cert.bound_eq_chunk hcin (List.mem_map_of_mem hfc)] at hspec
  exact ⟨hdef, hspec,
    arm64_codeImageRefinesHost baseAddr globals _ loopAlign lm hlow hsz, hu⟩

/-- Closed source-level `LinkedCertScc` composition (`ext₀ = []`, `extSigs = []`). -/
public theorem linkedCertScc_assembled_sound_src
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget L lt hcl mod [] exits nX maxBound [])
    (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64)
    (Γ₀ : Env) (hwf : ∀ f ∈ mod.fns, f.Wf)
    {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) :
    let h := loweredHost baseAddr globals
      (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
    armTarget.Defined h f.name ∧
    armTarget.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name f.as f.rs)
      (cert.bound f.name) nX ∧
    CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h := by
  intro h
  obtain ⟨hdef, hspec, href, hu⟩ :=
    linkedCertScc_assembled_sound cert baseAddr globals lm hlow hsz Γ₀ List.nodup_nil
      (fun _ _ hmem => by simp at hmem) hwf
      (fun _ hmem => nomatch hmem) (fun _ hmem => nomatch hmem) hf
  rw [has, hrs] at hspec
  exact ⟨hdef, hspec, href, hu⟩

end LeanQbe.T.Arm64.Asm
