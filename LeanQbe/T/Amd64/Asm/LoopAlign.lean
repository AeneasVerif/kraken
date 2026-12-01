module

public import Kraken.X64.WP
public import LeanQbe.T.Amd64.Base
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Asm.Lower
public import LeanQbe.T.Amd64.Asm.LayoutBridge
import Std.Data.HashMap

/-!
# Verified In-`Program` Loop-Alignment Pass & `Program.wp` Preservation (`LoopAlign`, Theorem D)

Replaces unverified text-level `.p2align 5,,12` directives outside the AST with an explicit,
verified in-`Program` pass inserting `.instr (.regular .W64 .W64 (.nop k))` (`1 ≤ k ≤ 12`, emitting
0 directives when already aligned so `Kraken.Layout.instrSize_pos` always holds) immediately
before backward-branch loop headers, together with:

1. Label-uniqueness and AST-invariant proofs (`definedLabels_insertLoopNopsWith`,
   `labelsNodupBy_insertLoopNopsWith`, `insertedNops_bounds`).
2. Constructive `Kraken.X64` weakest-precondition & `Eventually` preservation (`nopDir_fallsTo`,
   `nopDir_wp`, `nopDir_cons_wp`, `nopDir_label_cons_wp`, `Host.eventually_nop`,
   `Host.eventually_nop_label`, `x64Mach_nop_fallsTo`, `x64Mach_nop_run`,
   `SequentialWp.wp_insertLoopNopsWith`).
3. Composition with `LayoutBridge.assemble_layout_sound` (`loopAlign_assemble_layout_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Amd64

/-! ## 1. Explicit In-`Program` Alignment Pass (`1..12`B `.nop` Directives) -/

/-- Explicit `k`-byte NOP directive (`1 ≤ k ≤ 12`), matching `.p2align 5,,12` padding without
emitting zero-size `.nopalign` directives that would violate `Kraken.Layout.instrSize_pos`. -/
@[expose] public def nopDir (k : Nat) : _root_.Directive :=
  Kraken.Directive.instr (.regular .W64 .W64 (.nop k))

/-- Insert `nopDir k` immediately before `.label l` whenever `1 ≤ padOf l ∧ padOf l ≤ 15`
(emitting `0` directives when `padOf l = 0` or out of bounds). -/
@[expose] public def insertLoopNopsWith (padOf : Kraken.Label → Nat) :
    _root_.Program → _root_.Program
  | [] => []
  | .label l :: rest =>
    let k := padOf l
    if 1 ≤ k ∧ k ≤ 15 then
      nopDir k :: .label l :: insertLoopNopsWith padOf rest
    else
      .label l :: insertLoopNopsWith padOf rest
  | d :: rest => d :: insertLoopNopsWith padOf rest

/-- Extract `(loopHeader, nopPadLen)` entries from a `loopAlign = true` `LoweredModule`. -/
@[expose] public def extractLoopPadsAux (acc : Std.HashMap String Nat) :
    List _root_.Directive → List LoweredItem → Std.HashMap String Nat
  | .label l :: restD, .insn li :: restI =>
    if li.isAlignNop then
      extractLoopPadsAux (acc.insert l (encodeResolved li.resolved).length) restD restI
    else
      extractLoopPadsAux acc restD (.insn li :: restI)
  | .label _ :: restD, items => extractLoopPadsAux acc restD items
  | _ :: restD, _ :: restI => extractLoopPadsAux acc restD restI
  | _, _ => acc

/-- Compute the exact `.p2align 5,,12` pad lengths via `lowerDirectives [] prog true` and insert
explicit `nopDir k` (`1 ≤ k ≤ 12`) directives directly into `prog` (`0` directives when aligned). -/
@[expose] public def insertLoopNops (prog : _root_.Program) :
    Except String _root_.Program := do
  let lm ← lowerDirectives [] prog true
  let padMap := extractLoopPadsAux ∅ prog lm.items
  pure (insertLoopNopsWith (fun l => padMap.getD l 0) prog)

/-! ## 2. Label Preservation & Inserted NOP Bounds -/

public theorem insertLoopNops_eq_with {prog prog' : _root_.Program}
    (h : insertLoopNops prog = .ok prog') :
    ∃ padOf, prog' = insertLoopNopsWith padOf prog := by
  dsimp only [insertLoopNops, bind, Except.bind] at h
  cases hl : lowerDirectives [] prog true with
  | error _ => rw [hl] at h; cases h
  | ok lm =>
    rw [hl] at h
    dsimp only [pure, Except.pure] at h
    injection h with h'
    exact ⟨_, h'.symm⟩

public theorem definedLabels_insertLoopNopsWith (padOf : Kraken.Label → Nat)
    (prog : _root_.Program) :
    _root_.Program.definedLabels (insertLoopNopsWith padOf prog) =
      _root_.Program.definedLabels prog := by
  induction prog with
  | nil => rfl
  | cons d rest ih =>
    cases d with
    | label l =>
      dsimp only [insertLoopNopsWith]
      split
      · simp only [_root_.Program.definedLabels, List.filterMap_cons, nopDir]
        simpa [_root_.Program.definedLabels] using ih
      · simp only [_root_.Program.definedLabels, List.filterMap_cons]
        exact congrArg (l :: ·) ih
    | byteArray _ | word _ _ | instr _ =>
      dsimp only [insertLoopNopsWith]
      simp only [_root_.Program.definedLabels, List.filterMap_cons]
      exact ih

public theorem labelsNodupBy_insertLoopNopsWith (padOf : Kraken.Label → Nat)
    (prog : _root_.Program) :
    labelsNodupBy x64LabelOf? (insertLoopNopsWith padOf prog) =
      labelsNodupBy x64LabelOf? prog := by
  dsimp only [labelsNodupBy]
  have h1 : (insertLoopNopsWith padOf prog).filterMap x64LabelOf? =
      _root_.Program.definedLabels (insertLoopNopsWith padOf prog) := rfl
  have h2 : prog.filterMap x64LabelOf? = _root_.Program.definedLabels prog := rfl
  rw [h1, h2, definedLabels_insertLoopNopsWith]

public theorem labelsUnique_insertLoopNopsWith (padOf : Kraken.Label → Nat)
    {prog : _root_.Program} (hnd : (_root_.Program.definedLabels prog).Nodup)
    (layout : _root_.Layout)
    (hsmall : (layout.apply (insertLoopNopsWith padOf prog)).sizeBefore
      (insertLoopNopsWith padOf prog).length < 2 ^ 64) :
    @_root_.Host.LabelsUnique (mkX64Host (insertLoopNopsWith padOf prog) layout hsmall) :=
  @_root_.Host.labelsUnique_of_nodup (mkX64Host (insertLoopNopsWith padOf prog) layout hsmall) <| by
    change (_root_.Program.definedLabels (insertLoopNopsWith padOf prog)).Nodup
    rw [definedLabels_insertLoopNopsWith]
    exact hnd

public theorem insertedNops_bounds (padOf : Kraken.Label → Nat) (prog : _root_.Program) :
    ∀ d ∈ insertLoopNopsWith padOf prog,
      d ∈ prog ∨ ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ d = nopDir k := by
  induction prog with
  | nil => intro d hd; simp [insertLoopNopsWith] at hd
  | cons x rest ih =>
    intro d hd
    cases x with
    | label l =>
      dsimp only [insertLoopNopsWith] at hd
      split at hd
      · next hrng =>
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd'
        · exact Or.inr ⟨padOf l, hrng.1, hrng.2, rfl⟩
        · exact Or.inl List.mem_cons_self
        · rcases ih d hd' with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · simp only [List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact Or.inl List.mem_cons_self
        · rcases ih d hd' with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
    | byteArray _ | word _ _ | instr _ =>
      dsimp only [insertLoopNopsWith] at hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact Or.inl List.mem_cons_self
      · rcases ih d hd' with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-! ## 3. NOP `Directive.FallsTo`, `Program.wp`, `Eventually`, & `x64Mach` Preservation -/

public theorem nopDir_fallsTo (addr_sz op_sz : Width) (k : Nat) (s : MachineData) :
    Directive.FallsTo (Kraken.Directive.instr (.regular addr_sz op_sz (.nop k))) s
      (fun s' => s' = s) := by
  intro _ p next jmp P hnext
  simp only [Directive.interp, Instr.interp, Operation.interp]
  exact hnext s rfl

public theorem nopDir_wp [h : _root_.Host] (addr_sz op_sz : Width) (k : Nat)
    (E : Int64 → MachineData → Prop) (s : MachineData) :
    _root_.Program.wp [Kraken.Directive.instr (.regular addr_sz op_sz (.nop k))]
      (fun s' => s' = s) E s :=
  Directive.FallsTo.wp (nopDir_fallsTo addr_sz op_sz k s)

public theorem nopDir_cons_wp [h : _root_.Host] (addr_sz op_sz : Width) (k : Nat)
    {p : _root_.Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (hp : _root_.Program.wp p Q E s) :
    _root_.Program.wp (Kraken.Directive.instr (.regular addr_sz op_sz (.nop k)) :: p) Q E s :=
  Program.wp.cons (nopDir_wp addr_sz op_sz k E s) (fun _ hs => hs ▸ hp)

public theorem nopDir_label_cons_wp [h : _root_.Host] (addr_sz op_sz : Width) (k : Nat)
    (l : Kraken.Label) {p : _root_.Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (hp : _root_.Program.wp p Q E s) :
    _root_.Program.wp
      (Kraken.Directive.instr (.regular addr_sz op_sz (.nop k)) :: .label l :: p) Q E s :=
  nopDir_cons_wp addr_sz op_sz k (Program.wp_cons (Program.wp_label hp))

public theorem Host.eventually_nop [h : _root_.Host] {i : Nat} {k : Nat}
    {post : @_root_.Post MachineState} {s : MachineData}
    (hi : Host.prog[i]? = some (nopDir k))
    (hnext : Eventually (step1 Host.exe) post ⟨s, Host.addrOf (i + 1)⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf i⟩ := by
  refine Host.eventually_of_interp_cps hi ?_
  exact nopDir_fallsTo .W64 .W64 k s ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
    (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩) (fun a s' => .done ⟨s', a⟩) _
    (fun s' hs' => hs' ▸ hnext)

public theorem Host.eventually_nop_label [h : _root_.Host] {i : Nat} {k : Nat}
    {l : Kraken.Label} {post : @_root_.Post MachineState} {s : MachineData}
    (hi : Host.prog[i]? = some (nopDir k))
    (hl : Host.prog[i + 1]? = some (.label l))
    (hnext : Eventually (step1 Host.exe) post ⟨s, Host.addrOf (i + 2)⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf i⟩ :=
  Host.eventually_nop hi (Host.eventually_label hl hnext)

public theorem x64Mach_nop_fallsTo {h : _root_.Host} {k : Nat} (n : Nat)
    (reads : CondCode → FlagMask) (clob : FlagMask) (s : MachineData)
    (post : MachineState → Prop) :
    x64Mach.FallsTo reads h k [nopDir n] [] [] clob s (fun s' => s' = s) post := by
  intro hk hQ
  letI := h
  exact Host.eventually_nop (List.isInfixAt_singleton.mp hk)
    (hQ s rfl ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)

public theorem x64Mach_nop_run {h : _root_.Host} {k : Nat} {n : Nat}
    {s : MachineData} {post : MachineState → Prop}
    (hk : (x64Mach.prog h)[k]? = some (nopDir n))
    (hnext : x64Mach.Run h (k + 1) s post) :
    x64Mach.Run h k s post :=
  @Host.eventually_nop h k n post s hk hnext

/-- Compositional straightline weakest-precondition witness over a `Program`, decoupling
adjacent instruction/label steps so `insertLoopNopsWith` preserves `Program.wp`. -/
public inductive SequentialWp [h : _root_.Host] :
    _root_.Program → (MachineData → Prop) → (Int64 → MachineData → Prop) → MachineData → Prop
  | nil {Q E s} : Q s → SequentialWp [] Q E s
  | label {l rest Q E s} : SequentialWp rest Q E s → SequentialWp (.label l :: rest) Q E s
  | step {d rest Qd Q E s} :
      isNonLabelDir d = true →
      _root_.Program.wp [d] Qd E s →
      (∀ s', Qd s' → SequentialWp rest Q E s') →
      SequentialWp (d :: rest) Q E s

public theorem SequentialWp.to_wp [h : _root_.Host] {p : _root_.Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (hseq : SequentialWp p Q E s) : _root_.Program.wp p Q E s := by
  induction hseq with
  | nil hq => exact Program.wp_nil hq
  | label _ ih => exact Program.wp_cons (Program.wp_label ih)
  | step _ hd _ ih => exact Program.wp.cons hd ih

public theorem SequentialWp.insertLoopNopsWith [h : _root_.Host] (padOf : Kraken.Label → Nat)
    {p : _root_.Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (hseq : SequentialWp p Q E s) :
    SequentialWp (insertLoopNopsWith padOf p) Q E s := by
  induction hseq with
  | nil hq => exact .nil hq
  | @label l rest _ _ _ _ ih =>
    dsimp only [_root_.LeanQbe.T.Amd64.Asm.insertLoopNopsWith]
    split
    · exact .step rfl (nopDir_wp .W64 .W64 (padOf l) _ _) (fun _ hs => hs ▸ .label ih)
    · exact .label ih
  | @step d rest _ _ _ _ hnl hd _ ih =>
    cases d with
    | label _ => cases hnl
    | byteArray _ | word _ _ | instr _ =>
      dsimp only [_root_.LeanQbe.T.Amd64.Asm.insertLoopNopsWith]
      exact .step rfl hd ih

/-- **Theorem D (`Program.wp` preservation):** any `SequentialWp` proof over `p` transfers cleanly
to `insertLoopNopsWith padOf p` with the exact same postcondition `Q`, exit postcondition `E`, and
initial state `s`. -/
public theorem SequentialWp.wp_insertLoopNopsWith [h : _root_.Host] (padOf : Kraken.Label → Nat)
    {p : _root_.Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (hseq : SequentialWp p Q E s) :
    _root_.Program.wp (LeanQbe.T.Amd64.Asm.insertLoopNopsWith padOf p) Q E s :=
  (SequentialWp.insertLoopNopsWith padOf hseq).to_wp

/-- **Theorem B + D Composition:** explicit loop alignment followed by `assembleValidated`
produces a real variable-length `1..15`B `Kraken.Layout`, preserves unique labels, and satisfies
`CodeImageRefinesHost` for EVERY `baseAddr : Int64`. -/
public theorem loopAlign_assemble_layout_sound
    {prog progAligned : _root_.Program} {lm : LoweredModule}
    (halign : insertLoopNops prog = .ok progAligned)
    (hok : assembleValidated progAligned = .ok lm) (baseAddr : Int64) :
    let hwf := assembleValidated_wf hok
    let layout := lm.toLayout hwf progAligned baseAddr
    let exe := layout.apply progAligned
    let image := emitText lm
    _root_.Program.definedLabels progAligned = _root_.Program.definedLabels prog ∧
    (∀ i, i ≤ progAligned.length → exe.sizeBefore i = progByteOffset progAligned lm i) ∧
    exe.sizeBefore progAligned.length = lm.codeEnd ∧
    (∀ i, exe.addrOf i = baseAddr + Int64.ofNat (exe.sizeBefore i)) ∧
    (∃ hsz : exe.sizeBefore progAligned.length < 2 ^ 64,
      @_root_.Host.LabelsUnique (mkX64Host progAligned layout hsz)) ∧
    CodeImageRefinesHost M0DecodeRel progAligned layout image := by
  obtain ⟨padOf, rfl⟩ := insertLoopNops_eq_with halign
  exact ⟨definedLabels_insertLoopNopsWith padOf prog, assemble_layout_sound hok baseAddr⟩

end LeanQbe.T.Amd64.Asm
