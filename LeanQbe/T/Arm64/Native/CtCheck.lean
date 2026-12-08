module

public import LeanQbe.T.Arm64.Native.CtOpSound
public import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 Decidable Constant-Time Checker & `byteSem` Soundness (`Arm64.Native.CtCheck`)

Post-compilation translation validation of AArch64 machine programs (`<= std3`, `0` edits to
existing compiler passes):

1. `ctOpClean` / `ctDirClean` / `ctOpCleanProg`: extends `Arm64.Native.AbiClean` (`no x18 writes`)
   by rejecting variable-latency `SDIV`/`UDIV`, indirect `BLR`/`BR`, `.lit (.addr _)`, and
   non-label branch targets.
2. `checkWalk` / `checkFn` / `ctCheckProg` (+ untrusted `inferCtFnSpec` helper): decidable,
   kernel-fast (`t_kernel_rfl`) static taint validator over `CtEnv`.
3. `arm64_byteSem_constantTime_of_ctCheck` & `arm64_conforming_constantTime_of_ctCheck`: proves
   any two `byteSem` executions starting in low-equivalent / conforming states emit the **exact
   same hardware `LeakTrace`** (`tr₁ = tr₂`), even when `hostOf base` appends literal-pool
   `.byteArray` padding after `cert.code` (`code <+: h.prog`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Std Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Constant-Time Instruction Cleanliness (`ctOpClean`) -/

/-- Constant-time opcode cleanliness on every `Kraken.AArch64.Operation` constructor:
extends `opClean` by rejecting `SDIV`/`UDIV`, indirect `BLR`/`BR`, `.lit (.addr _)`, and
non-label branch/call targets. -/
@[expose] public def ctOpClean {w : RegWidth} (op : Operation w) : Bool :=
  opClean op &&
  match op with
  | .SDIV .. | .UDIV .. | .BLR .. | .BR .. => false
  | .LDR _ s | .LDRSW _ s =>
      match s with | .addr _ => true | .lit l => match l with | .addr _ => false | .pool _ => true
  | .B t | .B_cond _ t | .BL t | .CBZ _ t | .CBNZ _ t | .TBZ _ _ t | .TBNZ _ _ t =>
      (branchTargetLabel t).isSome
  | .LDP .. | .LDPSW .. | .LDRB .. | .LDRH .. | .LDURB .. | .LDURH .. | .LDRSB .. | .LDRSH ..
  | .STR .. | .STP .. | .STRB .. | .STRH .. | .ADD_e .. | .SUB_e .. | .AND_i .. | .ORR_i ..
  | .EOR_i .. | .LDURSW .. | .SMULH .. | .UMULH .. | .SMADDL .. | .UMADDL .. | .SMSUBL ..
  | .UMSUBL .. | .REV32 .. | .ADR .. | .ADRP .. | .LDUR .. | .LDURSB .. | .LDURSH ..
  | .ADD_s .. | .ADDS_e .. | .ADDS_s .. | .SUB_s .. | .SUBS_e .. | .SUBS_s .. | .ADC ..
  | .ADCS .. | .SBC .. | .SBCS .. | .MADD .. | .MSUB .. | .AND_s .. | .ANDS_i .. | .ANDS_s ..
  | .ORR_s .. | .ORN_s .. | .EOR_s .. | .EON_s .. | .BIC_s .. | .BICS_s .. | .BFM ..
  | .SBFM .. | .UBFM .. | .CLZ .. | .CLS .. | .RBIT .. | .REV .. | .REV16 .. | .EXTR ..
  | .MOVZ .. | .MOVK .. | .MOVN .. | .LSLV .. | .LSRV .. | .ASRV .. | .RORV .. | .CSEL ..
  | .CSINC .. | .CSINV .. | .CSNEG .. | .STUR .. | .STURB .. | .STURH .. | .CCMP_reg ..
  | .CCMP_imm .. | .CCMN_reg .. | .CCMN_imm .. | .RET .. | .NOP | .PRFM .. | .NEON .. => true

/-- Constant-time cleanliness for a single AArch64 Kraken directive. -/
@[expose] public def ctDirClean : Arm64Dir → Bool
  | .instr i => ctOpClean i.operation
  | .label _ => true
  | .byteArray _ | .word _ _ => false

/-- Decidable whole-program constant-time opcode cleanliness predicate. -/
@[expose] public def ctOpCleanProg (prog : List Arm64Dir) : Bool := prog.all ctDirClean

public theorem ctOpClean_implies_opClean {w : RegWidth} (op : Operation w)
    (h : ctOpClean op = true) : opClean op = true :=
  (Bool.and_eq_true _ _).mp h |>.1
#assert_std3 ctOpClean_implies_opClean

public theorem ctOpCleanProg_implies_abiClean (prog : List Arm64Dir)
    (h : ctOpCleanProg prog = true) : abiClean prog = true := by
  rw [abiClean_iff_forall]; intro d hd
  have hclean : ctDirClean d = true := (List.all_eq_true.mp h) d hd
  cases d with
  | label _ => rfl
  | byteArray _ | word _ _ => exact absurd hclean Bool.false_ne_true
  | instr i => exact ctOpClean_implies_opClean i.operation hclean
#assert_std3 ctOpCleanProg_implies_abiClean

/-! ## 2. Whole-Program Decidable Checker & Invariant Inference Helper -/

@[expose] public def isLabelDir (lbl : Kraken.Label) : Arm64Dir → Bool
  | .label l => l == lbl
  | _ => false

@[expose] public def findLabelIdx (prog : List Arm64Dir) (lbl : Kraken.Label) : Option Nat :=
  prog.findIdx? (isLabelDir lbl)

/-- Construct the post-`BL` `CtEnv` in the caller after `callee` returns (`SP` & caller stack
slots preserved; `X0..X30` and `NZCV` taken from `calPost`). -/
@[expose] public def postCallEnv (envBefore calPost : CtEnv) : CtEnv :=
  { gpr := calPost.gpr, sp := envBefore.sp, flags := calPost.flags, slots := envBefore.slots }

/-- Register subsumption at `BL` entry: `X30` is overwritten with `.retAddr` by `BL`; all other
`XReg`s and `flags` must subsume `calEntry`. -/
@[expose] public def leCallEntry (envBefore calEntry : CtEnv) : Bool :=
  allXRegs.all (fun r =>
    if r == .X30 then calEntry.gpr .X30 == .retAddr
    else Taint.le (envBefore.gpr r) (calEntry.gpr r) && (calEntry.gpr r).isFrameIndep) &&
  Taint.le envBefore.flags calEntry.flags

/-- Linear block-walking validator starting at directive index `k` of `prog`. -/
@[expose] public def checkWalk (scrSizes : List Nat) (fns : List CtFnSpec) (fn : CtFnSpec)
    (prog : List Arm64Dir) (k : Nat) (env : CtEnv) : Bool :=
  if _hk : k < prog.length then
    match prog[k] with
    | .byteArray _ | .word _ _ => false
    | .label lbl =>
      match fn.lookupInv lbl with
      | some invEnv => env.le invEnv
      | none => checkWalk scrSizes fns fn prog (k + 1) env
    | .instr ins =>
      match ctCheckInstr scrSizes fn.frameBound env ins with
      | none => false
      | some (.fall env') => checkWalk scrSizes fns fn prog (k + 1) env'
      | some (.jump tgt env') =>
        match fn.lookupInv tgt with | some invEnv => env'.le invEnv | none => false
      | some (.branch tgt envT envF) =>
        match fn.lookupInv tgt with
        | some invEnv => envT.le invEnv && checkWalk scrSizes fns fn prog (k + 1) envF
        | none => false
      | some (.call callee spOff envBefore) =>
        match fns.find? (fun f => f.name == callee) with
        | none => false
        | some calSpec =>
          decide (spOff.toInt ≤ 0) &&
          decide (calSpec.frameBound + (-spOff.toInt).toNat ≤ fn.frameBound) &&
          (envBefore.sp == .spRel spOff) &&
          envBefore.slots.all (fun p => decide (spOff.toInt ≤ p.1.toInt)) &&
          leCallEntry envBefore calSpec.entryEnv &&
          allXRegs.all (fun r => (calSpec.postEnv.gpr r).isFrameIndep) &&
          (calSpec.entryEnv.sp == .spRel 0) &&
          (calSpec.entryEnv.slots == []) &&
          checkWalk scrSizes fns fn prog (k + 1) (postCallEnv envBefore calSpec.postEnv)
      | some (.ret envAtRet) => envAtRet.leRegsOnly fn.postEnv
  else false
termination_by prog.length - k
decreasing_by all_goals omega

/-- Validate a single function specification `fn` against `prog`. -/
@[expose] public def checkFn (scrSizes : List Nat) (fns : List CtFnSpec)
    (prog : List Arm64Dir) (fn : CtFnSpec) : Bool :=
  decide (fn.frameBound ≤ maxNativeStack) &&
  ((fn.name, fn.entryEnv) :: fn.inv).all fun (lbl, startEnv) =>
    match findLabelIdx prog lbl with
    | some k =>
      startEnv.slots.all (fun p => CtEnv.slotInFrame fn.frameBound p.1) &&
      checkWalk scrSizes fns fn prog (k + 1) startEnv
    | none => false

/-- Decidable whole-program constant-time validator (`O(|prog|)`, `t_kernel_rfl`-checkable). -/
@[expose] public def ctCheckProg (scrSizes : List Nat) (fns : List CtFnSpec)
    (prog : List Arm64Dir) : Bool :=
  ctOpCleanProg prog && fns.all (checkFn scrSizes fns prog)

/-- Least upper bound of two `CtEnv`s (untrusted helper for `inferCtFnSpec`). -/
@[expose] public def CtEnv.join (a b : CtEnv) : CtEnv :=
  { gpr := fun r => Taint.join (a.gpr r) (b.gpr r)
    sp := Taint.join a.sp b.sp
    flags := Taint.join a.flags b.flags
    slots := a.slots.filterMap fun (off, tA) =>
      let t := Taint.join tA (b.lookupSlot off)
      if t.isPub then some (off, t) else none }

@[expose] public def mergeLabelEnv (inv : List (Kraken.Label × CtEnv)) (lbl : Kraken.Label)
    (e : CtEnv) : List (Kraken.Label × CtEnv) :=
  match inv with
  | [] => [(lbl, e)]
  | (l, old) :: rest =>
    if l == lbl then (l, CtEnv.join old e) :: rest
    else (l, old) :: mergeLabelEnv rest lbl e

@[expose] public def inferWalkAux (scrSizes : List Nat) (fns : List CtFnSpec) (frameBound : Nat)
    (prog : List Arm64Dir) :
    Nat → Nat → CtEnv → List (Kraken.Label × CtEnv) → List (Kraken.Label × CtEnv)
  | 0, _, _, inv => inv
  | fuel + 1, k, env, inv =>
    match prog[k]? with
    | none | some (.byteArray _) | some (.word _ _) => inv
    | some (.label lbl) =>
      if inv.any (fun p => p.1 == lbl) then mergeLabelEnv inv lbl env
      else inferWalkAux scrSizes fns frameBound prog fuel (k + 1) env inv
    | some (.instr ins) =>
      match ctCheckInstr scrSizes frameBound env ins with
      | none | some (.ret _) => inv
      | some (.fall env') => inferWalkAux scrSizes fns frameBound prog fuel (k + 1) env' inv
      | some (.jump tgt env') => mergeLabelEnv inv tgt env'
      | some (.branch tgt envT envF) =>
        let inv' := mergeLabelEnv inv tgt envT
        inferWalkAux scrSizes fns frameBound prog fuel (k + 1) envF inv'
      | some (.call callee _ envBefore) =>
        match fns.find? (fun f => f.name == callee) with
        | none => inv
        | some calSpec =>
          inferWalkAux scrSizes fns frameBound prog fuel (k + 1)
            (postCallEnv envBefore calSpec.postEnv) inv

/-- Untrusted multi-pass forward abstract-interpretation helper producing a `CtFnSpec` with
join/loop label invariants inferred automatically (validated in kernel by `ctCheckProg`). -/
@[expose] public def inferCtFnSpec (scrSizes : List Nat) (callees : List CtFnSpec)
    (prog : List Arm64Dir) (name : Kraken.Label) (entryEnv postEnv : CtEnv)
    (frameBound : Nat := 256) (passes : Nat := 4) : CtFnSpec :=
  let stepPass (inv : List (Kraken.Label × CtEnv)) : List (Kraken.Label × CtEnv) :=
    ((name, entryEnv) :: inv).foldl (fun acc (lbl, startEnv) =>
      match findLabelIdx prog lbl with
      | some k => inferWalkAux scrSizes callees frameBound prog prog.length (k + 1) startEnv acc
      | none => acc) inv
  let inv := (List.range passes).foldl (fun acc _ => stepPass acc) []
  { name, entryEnv, postEnv, frameBound, inv }

/-! ## 3. Whole-Program Multi-Step Constant-Time Soundness -/

private inductive ByteStepsCTN (img : CodeImage) (baseAddr ra : Int64) :
    Nat → MachineState → LeakTrace → MachineState → Prop where
  | refl {st : MachineState} (hpc : st.pc = ra) : ByteStepsCTN img baseAddr ra 0 st [] st
  | step {n : Nat} {st st₁ st₂ : MachineState} {tr₁ tr₂ : LeakTrace}
      (hne : st.pc ≠ ra) (hstep : byteStepCT img baseAddr st tr₁ st₁)
      (hrest : ByteStepsCTN img baseAddr ra n st₁ tr₂ st₂) :
      ByteStepsCTN img baseAddr ra (n + 1) st (tr₁ ++ tr₂) st₂

private theorem byteStepsCT_to_N {img : CodeImage} {baseAddr ra : Int64}
    {st st' : MachineState} {tr : LeakTrace} (h : ByteStepsCT img baseAddr ra st tr st') :
    ∃ n, ByteStepsCTN img baseAddr ra n st tr st' := by
  induction h with
  | refl hpc => exact ⟨0, .refl hpc⟩
  | step hne hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hne hs hn⟩

private theorem prefix_getElem? {α : Type} {xs ys : List α} (h : xs <+: ys) {k : Nat} {x : α}
    (hk : xs[k]? = some x) : ys[k]? = some x := by
  rcases h with ⟨t, rfl⟩
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp hk).1
  rwa [List.getElem?_append_left hlt]

private theorem host_addrOf_ne_ra_of_instr {img : CodeImage} {baseAddr ra : Int64}
    {h : _root_.Host} (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hra : RaOutsideImage baseAddr img.text.size ra) {k : Nat} {ins : _root_.Instr}
    (hpk : h.prog[k]? = some (.instr ins)) : @Host.addrOf h k ≠ ra := by
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases hload.refines_prog with ⟨_, _, _, href⟩
  have hprogLen : (Kraken.Executable.program (@Host.exe h)).length = h.prog.length := by
    simp [Host.exe, Kraken.Layout.apply]
  have htotSize : Kraken.Executable.sizeBefore (@Host.exe h) h.prog.length = img.text.size :=
    href.1.symm
  have hrefK := href.2.2 k hklt; simp only [hdk] at hrefK
  have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
    unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
  have hsz4 : h.layout.size k = 4 := hszEq.trans (hrefK.2.2 []).1
  have hcProg : (Kraken.Executable.program (@Host.exe h))[k]? =
      some { directive := .instr ins, size := 4 } := by
    have hhk := @Host.exe_getElem? h k; rw [hpk] at hhk; simpa [hsz4] using hhk
  have hnoff := Kraken.Executable.sizeBefore_succ (@Host.exe h) hcProg
  have hleTot : Kraken.Executable.sizeBefore (@Host.exe h) (k + 1) ≤ img.text.size := by
    rw [← htotSize, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total _ (k + 1)
  have hfit := hload.fits_addr
  have haddr : @Host.addrOf h k =
      baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k) := by
    change Kraken.Executable.startAddr (@Host.exe h) + _ = _
    have hs : Kraken.Executable.startAddr (@Host.exe h) = baseAddr := hload.layout_start
    rw [hs]
  intro heq; have hnat := congrArg (fun x : Int64 => x.toUInt64.toNat) (haddr.symm.trans heq)
  have hadd :
      (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore (@Host.exe h) k)).toUInt64.toNat =
        baseAddr.toUInt64.toNat + Kraken.Executable.sizeBefore (@Host.exe h) k := by
    change (baseAddr + Int64.ofNat _).toBitVec.toNat = _
    simp only [Int64.toBitVec_add, BitVec.toNat_add, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    have : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl; omega
  rw [hadd] at hnat; rcases hra with hlt | hgt <;> omega

private theorem host_addrOf_succ_label {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    {k : Nat} {lbl : Kraken.Label}
    (_hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hpk : h.prog[k]? = some (.label lbl)) : @Host.addrOf h (k + 1) = @Host.addrOf h k := by
  have hsz0 : h.layout.size k = 0 := by unfold Kraken.Layout.size; rw [hpk]
  have hcProg : (Kraken.Executable.program (@Host.exe h))[k]? =
      some { directive := .label lbl, size := 0 } := by
    have := @Host.exe_getElem? h k; rw [hpk] at this; simpa [hsz0] using this
  rw [Host.addrOf, Kraken.Executable.addrOf_succ (@Host.exe h) hcProg]
  exact int64_add_ofNat_zero _

private theorem host_addrOf_succ_instr {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    {k : Nat} {ins : _root_.Instr}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hpk : h.prog[k]? = some (.instr ins)) :
    @Host.addrOf h (k + 1) = @Host.addrOf h k + Int64.ofNat 4 := by
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases hload.refines_prog with ⟨_, _, _, href⟩
  have hrefK := href.2.2 k hklt; simp only [hdk] at hrefK
  have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
    unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
  have hsz4 : h.layout.size k = 4 := hszEq.trans (hrefK.2.2 []).1
  have hcProg : (Kraken.Executable.program (@Host.exe h))[k]? =
      some { directive := .instr ins, size := 4 } := by
    have := @Host.exe_getElem? h k; rw [hpk] at this; simpa [hsz4] using this
  exact Kraken.Executable.addrOf_succ (@Host.exe h) hcProg

private theorem findLabelIdx_getElem? {prog : List Arm64Dir} {lbl : Kraken.Label} {j : Nat}
    (hf : findLabelIdx prog lbl = some j) : prog[j]? = some (.label lbl) := by
  unfold findLabelIdx at hf
  have ⟨hlt, hpred, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
  rw [List.getElem?_eq_getElem hlt]
  cases hd : prog[j] with
  | label l =>
    rw [hd] at hpred; dsimp only [isLabelDir] at hpred; rw [beq_iff_eq] at hpred; subst hpred; rfl
  | instr _ | byteArray _ | word _ _ => rw [hd] at hpred; cases hpred

private theorem nonSpLowEq_weaken_same {sp₀ : BitVec 64} {scrBases : List (BitVec 64)}
    {curRa : Int64} {e₁ e₂ : CtEnv} {d₁ d₂ : MachineData}
    (hle : e₁.leRegsOnly e₂ = true) (h : NonSpLowEq sp₀ scrBases curRa e₁ d₁ d₂) :
    NonSpLowEq sp₀ scrBases curRa e₂ d₁ d₂ := by
  unfold CtEnv.leRegsOnly at hle; simp only [Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨hgpr, hfl⟩ := hle
  exact ⟨h.1, fun r => (h.2.1 r).mono (hgpr r (mem_allXRegs r)),
    fun hp => h.2.2 (Taint.isPub_of_le hfl hp)⟩

/-- Core multi-step constant-time lockstep theorem for AArch64 `ctCheckProg` across loops,
branches, and nested `BL` calls (strong induction on `(len, code.length - k)`). -/
private theorem ctCheckWalk_sound {img : CodeImage} {baseAddr topRa : Int64} {h : _root_.Host}
    {code : List Arm64Dir} {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec}
    {spTop : BitVec 64}
    (hpref : code <+: h.prog)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : noLitAddrProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size topRa)
    (hdisjScr : StackScrDisjoint spTop scrBufs)
    (hct : ctCheckProg (scrBufs.map (fun b => b.2.length)) fns code = true) :
    ∀ (len : Nat) (rem : Nat) (fn : CtFnSpec) (k : Nat) (env : CtEnv)
      (sp₀ : BitVec 64) (depthOff : Int) (curRa : Int64)
      (st₁ st₂ st₁' st₂' : MachineState) (tr₁ tr₂ : LeakTrace),
      code.length - k = rem → fn ∈ fns →
      checkWalk (scrBufs.map (fun b => b.2.length)) fns fn code k env = true →
      st₁.pc = @Host.addrOf h k → st₂.pc = @Host.addrOf h k →
      sp₀ = spTop + BitVec.ofInt 64 depthOff →
      (-(maxNativeStack : Int) + (fn.frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0) →
      (∀ q ∈ env.slots, CtEnv.slotInFrame fn.frameBound q.1 = true) →
      CtLowEq sp₀ (scrBufs.map Prod.fst) curRa env st₁.data st₂.data →
      ByteStepsCTN img baseAddr topRa len st₁ tr₁ st₁' →
      ByteStepsCT img baseAddr topRa st₂ tr₂ st₂' →
      ∃ (m : Nat) (trPre trSuf₁ trSuf₂ : LeakTrace) (mid₁ mid₂ : MachineState),
        m < len ∧ tr₁ = trPre ++ trSuf₁ ∧ tr₂ = trPre ++ trSuf₂ ∧
        mid₁.pc = curRa ∧ mid₂.pc = curRa ∧
        mid₁.data.regs.SP.toBitVec = sp₀ ∧ mid₂.data.regs.SP.toBitVec = sp₀ ∧
        NonSpLowEq sp₀ (scrBufs.map Prod.fst) curRa fn.postEnv mid₁.data mid₂.data ∧
        CallerStackPres spTop depthOff st₁.data.dmem st₂.data.dmem mid₁.data.dmem mid₂.data.dmem ∧
        ByteStepsCTN img baseAddr topRa m mid₁ trSuf₁ st₁' ∧
        ByteStepsCT img baseAddr topRa mid₂ trSuf₂ st₂' := by
  letI : _root_.Host := h
  have hfnsOk : ∀ f ∈ fns, checkFn (scrBufs.map (fun b => b.2.length)) fns code f = true := by
    unfold ctCheckProg at hct; simp only [Bool.and_eq_true, List.all_eq_true] at hct; exact hct.2
  have hInvOk : ∀ (f : CtFnSpec) (lbl : Kraken.Label) (invEnv : CtEnv),
      f ∈ fns → f.lookupInv lbl = some invEnv →
      ∃ j, code[j]? = some (.label lbl) ∧
        (∀ p ∈ invEnv.slots, CtEnv.slotInFrame f.frameBound p.1 = true) ∧
        checkWalk (scrBufs.map (fun b => b.2.length)) fns f code (j + 1) invEnv = true := by
    intro f lbl invEnv hf hlu
    have hcf := hfnsOk f hf; unfold checkFn at hcf
    simp only [Bool.and_eq_true, List.all_eq_true] at hcf
    unfold CtFnSpec.lookupInv at hlu
    cases hfd : f.inv.find? (fun p => p.1 == lbl) with
    | none => rw [hfd] at hlu; cases hlu
    | some p =>
      rw [hfd] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu
      have hpeq :=
        beq_iff_eq.mp (List.find?_some (p := fun q : Kraken.Label × CtEnv => q.1 == lbl) hfd)
      have hchk := hcf.2 p (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfd))
      rw [hpeq, hlu] at hchk
      cases hidx : findLabelIdx code lbl with
      | none => rw [hidx] at hchk; cases hchk
      | some j =>
        rw [hidx] at hchk; simp only [Bool.and_eq_true, List.all_eq_true] at hchk
        exact ⟨j, findLabelIdx_getElem? hidx, hchk.1, hchk.2⟩
  intro len
  induction len using Nat.strongRecOn with
  | ind len ihLen =>
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ihRem =>
      intro fn k env sp₀ depthOff curRa st₁ st₂ st₁' st₂' tr₁ tr₂
        hrem hfnMem hwalk hpc₁ hpc₂ hspEq hdepth hslotsIn hlow hsteps₁ hsteps₂
      rw [checkWalk.eq_def] at hwalk
      by_cases hklt : k < code.length
      · simp only [hklt, ↓reduceDIte] at hwalk
        cases hdk : code[k] with
        | byteArray _ | word _ _ => rw [hdk] at hwalk; cases hwalk
        | label lbl =>
          rw [hdk] at hwalk; dsimp only at hwalk
          have hpk : code[k]? = some (.label lbl) := by rw [List.getElem?_eq_getElem hklt, hdk]
          have hpkH : h.prog[k]? = some (.label lbl) := prefix_getElem? hpref hpk
          have haddrSucc := host_addrOf_succ_label hload hpkH
          cases hlu : fn.lookupInv lbl with
          | none =>
            rw [hlu] at hwalk
            exact ihRem (code.length - (k + 1)) (by omega) fn (k + 1) env sp₀ depthOff curRa
              st₁ st₂ st₁' st₂' tr₁ tr₂ rfl hfnMem hwalk (hpc₁.trans haddrSucc.symm)
              (hpc₂.trans haddrSucc.symm) hspEq hdepth hslotsIn hlow hsteps₁ hsteps₂
          | some invEnv =>
            rw [hlu] at hwalk
            obtain ⟨j, hpj, hinvSlots, hinvWalk⟩ := hInvOk fn lbl invEnv hfnMem hlu
            have hjk : j = k := hload.labels_unique j k lbl (prefix_getElem? hpref hpj) hpkH
            subst hjk
            exact ihRem (code.length - (j + 1)) (by omega) fn (j + 1) invEnv sp₀ depthOff curRa
              st₁ st₂ st₁' st₂' tr₁ tr₂ rfl hfnMem hinvWalk (hpc₁.trans haddrSucc.symm)
              (hpc₂.trans haddrSucc.symm) hspEq hdepth hinvSlots (ctLowEq_mono hwalk hlow)
              hsteps₁ hsteps₂
        | instr ins =>
          rw [hdk] at hwalk; dsimp only at hwalk
          have hpk : code[k]? = some (.instr ins) := by rw [List.getElem?_eq_getElem hklt, hdk]
          have hpkH : h.prog[k]? = some (.instr ins) := prefix_getElem? hpref hpk
          have hneRa : @Host.addrOf h k ≠ topRa := host_addrOf_ne_ra_of_instr hload hraOut hpkH
          cases hsteps₁ with
          | refl hpcEq => exact absurd (hpc₁.symm.trans hpcEq) hneRa
          | @step len' _ st₁Mid _ tr1a tr1b _ hstep1 hrest1 =>
            cases hsteps₂ with
            | refl hpcEq => exact absurd (hpc₂.symm.trans hpcEq) hneRa
            | @step _ st₂Mid _ tr2a tr2b _ hstep2 hrest2 =>
              have halign := baseAlign_of_byteStepCT_at_instr hload hpkH hpc₁ hstep1
              unfold byteStepCT at hstep1 hstep2
              rw [stepB_eq_instr_interp_of_loaded hload hsz halign hno hpkH hpc₁] at hstep1
              rw [stepB_eq_instr_interp_of_loaded hload hsz halign hno hpkH hpc₂] at hstep2
              have hpcEq12 : st₁.pc = st₂.pc := hpc₁.trans hpc₂.symm
              rw [← hpcEq12] at hstep2
              cases hci :
                  ctCheckInstr (scrBufs.map (fun b => b.2.length)) fn.frameBound env ins with
              | none => rw [hci] at hwalk; cases hwalk
              | some res =>
                rw [hci] at hwalk
                have hlblEq : (_root_.Executable.labels (@Host.exe h) : Labels) =
                  (inferInstance : Labels) := rfl
                obtain ⟨htrEq, hpost⟩ := ctCheckInstr_sound hspEq hdepth hdisjScr hslotsIn hlow hci
                  ⟨st₁.pc, st₁.pc + Int64.ofNat 4⟩ hstep1 hstep2
                subst htrEq
                have hnextPc : st₁.pc + Int64.ofNat 4 = @Host.addrOf h (k + 1) := by
                  rw [hpc₁, host_addrOf_succ_instr hload hpkH]
                cases res with
                | fall env' =>
                  rcases hpost with ⟨hp1, hp2, hlow', hsin', hpres⟩
                  obtain ⟨m, trPre, trS1, trS2, m1, m2, hmlt, rfl, rfl, hm1p, hm2p, hm1sp, hm2sp,
                    hmnr, hmpres, hmr1, hmr2⟩ :=
                    ihLen len' (by omega) (code.length - (k + 1)) fn (k + 1) env' sp₀ depthOff
                      curRa st₁Mid st₂Mid st₁' st₂' tr1b tr2b rfl hfnMem hwalk
                      (hp1.trans hnextPc) (hp2.trans hnextPc) hspEq hdepth hsin' hlow'
                      hrest1 hrest2
                  exact ⟨m, tr1a ++ trPre, trS1, trS2, m1, m2, by omega,
                    by simp [List.append_assoc], by simp [List.append_assoc],
                    hm1p, hm2p, hm1sp, hm2sp, hmnr,
                    callerStackPres_trans hpres hmpres, hmr1, hmr2⟩
                | jump tgt env' =>
                  dsimp only at hwalk
                  cases hlu : fn.lookupInv tgt with
                  | none => rw [hlu] at hwalk; cases hwalk
                  | some invEnv =>
                    rw [hlu] at hwalk
                    obtain ⟨j, hpj, hinvSlots, hinvWalk⟩ := hInvOk fn tgt invEnv hfnMem hlu
                    have hpjH := prefix_getElem? hpref hpj
                    rcases hpost with ⟨hp1, hp2, hlow', _, hpres⟩
                    have htgtPc : (@Labels.label (_root_.Executable.labels (@Host.exe h)) tgt) =
                        @Host.addrOf h (j + 1) := by
                      rw [hlblEq,
                        @Host.label_eq_addrOf_of_unique h hload.labels_unique tgt j hpjH,
                        host_addrOf_succ_label hload hpjH]
                    obtain ⟨m, trPre, trS1, trS2, m1, m2, hmlt, rfl, rfl, hm1p, hm2p, hm1sp, hm2sp,
                      hmnr, hmpres, hmr1, hmr2⟩ :=
                      ihLen len' (by omega) (code.length - (j + 1)) fn (j + 1) invEnv sp₀ depthOff
                        curRa st₁Mid st₂Mid st₁' st₂' tr1b tr2b rfl hfnMem hinvWalk
                        (hp1.trans htgtPc) (hp2.trans htgtPc) hspEq hdepth hinvSlots
                        (ctLowEq_mono hwalk hlow') hrest1 hrest2
                    exact ⟨m, tr1a ++ trPre, trS1, trS2, m1, m2, by omega,
                      by simp [List.append_assoc], by simp [List.append_assoc], hm1p, hm2p, hm1sp,
                      hm2sp, hmnr, callerStackPres_trans hpres hmpres, hmr1, hmr2⟩
                | branch tgt envT envF =>
                  dsimp only at hwalk
                  cases hlu : fn.lookupInv tgt with
                  | none => rw [hlu] at hwalk; cases hwalk
                  | some invEnv =>
                    rw [hlu] at hwalk; simp only [Bool.and_eq_true] at hwalk
                    obtain ⟨hleT, hwalkF⟩ := hwalk
                    rcases hpost with ⟨⟨hp1, hp2, hlowT, _⟩ | ⟨hp1, hp2, hlowF, hsinF⟩, hpres⟩
                    · obtain ⟨j, hpj, hinvSlots, hinvWalk⟩ := hInvOk fn tgt invEnv hfnMem hlu
                      have hpjH := prefix_getElem? hpref hpj
                      have htgtPc : (@Labels.label (_root_.Executable.labels (@Host.exe h)) tgt) =
                          @Host.addrOf h (j + 1) := by
                        rw [hlblEq,
                          @Host.label_eq_addrOf_of_unique h hload.labels_unique tgt j hpjH,
                          host_addrOf_succ_label hload hpjH]
                      obtain ⟨m, trPre, trS1, trS2, m1, m2, hmlt, rfl, rfl, hm1p, hm2p, hm1sp,
                        hm2sp, hmnr, hmpres, hmr1, hmr2⟩ :=
                        ihLen len' (by omega) (code.length - (j + 1)) fn (j + 1) invEnv sp₀
                          depthOff curRa st₁Mid st₂Mid st₁' st₂' tr1b tr2b rfl hfnMem hinvWalk
                          (hp1.trans htgtPc) (hp2.trans htgtPc) hspEq hdepth hinvSlots
                          (ctLowEq_mono hleT hlowT) hrest1 hrest2
                      exact ⟨m, tr1a ++ trPre, trS1, trS2, m1, m2, by omega,
                        by simp [List.append_assoc], by simp [List.append_assoc], hm1p, hm2p, hm1sp,
                        hm2sp, hmnr, callerStackPres_trans hpres hmpres, hmr1, hmr2⟩
                    · obtain ⟨m, trPre, trS1, trS2, m1, m2, hmlt, rfl, rfl, hm1p, hm2p, hm1sp,
                        hm2sp, hmnr, hmpres, hmr1, hmr2⟩ :=
                        ihLen len' (by omega) (code.length - (k + 1)) fn (k + 1) envF sp₀
                          depthOff curRa st₁Mid st₂Mid st₁' st₂' tr1b tr2b rfl hfnMem hwalkF
                          (hp1.trans hnextPc) (hp2.trans hnextPc) hspEq hdepth hsinF hlowF
                          hrest1 hrest2
                      exact ⟨m, tr1a ++ trPre, trS1, trS2, m1, m2, by omega,
                        by simp [List.append_assoc], by simp [List.append_assoc], hm1p, hm2p, hm1sp,
                        hm2sp, hmnr, callerStackPres_trans hpres hmpres, hmr1, hmr2⟩
                | ret envAtRet =>
                  rcases hpost with ⟨rfl, hp1, hp2, hsp1, hsp2, hnr, hdm1, hdm2⟩
                  exact ⟨len', tr1a, tr1b, tr2b, st₁Mid, st₂Mid, by omega, rfl, rfl, hp1, hp2,
                    hsp1, hsp2, nonSpLowEq_weaken_same hwalk hnr,
                    by rw [hdm1, hdm2]; exact CallerStackPres.refl _ _ _ _, hrest1, hrest2⟩
                | call callee spOff envBefore =>
                  dsimp only at hwalk
                  cases hfd : fns.find? (fun f => f.name == callee) with
                  | none => rw [hfd] at hwalk; cases hwalk
                  | some calSpec =>
                    rw [hfd] at hwalk
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                      List.all_eq_true] at hwalk
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hspLe, hfbLe⟩, hspBef⟩, hslotGe⟩, hleCall⟩, hPostIndep⟩,
                      hcalSp⟩, hcalSlots⟩, hwalkCont⟩ := hwalk
                    rcases hpost with ⟨hEnvEq, hp1, hp2, hsp1, hsp2, hlr1, hlr2, hgprCall,
                      hflCall, hdm1, hdm2⟩
                    cases hEnvEq.symm
                    have hcalMem : calSpec ∈ fns := List.mem_of_find?_eq_some hfd
                    have hcalName : calSpec.name = callee := beq_iff_eq.mp
                      (List.find?_some (p := fun f : CtFnSpec => f.name == callee) hfd)
                    have hcfCal := hfnsOk calSpec hcalMem; unfold checkFn at hcfCal
                    simp only [Bool.and_eq_true, List.all_eq_true] at hcfCal
                    have hcalEntryChk :=
                      hcfCal.2 (calSpec.name, calSpec.entryEnv) List.mem_cons_self
                    cases hidx : findLabelIdx code calSpec.name with
                    | none => rw [hidx] at hcalEntryChk; cases hcalEntryChk
                    | some j =>
                      rw [hidx] at hcalEntryChk
                      simp only [Bool.and_eq_true, List.all_eq_true] at hcalEntryChk
                      have hpjH : h.prog[j]? = some (.label calSpec.name) :=
                        prefix_getElem? hpref (findLabelIdx_getElem? hidx)
                      have hcalPc :
                          (@Labels.label (_root_.Executable.labels (@Host.exe h)) callee) =
                          @Host.addrOf h (j + 1) := by
                        rw [← hcalName, hlblEq,
                          @Host.label_eq_addrOf_of_unique h hload.labels_unique _ j hpjH,
                          host_addrOf_succ_label hload hpjH]
                      let calSp₀ := sp₀ + spOff.toBitVec
                      let calDepth := depthOff + spOff.toInt
                      let calRa := st₁.pc + Int64.ofNat 4
                      have hcalSpEq : calSp₀ = spTop + BitVec.ofInt 64 calDepth := by
                        dsimp only [calSp₀, calDepth]; rw [hspEq, BitVec.add_assoc]
                        congr 1; rw [int64_toBitVec_eq_ofInt, BitVec.ofInt_add]
                      unfold leCallEntry at hleCall
                      simp only [Bool.and_eq_true, List.all_eq_true] at hleCall
                      obtain ⟨hleGpr, hleFl⟩ := hleCall
                      have hcalLow : CtLowEq calSp₀ (scrBufs.map Prod.fst) calRa calSpec.entryEnv
                          st₁Mid.data st₂Mid.data := by
                        refine ⟨fun r => ?_, ?_, fun hp => hflCall ?_,
                          by rw [hdm1, hdm2]; exact hlow.2.2.2.1, fun off hp => ?_⟩
                        · have hr := hleGpr r (mem_allXRegs r)
                          by_cases h30 : r = .X30
                          · subst h30
                            simp only [xreg_beq_self, ↓reduceIte, beq_iff_eq] at hr
                            rw [hr]; exact ⟨hlr1, hlr2⟩
                          · simp only [xreg_beq_false h30, Bool.false_eq_true, ↓reduceIte,
                              Bool.and_eq_true] at hr
                            exact ((hgprCall r h30).mono hr.1).frameIndep hr.2
                        · rw [hcalSp]
                          simp [TaintVal, hsp1, hsp2, calSp₀]
                        · exact Taint.isPub_of_le hleFl hp
                        · unfold CtEnv.lookupSlot at hp; rw [hcalSlots] at hp; cases hp
                      obtain ⟨m1, trCal, tr1c, tr2c, ret₁, ret₂, hm1lt, rfl, rfl, hretPc1, hretPc2,
                        hretSp1, hretSp2, hretNr, hretPres, hrest1c, hrest2c⟩ :=
                        ihLen len' (by omega) (code.length - (j + 1)) calSpec (j + 1)
                          calSpec.entryEnv calSp₀ calDepth calRa st₁Mid st₂Mid st₁' st₂' tr1b tr2b
                          rfl hcalMem hcalEntryChk.2 (hp1.trans hcalPc) (hp2.trans hcalPc) hcalSpEq
                          (by omega) hcalEntryChk.1 hcalLow hrest1 hrest2
                      have hpostLow : CtLowEq sp₀ (scrBufs.map Prod.fst) curRa
                          (postCallEnv env calSpec.postEnv) ret₁.data ret₂.data := by
                        refine ⟨fun r => (hretNr.2.1 r).frameIndep (hPostIndep r (mem_allXRegs r)),
                          ?_, hretNr.2.2, hretNr.1, fun sOff hp => ?_⟩
                        · unfold postCallEnv; dsimp only; rw [hspBef]
                          exact ⟨hretSp1, hretSp2⟩
                        · have hmemSlot : ∃ q ∈ env.slots, q.1 = sOff := by
                            unfold CtEnv.lookupSlot postCallEnv at hp; dsimp only at hp
                            cases hf : env.slots.find? (fun p => p.1 == sOff) with
                            | none => rw [hf] at hp; cases hp
                            | some q => exact ⟨q, List.mem_of_find?_eq_some hf, beq_iff_eq.mp
                                (List.find?_some (p := fun z : Int64 × Taint => z.1 == sOff) hf)⟩
                          obtain ⟨q, hqMem, hqEq⟩ := hmemSlot
                          have hgeSp : spOff.toInt ≤ sOff.toInt := hqEq ▸ hslotGe q hqMem
                          have hsin := hslotsIn q hqMem; rw [hqEq] at hsin
                          simp only [CtEnv.slotInFrame, decide_eq_true_eq] at hsin
                          obtain ⟨j1, j2, hj1, hj2, htv⟩ := hlow.2.2.2.2 sOff hp
                          rw [loadInt_eq_of_callerStackPres (topHi := 0) hspEq hdepth.2
                            (dLo := calDepth) (by omega) hsin.2
                            (fun k a ha1 ha2 hk => (hretPres k a ha1 ha2 hk).1)]
                          rw [loadInt_eq_of_callerStackPres (topHi := 0) hspEq hdepth.2
                            (dLo := calDepth) (by omega) hsin.2
                            (fun k a ha1 ha2 hk => (hretPres k a ha1 ha2 hk).2)]
                          rw [hdm1, hdm2]; exact ⟨j1, j2, hj1, hj2, htv⟩
                      obtain ⟨m2, trRest, tr1f, tr2f, fin₁, fin₂, hm2lt, rfl, rfl, hfp1, hfp2,
                        hfsp1, hfsp2, hfnr, hfpres, hfr1, hfr2⟩ :=
                        ihLen m1 (by omega) (code.length - (k + 1)) fn (k + 1)
                          (postCallEnv env calSpec.postEnv) sp₀ depthOff curRa
                          ret₁ ret₂ st₁' st₂' tr1c tr2c rfl hfnMem hwalkCont
                          (hretPc1.trans hnextPc) (hretPc2.trans hnextPc) hspEq hdepth hslotsIn
                          hpostLow hrest1c hrest2c
                      have hretPresOuter : CallerStackPres spTop depthOff st₁.data.dmem
                          st₂.data.dmem ret₁.data.dmem ret₂.data.dmem := by
                        rw [← hdm1, ← hdm2]
                        exact fun k a ha1 ha2 hk => hretPres k a (by omega) ha2 hk
                      exact ⟨m2, tr1a ++ trCal ++ trRest, tr1f, tr2f, fin₁, fin₂, by omega,
                        by simp [List.append_assoc], by simp [List.append_assoc],
                        hfp1, hfp2, hfsp1, hfsp2, hfnr,
                        callerStackPres_trans hretPresOuter hfpres, hfr1, hfr2⟩
      · simp [hklt] at hwalk

/-- Prefix-generalized AArch64 `byteSem` Constant-Time Theorem (`code <+: h.prog`, handling
trailing literal-pool `.byteArray` directives in `h.prog` automatically). -/
public theorem arm64_byteSem_constantTime_of_ctCheck_prefix
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host} {code : List Arm64Dir}
    {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec} {fn : CtFnSpec}
    {sp₀ : BitVec 64} {off : Nat}
    (hpref : code <+: h.prog)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : noLitAddrProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hdisjScr : StackScrDisjoint sp₀ scrBufs)
    (hct : ctCheckProg (scrBufs.map (fun b => b.2.length)) fns code = true)
    (hfnMem : fn ∈ fns)
    (hent : img.entry? fn.name = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂)
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ := by
  letI : _root_.Host := h
  have hfnsOk : checkFn (scrBufs.map (fun b => b.2.length)) fns code fn = true := by
    unfold ctCheckProg at hct; simp only [Bool.and_eq_true, List.all_eq_true] at hct
    exact hct.2 fn hfnMem
  unfold checkFn at hfnsOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfnsOk
  have hentChk := hfnsOk.2 (fn.name, fn.entryEnv) List.mem_cons_self
  cases hidx : findLabelIdx code fn.name with
  | none => rw [hidx] at hentChk; cases hentChk
  | some k =>
    rw [hidx] at hentChk; simp only [Bool.and_eq_true, List.all_eq_true] at hentChk
    have hpkH : h.prog[k]? = some (.label fn.name) :=
      prefix_getElem? hpref (findLabelIdx_getElem? hidx)
    have hpcEntry : baseAddr + Int64.ofNat off = @Host.addrOf h (k + 1) := by
      have hlbl := (hload.entry_label_eq hent).1
      rw [← hlbl, @Host.label_eq_addrOf_of_unique h hload.labels_unique fn.name k hpkH,
        host_addrOf_succ_label hload hpkH]
    obtain ⟨n, hsteps₁N⟩ := byteStepsCT_to_N hsteps₁
    obtain ⟨_, trPre, trS1, trS2, m1, m2, _, rfl, rfl, hm1p, hm2p, _, _, _, _, hmr1, hmr2⟩ :=
      ctCheckWalk_sound hpref hload hsz hno hraOut hdisjScr hct n (code.length - (k + 1)) fn
        (k + 1) fn.entryEnv sp₀ 0 ra ⟨s₁, baseAddr + Int64.ofNat off⟩
        ⟨s₂, baseAddr + Int64.ofNat off⟩ st₁' st₂' tr₁ tr₂ rfl hfnMem hentChk.2
        hpcEntry hpcEntry (by simp) (by omega) hentChk.1 hlow hsteps₁N hsteps₂
    cases hmr1 with
    | refl _ =>
      cases hmr2 with
      | refl _ => rfl
      | step hne _ _ => exact absurd hm2p hne
    | step hne _ _ => exact absurd hm1p hne
#assert_std3 arm64_byteSem_constantTime_of_ctCheck_prefix

/-- **Top-level AArch64 `byteSem` Constant-Time Security Theorem**:
If `h.prog` passes `ctCheckProg` with entry function spec `fn ∈ fns`, then any two `byteSem`
executions (`ByteStepsCT`) starting from `fn.name` in low-equivalent states (`CtLowEq` with
stack-scratch disjointness) emit the **exact same hardware `LeakTrace`** (`tr₁ = tr₂`). -/
public theorem arm64_byteSem_constantTime_of_ctCheck
    {img : CodeImage} {baseAddr ra : Int64} {h : _root_.Host}
    {scrBufs : List (BitVec 64 × List UInt8)} {fns : List CtFnSpec} {fn : CtFnSpec}
    {sp₀ : BitVec 64} {off : Nat}
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    (hsz : img.text.size < 2 ^ 63)
    (hno : noLitAddrProg h.prog = true)
    (hraOut : RaOutsideImage baseAddr img.text.size ra)
    (hdisjScr : StackScrDisjoint sp₀ scrBufs)
    (hct : ctCheckProg (scrBufs.map (fun b => b.2.length)) fns h.prog = true)
    (hfnMem : fn ∈ fns)
    (hent : img.entry? fn.name = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂)
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ :=
  arm64_byteSem_constantTime_of_ctCheck_prefix (List.prefix_refl _) hload hsz hno hraOut hdisjScr
    hct hfnMem hent hlow hsteps₁ hsteps₂
#assert_std3 arm64_byteSem_constantTime_of_ctCheck

/-! ## 4. Bridge from `Arm64ConformingCall` & `HostsImage` -/

/-- Derive `StackScrDisjoint` directly from any `Arm64ConformingCall`'s `mem_sep` invariant. -/
public theorem stackScrDisjoint_of_arm64ConformingCall
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {R : Mem 64 → Prop}
    (hconf : Arm64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R) :
    StackScrDisjoint s.regs.SP.toBitVec scrBufs := by
  have hmem : ((arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆ R) s.dmem :=
    hconf.mem_sep
  intro idx hi p hp off hoffLo hoffHi heq
  obtain ⟨mf, _, _, _, hmf, _⟩ := sep_iff.mp hmem
  obtain ⟨ma, ms, _, hdisjAS, hma, hmreg⟩ := sep_iff.mp hmf
  have hInMa : scrBufs[idx].1 + BitVec.ofNat 64 p ∈ ma := by
    obtain ⟨_, m2, rfl, _, _, hm2⟩ := sep_iff.mp hma
    exact mem_union_right (arenaMem_mem_byte scrBufs idx hi p hp m2 hm2)
  have hInStk : s.regs.SP.toBitVec + BitVec.ofInt 64 off ∈ ms := by
    obtain ⟨bs, hlen, rfl⟩ := hmreg; rw [mem_At_iff]
    refine ⟨(off + (maxNativeStack : Int)).toNat, by omega, ?_⟩
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1
    rw [← BitVec.ofInt_natCast 64, ← BitVec.ofInt_natCast 64, ← BitVec.ofInt_neg,
      ← BitVec.ofInt_add]
    congr 1; omega
  rw [heq] at hInMa
  exact not_mem_both_of_inter_empty hdisjAS hInMa hInStk
#assert_std3 stackScrDisjoint_of_arm64ConformingCall

/-- Two `Arm64ConformingCall`s with identical input buffer layout (`SameBufLayout`), identical
`scrBufs`, `SP`, `ra`, callee-saved GPRs (`X19..X29`), and caller-frame domain satisfy `CtLowEq`
at `CtEnv.ofNativeAbi abi`. -/
public theorem ctLowEq_of_arm64ConformingCalls
    {img : CodeImage} {baseAddr ra : Int64} {abi : NativeAbi} {ins₁ ins₂ : NativeInputs}
    {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {s₁ s₂ : MachineData} {R₁ R₂ : Mem 64 → Prop}
    (hconf₁ : Arm64ConformingCall img baseAddr abi ins₁ inBufs₁ scrBufs s₁ ra maxNativeStack R₁)
    (hconf₂ : Arm64ConformingCall img baseAddr abi ins₂ inBufs₂ scrBufs s₂ ra maxNativeStack R₂)
    (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hsp : s₂.regs.SP.toBitVec = s₁.regs.SP.toBitVec)
    (hcs : ∀ r ∈ ([.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] : List XReg),
      (s₁.regs.getXReg r).toBitVec = (s₂.regs.getXReg r).toBitVec)
    (hRdom : ∀ m₁ m₂, R₁ m₁ → R₂ m₂ → MemDomEq m₁ m₂) :
    CtLowEq s₁.regs.SP.toBitVec (scrBufs.map Prod.fst) ra (CtEnv.ofNativeAbi abi) s₁ s₂ := by
  let sp₀ := s₁.regs.SP.toBitVec
  have hargEq : ∀ (i : Nat) (h6 : i < 6) (s : MachineData),
      arm64Machine.abi.argAt ⟨i, h6⟩ s = (s.regs.getXReg (arm64AbiReg ⟨i, h6⟩)).toBitVec :=
    fun i h6 _ => by match i, h6 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hargTv : ∀ (i : Nat) (h6 : i < 6),
      TaintVal sp₀ (scrBufs.map Prod.fst) ra (nativeArgTaint abi i)
        (s₁.regs.getXReg (arm64AbiReg ⟨i, h6⟩)).toBitVec
        (s₂.regs.getXReg (arm64AbiReg ⟨i, h6⟩)).toBitVec := by
    intro i h6
    by_cases hi : i < abi.args.size
    · exact evalNativeArg_taintVal hlay hconf₁.matches_scratch.1 hconf₁.abi_wf hi
        ((hargEq i h6 s₁).symm.trans (hconf₁.args_in i hi h6))
        ((hargEq i h6 s₂).symm.trans (hconf₂.args_in i hi h6))
    · have hnone : abi.args[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hi)
      dsimp only [nativeArgTaint]; rw [hnone]; trivial
  have hra1 : s₁.regs.X30.toBitVec = ra.toBitVec := by
    have h : s₁.regs.X30 = ra.toUInt64 := hconf₁.stack_pre.1
    rw [h]; rfl
  have hra2 : s₂.regs.X30.toBitVec = ra.toBitVec := by
    have h : s₂.regs.X30 = ra.toUInt64 := hconf₂.stack_pre.1
    rw [h]; rfl
  unfold CtLowEq
  refine ⟨fun r => ?_, ?_, ?_, ?_, fun _ hp => nomatch hp⟩
  · cases r with
    | X0 => exact hargTv 0 (by decide)
    | X1 => exact hargTv 1 (by decide)
    | X2 => exact hargTv 2 (by decide)
    | X3 => exact hargTv 3 (by decide)
    | X4 => exact hargTv 4 (by decide)
    | X5 => exact hargTv 5 (by decide)
    | X19 | X20 | X21 | X22 | X23 | X24 | X25 | X26 | X27 | X28 | X29 =>
      exact hcs _ (by simp)
    | X30 => exact ⟨hra1, hra2⟩
    | X6 | X7 | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15 | X16 | X17 | X18 => trivial
  · dsimp only [CtEnv.ofNativeAbi, TaintVal]; simp [hsp]
  · intro hp; cases hp
  · have hm₁ : ((arenaMem inBufs₁ ⋆ arenaMem scrBufs) ⋆
        region (sp₀ - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆ R₁) s₁.dmem :=
      hconf₁.mem_sep
    have hm₂ : ((arenaMem inBufs₂ ⋆ arenaMem scrBufs) ⋆
        region (sp₀ - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆ R₂) s₂.dmem := by
      have h : ((arenaMem inBufs₂ ⋆ arenaMem scrBufs) ⋆
          region (s₂.regs.SP.toBitVec - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆ R₂)
          s₂.dmem := hconf₂.mem_sep
      rwa [hsp] at h
    refine sep_domEq
      (fun _ _ => sep_domEq
        (fun _ _ => sep_domEq
          (fun _ _ h1 h2 => arenaMem_domEq_of_sameLayout hlay h1 h2)
          (fun _ _ h1 h2 => arenaMem_domEq_of_sameLayout rfl h1 h2))
        (fun _ _ => region_domEq _ _))
      hRdom hm₁ hm₂
#assert_std3 ctLowEq_of_arm64ConformingCalls

public theorem scrSizes_eq_of_matchesScratch {scrBufs : List (BitVec 64 × List UInt8)}
    {scratch : ScratchSpec} (hm : ArenaMatchesScratch scrBufs scratch) :
    scrBufs.map (fun b => b.2.length) = scratch.toList := by
  obtain ⟨hlen, hget⟩ := hm
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map]
    rw [hget i (by simpa using hi2), List.length_replicate, Array.getElem_toList]
#assert_std3 scrSizes_eq_of_matchesScratch

/-- End-to-end `HostsImage` + `Arm64ConformingCall` Constant-Time Theorem on `byteSem`:
checked once on `code` (e.g. `cert.code`) with `abi.scratch.toList` via `t_kernel_rfl`! -/
public theorem arm64_conforming_constantTime_of_ctCheck
    {img : CodeImage} {code : List Arm64Dir} {hostOf : Int64 → _root_.Host}
    {abi : NativeAbi} {fns : List CtFnSpec} {fn : CtFnSpec}
    (hsz : img.text.size < 2 ^ 63)
    (hhost : HostsImage img code hostOf)
    (hnoLit : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      noLitAddrProg (hostOf base).prog = true)
    (hct : ctCheckProg abi.scratch.toList fns code = true)
    (hfnMem : fn ∈ fns)
    (henv : fn.entryEnv = CtEnv.ofNativeAbi abi)
    {baseAddr ra : Int64} (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} (hent : img.entry? fn.name = some off)
    {ins₁ ins₂ : NativeInputs} {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {s₁ s₂ : MachineData} {R₁ R₂ : Mem 64 → Prop}
    (hconf₁ : Arm64ConformingCall img baseAddr abi ins₁ inBufs₁ scrBufs s₁ ra maxNativeStack R₁)
    (hconf₂ : Arm64ConformingCall img baseAddr abi ins₂ inBufs₂ scrBufs s₂ ra maxNativeStack R₂)
    (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hsp : s₂.regs.SP.toBitVec = s₁.regs.SP.toBitVec)
    (hcs : ∀ r ∈ ([.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] : List XReg),
      (s₁.regs.getXReg r).toBitVec = (s₂.regs.getXReg r).toBitVec)
    (hRdom : ∀ m₁ m₂, R₁ m₁ → R₂ m₂ → MemDomEq m₁ m₂)
    {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hsteps₁ : ByteStepsCT img baseAddr ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT img baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ := by
  obtain ⟨hpref, hload⟩ := hhost baseAddr hfit
  have hct' : ctCheckProg (scrBufs.map (fun b => b.2.length)) fns code = true := by
    rwa [scrSizes_eq_of_matchesScratch hconf₁.matches_scratch]
  have hlow : CtLowEq s₁.regs.SP.toBitVec (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂ := by
    rw [henv]; exact ctLowEq_of_arm64ConformingCalls hconf₁ hconf₂ hlay hsp hcs hRdom
  exact arm64_byteSem_constantTime_of_ctCheck_prefix hpref hload hsz (hnoLit baseAddr hfit)
    hconf₁.ra_outside (stackScrDisjoint_of_arm64ConformingCall hconf₁) hct' hfnMem hent
    hlow hsteps₁ hsteps₂
#assert_std3 arm64_conforming_constantTime_of_ctCheck

end LeanQbe.T.Arm64.Native
