module

public import LeanQbe.T.Arm64.VecTarg
public import LeanQbe.T.Arm64.Native.AbiClean
public import LeanQbe.T.MainLemmas
import LeanQbe.T.RegaLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Arm64.IselLemmas4
import LeanQbe.T.Arm64.IselFlagHooksLemmas
import LeanQbe.T.Arm64.IselVecLemmas2
import LeanQbe.T.Arm64.FrameLemmas
import LeanQbe.T.Arm64.NeonLemmas

/-!
# AAPCS64 Arm64 NEON `LabelClean`, `TargetLayout`, `TargetInit`, & `d8..d15` Preservation

* `armNeonLabelClean : Rega.LabelClean armNeonTarget.toIsa`: discharges compiler-side label
  uniqueness across all scalar, frame, and NEON emitters.
* `armNeonLayout : TargetLayout armNeonTarget`: concrete 4-byte uniform Kraken layout at `0x1000`.
* `armNeonInit : TargetInit armNeonTarget 2048 8192`: concrete AAPCS64 initial machine state
  populating both GPR (`x0..x7`) and NEON (`v0..v7`) argument registers.
* `dirClean_preserves_v8_15_x18` & `armNeon_d8_d15_preserved`: proves that any `Native.abiClean`
  compiled code infix embedded in an **arbitrary** `Host` projects directly from `armNeonMach`
  to unmodified Kraken `Eventually (step1 h.exe)` while strictly preserving full 128-bit `q8..q15`,
  AAPCS64 lower 64-bit `d8..d15`, and platform register `x18`.
* `armNeon_of_returns`: concrete Kraken-AArch64 lifting theorem turning `armNeonTarget.FnSpec` on
  `maskOutsideHost h k code.length` + `Native.abiClean code = true` into concrete `step1 h.exe`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Structural `Rega.LabelClean armNeonTarget.toIsa` -/

/-- No Phase-1 Arm64 NEON scalar, vector, or frame snippet ever emits a `.label` directive. -/
theorem armNeonLabelClean : Rega.LabelClean armNeonTarget.toIsa where
  label_inj _ _ h := Kraken.Directive.label.inj h
  mov := armMov_noLab
  movi := armMovi_noLab
  setcc := armSetcc_noLab
  jmp := armJmp_noLab
  jcc := armJcc_noLab
  jnzGpr := armJnzGpr_noLab
  jnzGprInv _ r inv tgt h l := by cases h; exact armJnzGprInv_noLab r inv tgt l
  op _ _ _ _ _ _ h l := by
    simp only [armNeonTarget, armNeonIsa, armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, hop⟩ := h
    exact armOp_noLab hop l
  testOp _ _ _ _ _ _ _ h l := by
    simp only [armNeonTarget, armNeonIsa, armNeonGpr, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, hto⟩ := h
    exact armTestOp_noLab hto l
  cmpZeroJcc _ _ _ _ _ _ h l := armCmpZeroJcc_noLab h l
  testJcc _ _ _ _ _ _ _ h l := armTestJcc_noLab h l
  load _ _ _ _ _ h l := armLoad_noLab h l
  store _ _ _ _ _ h l := by
    simp only [armNeonTarget, armNeonIsa, armNeonGpr, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, hst⟩ := h
    exact armStore_noLab hst l
  clearFlags := armClearFlags_noLab
  vmov := armVmov_noLab
  vmovi _ _ _ _ h l := armVmovi_noLab h l
  vslotSt := armVslotSt_noLab
  vslotLd := armVslotLd_noLab
  vop _ _ _ vh _ _ h l := armVop_noLab (vh := vh) h l
  vload _ _ _ _ _ h l := armVload_noLab h l
  vstore _ _ _ _ _ h l := armVstore_noLab h l
  prologue := armPrologue_noLab
  epilogue := armEpilogue_noLab
  slotSt := armSlotSt_noLab
  slotLd := armSlotLd_noLab
  enterFn := fun _ nslots saved h l => by cases h; exact armEnterFn_noLab nslots saved l
  leaveFn := fun _ nslots saved h l => by cases h; exact armLeaveFn_noLab nslots saved l
  canonAbi := armCanonAbi_noLab
  call := armCall_noLab
  exitJmp := armExitJmp_noLab
  ret := armRet_noLab

/-! ## 2. Concrete Kraken AArch64 NEON `TargetLayout` -/

/-- Uniform AArch64 NEON layout: 4 bytes per instruction, 0 bytes per label, base `0x1000`. -/
@[expose, instance_reducible] def armNeonUniformLayout : LayoutSpec where
  start := 0x1000
  instrSize _ := 4
  instrSize_pos _ := by decide

/-- Size per directive under `armNeonUniformLayout`. -/
@[expose, reducible] def armNeonDirSize : Directive → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word bytes _ => bytes

/-- Kernel-reducible check that laying out `p` fits in `2 ^ 64` bytes. -/
@[expose] def armNeonProgSmall (p : List Directive) : Bool :=
  decide ((p.map armNeonDirSize).sum < 2 ^ 64)

private theorem size_map_armNeonUniformLayout :
    ∀ (xs : List Directive) (k : Nat),
      ((xs.mapIdx fun i d =>
          ({ directive := d, size := armNeonUniformLayout.size d (k + i) } :
            Kraken.Sized Directive)).map (·.size)) =
        xs.map armNeonDirSize
  | [], _ => rfl
  | d :: xs, k => by
    rw [List.mapIdx_cons, List.map_cons, List.map_cons]
    have hd : armNeonUniformLayout.size d (k + 0) = armNeonDirSize d := by cases d <;> rfl
    have hrest :
        (xs.mapIdx fun i d' =>
          ({ directive := d', size := armNeonUniformLayout.size d' (k + (i + 1)) } :
            Kraken.Sized Directive)) =
        xs.mapIdx fun i d' =>
          ({ directive := d', size := armNeonUniformLayout.size d' ((k + 1) + i) } :
            Kraken.Sized Directive) := by
      congr 1; funext i d'; rw [show k + (i + 1) = (k + 1) + i from by omega]
    rw [hd, hrest, size_map_armNeonUniformLayout xs (k + 1)]

theorem armNeonUniformLayout_small (p : List Directive) (h : armNeonProgSmall p = true) :
    (armNeonUniformLayout.apply p).sizeBefore p.length < 2 ^ 64 := by
  have hs : (armNeonUniformLayout.apply p).sizeBefore p.length = (p.map armNeonDirSize).sum := by
    simp only [Kraken.Executable.sizeBefore, Kraken.LayoutSpec.apply_eq]
    rw [List.take_of_length_le (by simp)]
    simpa using congrArg List.sum (size_map_armNeonUniformLayout p 0)
  rw [hs]
  exact of_decide_eq_true h

@[expose] def armNeonLabelOf? : Directive → Option String
  | .label l => some l
  | _ => none

/-- Concrete AArch64 NEON host layout (`Host.ofLayout` with `armNeonUniformLayout`). -/
@[expose] def armNeonLayout : TargetLayout armNeonTarget where
  labelsNodup := labelsNodupBy armNeonLabelOf?
  progSmall := armNeonProgSmall
  layoutOf prog h := .ofLayout prog armNeonUniformLayout (armNeonUniformLayout_small prog h)
  prog_layoutOf _ _ := rfl
  labelsUnique_layoutOf {prog} h hnd :=
    letI : Host := .ofLayout prog armNeonUniformLayout (armNeonUniformLayout_small prog h)
    Host.labelsUnique_of_nodup (labelsNodupBy_nodup armNeonLabelOf? hnd)

/-! ## 3. Concrete Initial Machine State (`armNeonInit : TargetInit armNeonTarget 2048 8192`) -/

/-- `n`-byte zero stack below `sp0` and payload `bs` at `sp0`. -/
@[expose] def armNeonInitMemAt (sp0 : BitVec 64) (n : Nat) (bs : List UInt8) : Mem 64 :=
  (stackZeros n ++ bs).At (sp0 - BitVec.ofNat 64 n)

/-- `n`-byte zero stack below `0x1000` and payload `bs` at `0x1000`. -/
@[expose] def armNeonInitMem (n : Nat) (bs : List UInt8) : Mem 64 :=
  armNeonInitMemAt 0x1000#64 n bs

theorem armNeonInitMem_entry (n : Nat) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 8192) :
    armNeonInitMem n bs =⋆
      Eq (bs.At 0x1000#64) ⋆ armNeonTarget.Entry 0x1000#64 0x1234 n ⋆ Std.ExtHashMap.emp := by
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have h1 := Mem.At_append_sep (stackZeros n) bs (0x1000#64 - BitVec.ofNat 64 n)
    (by rw [hzs]; exact Nat.le_trans (Nat.add_le_add hn hbs) (by decide))
  have e1 : 0x1000#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 (stackZeros n).length = 0x1000#64 := by
    rw [hzs, BitVec.sub_add_cancel]
  rw [e1] at h1
  have h0 : (Eq (bs.At 0x1000#64) ⋆
      Eq ((stackZeros n).At (0x1000#64 - BitVec.ofNat 64 n)) ⋆
      Std.ExtHashMap.emp) (armNeonInitMem n bs) := by
    rw [Std.ExtHashMap.sep_emp]
    refine sep_cast (show Eq (armNeonInitMem n bs) (armNeonInitMem n bs) from rfl) ?_
    change Eq ((stackZeros n ++ bs).At (0x1000#64 - BitVec.ofNat 64 n)) = _
    rw [h1, Std.ExtHashMap.sep_comm]
  have hsub : ∀ m, Eq ((stackZeros n).At (0x1000#64 - BitVec.ofNat 64 n)) m →
      armNeonTarget.Entry 0x1000#64 0x1234 n m := by
    intro m hm
    dsimp only [Target.Entry, armNeonTarget, armNeonFrameTarget, armNeonFramePreds]
    simp only [region_zero, Std.ExtHashMap.sep_emp]
    exact ⟨stackZeros n, hzs, hm.symm⟩
  exact sep_mono_mid hsub h0

/-- Encode typed ABI scalar argument value into a 64-bit register word. -/
@[expose] def valToArmNeonGpr : (t : Ty) → Val t → BitVec 64
  | .bool, b => BitVec.ofNat 64 b.toNat
  | .bits _, v => v.setWidth 64
  | _, _ => 0

/-- Populate AAPCS64 scalar (`x0..x7`) and NEON (`v0..v7`) argument registers with `SP = sp0`,
`X30 = 0x1234`. -/
@[expose] def setArmNeonAbiRegsAt (sp0 : BitVec 64) :
    {ts : List Ty} → Tup (AbiReg Reg VReg) ts → Tup Val ts → Reg64s × RegVs
  | [], _, _ => ({ SP := UInt64.ofBitVec sp0, X30 := (0x1234 : Int64).toUInt64 }, {})
  | t :: _, (loc, locs), (v, vs) =>
    let (g, vr) := setArmNeonAbiRegsAt sp0 locs vs
    match loc with
    | .gpr (.reg x) => (g.setXReg x (valToArmNeonGpr t v), vr)
    | .gpr .SP => (g, vr)
    | .vec r => (g, vr.set128 r ((toBits t v).setWidth 128))

private theorem armNeonAssignSig_cons {t : Ty} {ts : List Ty} {loc : AbiReg Reg VReg t}
    {locs : Tup (AbiReg Reg VReg) ts} {gs : List Reg} {vs : List VReg}
    (h : armNeonTarget.toIsa.assignSig (t :: ts) gs vs = some (loc, locs)) :
    match loc with
    | .gpr r => ∃ gs', gs = r :: gs' ∧ armNeonTarget.toIsa.assignSig ts gs' vs = some locs ∧
        (t = .bool ∨ ∃ n, t = .bits n ∧ n ≤ 64)
    | .vec v => ∃ vs', vs = v :: vs' ∧ armNeonTarget.toIsa.assignSig ts gs vs' = some locs ∧
        t.size = 128 := by
  cases t with
  | bool =>
    cases gs with
    | nil => simp [Isa.assignSig] at h
    | cons r0 gs' =>
      simp only [Isa.assignSig, Option.map_eq_some_iff] at h
      obtain ⟨locs', h', hloc⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hloc
      exact ⟨gs', rfl, h', Or.inl rfl⟩
  | bits n =>
    cases gs with
    | nil => simp [Isa.assignSig] at h
    | cons r0 gs' =>
      simp only [Isa.assignSig] at h
      cases hbw : [8, 16, 32, 64].contains n
      · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hbw, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨locs', h', hloc⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hloc
        have hle : n ≤ 64 := by
          simp only [List.contains_eq_mem, List.mem_cons,
            List.not_mem_nil, or_false, decide_eq_true_eq] at hbw
          rcases hbw with rfl | rfl | rfl | rfl <;> decide
        exact ⟨gs', rfl, h', Or.inr ⟨n, rfl, hle⟩⟩
  | float _ => simp [Isa.assignSig] at h
  | pair a b =>
    cases vs with
    | nil => simp [Isa.assignSig] at h
    | cons v0 vs' =>
      cases hvec : armIs128Vec (.pair a b)
      · simp [Isa.assignSig, armNeonTarget, armNeonIsa, armVec, armIsAbiVec, hvec] at h
      · simp only [Isa.assignSig, armNeonTarget, armNeonIsa, armVec, armIsAbiVec, hvec,
          ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨locs', h', hloc⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hloc
        exact ⟨vs', rfl, h', armIs128Vec_size hvec⟩

theorem setArmNeonAbiRegsAt_get_sp (sp0 : BitVec 64) :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Reg VReg) ts} {args : Tup Val ts}
      {gs : List Reg} {vs : List VReg},
      armNeonTarget.toIsa.assignSig ts gs vs = some locs →
      (setArmNeonAbiRegsAt sp0 locs args).1.SP = UInt64.ofBitVec sp0
  | [], (), (), _, _, _ => rfl
  | t :: ts, (loc, locs), (_, vs), gs, vs', h => by
    have hc := armNeonAssignSig_cons h
    cases loc with
    | gpr r =>
      obtain ⟨gs', rfl, h', _⟩ := hc
      cases r with
      | reg x =>
        dsimp only [setArmNeonAbiRegsAt]
        rw [Reg64s.SP_setXReg]
        exact setArmNeonAbiRegsAt_get_sp sp0 (args := vs) h'
      | SP =>
        dsimp only [setArmNeonAbiRegsAt]
        exact setArmNeonAbiRegsAt_get_sp sp0 (args := vs) h'
    | vec v =>
      obtain ⟨vs'', rfl, h', _⟩ := hc
      dsimp only [setArmNeonAbiRegsAt]
      exact setArmNeonAbiRegsAt_get_sp sp0 (args := vs) h'

theorem setArmNeonAbiRegsAt_get_x30 (sp0 : BitVec 64) :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Reg VReg) ts} {args : Tup Val ts}
      {gs : List Reg} {vs : List VReg},
      .reg .X30 ∉ gs → armNeonTarget.toIsa.assignSig ts gs vs = some locs →
      (setArmNeonAbiRegsAt sp0 locs args).1.X30 = (0x1234 : Int64).toUInt64
  | [], (), (), _, _, _, _ => rfl
  | t :: ts, (loc, locs), (v, vs), gs, vs', h30, h => by
    have hc := armNeonAssignSig_cons h
    cases loc with
    | gpr r =>
      obtain ⟨gs', rfl, h', _⟩ := hc
      cases r with
      | reg x =>
        have hne : x ≠ .X30 := fun e => h30 (e ▸ List.mem_cons_self)
        have ih := setArmNeonAbiRegsAt_get_x30 sp0 (args := vs)
          (fun hm => h30 (List.mem_cons_of_mem _ hm)) h'
        have hx : (setArmNeonAbiRegsAt sp0 (ts := t :: ts)
            (AbiReg.gpr (.reg x), locs) (v, vs)).1.getXReg .X30 =
            (setArmNeonAbiRegsAt sp0 locs vs).1.getXReg .X30 := by
          dsimp only [setArmNeonAbiRegsAt]
          exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne
        simpa [Reg64s.getXReg] using hx.trans ih
      | SP =>
        dsimp only [setArmNeonAbiRegsAt]
        exact setArmNeonAbiRegsAt_get_x30 sp0 (args := vs)
          (fun hm => h30 (List.mem_cons_of_mem _ hm)) h'
    | vec vr =>
      obtain ⟨vs'', rfl, h', _⟩ := hc
      dsimp only [setArmNeonAbiRegsAt]
      exact setArmNeonAbiRegsAt_get_x30 sp0 (args := vs) h30 h'

private theorem armNeonAbi_frame {g g' : Reg64s} {vr vr' : RegVs} :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Reg VReg) ts} {args : Tup Val ts}
      {gs : List Reg} {vs : List VReg},
      (∀ r ∈ gs, g'.getRegOrSp64 r = g.getRegOrSp64 r) →
      (∀ v ∈ vs, vr'.get128 v = vr.get128 v) →
      armNeonTarget.toIsa.assignSig ts gs vs = some locs →
      TRel (fun t loc val => match loc with
        | .gpr r => AbiGprHolds (g.getRegOrSp64 r) t val
        | .vec v => VecHolds (0#384 ++ vr.get128 v) t val) locs args →
      TRel (fun t loc val => match loc with
        | .gpr r => AbiGprHolds (g'.getRegOrSp64 r) t val
        | .vec v => VecHolds (0#384 ++ vr'.get128 v) t val) locs args
  | [], (), (), _, _, _, _, _, _ => .nil
  | _ :: _, (loc, _), (_, _), _, _, hg, hv, h, hrel => by
    cases hrel with
    | cons h1 h2 =>
      have hc := armNeonAssignSig_cons h
      cases loc with
      | gpr r =>
        obtain ⟨_, rfl, h', _⟩ := hc
        exact .cons (by simpa [hg r List.mem_cons_self] using h1)
          (armNeonAbi_frame (fun x hm => hg x (List.mem_cons_of_mem _ hm)) hv h' h2)
      | vec v =>
        obtain ⟨_, rfl, h', _⟩ := hc
        exact .cons (by simpa [hv v List.mem_cons_self] using h1)
          (armNeonAbi_frame hg (fun x hm => hv x (List.mem_cons_of_mem _ hm)) h' h2)

theorem setArmNeonAbiRegsAt_holds (sp0 : BitVec 64) :
    ∀ {ts : List Ty} {locs : Tup (AbiReg Reg VReg) ts} {args : Tup Val ts}
      {gs : List Reg} {vs : List VReg},
      gs.Nodup → .SP ∉ gs → vs.Nodup →
      armNeonTarget.toIsa.assignSig ts gs vs = some locs →
      TRel (fun t loc val => match loc with
        | .gpr r => AbiGprHolds ((setArmNeonAbiRegsAt sp0 locs args).1.getRegOrSp64 r) t val
        | .vec v => VecHolds (0#384 ++ (setArmNeonAbiRegsAt sp0 locs args).2.get128 v) t val)
        locs args
  | [], (), (), _, _, _, _, _, _ => .nil
  | t :: ts, (loc, locs), (v, vs), gs, vs', hgs, hsp, hvs, h => by
    have hc := armNeonAssignSig_cons h
    cases loc with
    | gpr r =>
      obtain ⟨gs', rfl, h', hty⟩ := hc
      obtain ⟨hnmem, hgs'⟩ := List.nodup_cons.mp hgs
      cases r with
      | SP => exact absurd List.mem_cons_self hsp
      | reg x =>
        have hhead :
            AbiGprHolds ((setArmNeonAbiRegsAt sp0 (ts := t :: ts)
              (AbiReg.gpr (.reg x), locs) (v, vs)).1.getRegOrSp64 (.reg x)) t v := by
          rcases hty with rfl | ⟨n, rfl, hn⟩
          · change AbiGprHolds (((setArmNeonAbiRegsAt sp0 locs vs).1.setXReg x
              (valToArmNeonGpr .bool v)).getXReg x).toBitVec .bool v
            dsimp only [valToArmNeonGpr, AbiGprHolds]; simp
          · change AbiGprHolds (((setArmNeonAbiRegsAt sp0 locs vs).1.setXReg x
              (valToArmNeonGpr (.bits n) v)).getXReg x).toBitVec (.bits n) v
            dsimp only [valToArmNeonGpr, AbiGprHolds]; simp [hn]
        refine .cons hhead (armNeonAbi_frame ?_ (fun _ _ => rfl) h'
          (setArmNeonAbiRegsAt_holds sp0 hgs' (fun hm => hsp (List.mem_cons_of_mem _ hm)) hvs h'))
        intro y hy
        cases y with
        | SP => exact absurd (List.mem_cons_of_mem _ hy) hsp
        | reg y =>
          have hne : x ≠ y := fun e => hnmem (e ▸ hy)
          dsimp only [setArmNeonAbiRegsAt]
          exact congrArg UInt64.toBitVec (Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne)
    | vec vr =>
      obtain ⟨vs'', rfl, h', hsz⟩ := hc
      obtain ⟨hnmem, hvs''⟩ := List.nodup_cons.mp hvs
      have hhead :
          VecHolds (0#384 ++ (setArmNeonAbiRegsAt sp0 (ts := t :: ts)
            (AbiReg.vec vr, locs) (v, vs)).2.get128 vr) t v := by
        dsimp only [setArmNeonAbiRegsAt]
        refine ⟨by omega, ?_⟩
        rw [bv_append_setWidth_le (by omega), RegVs.get128_set128_same]
        rw [BitVec.setWidth_setWidth_of_le _ (by omega : t.size ≤ 128), BitVec.setWidth_eq]
      refine .cons hhead (armNeonAbi_frame (fun _ _ => rfl) ?_ h'
        (setArmNeonAbiRegsAt_holds sp0 hgs hsp hvs'' h'))
      intro y hy
      have hne : vr ≠ y := fun e => hnmem (e ▸ hy)
      dsimp only [setArmNeonAbiRegsAt]
      exact RegVs.get128_set128_of_ne _ _ _ _ hne

/-- Concrete initial `ArmNeonMData` with `n`-byte zero stack below `sp0`, return address `0x1234`
in `x30`, payload `bs` at `sp0`, and AAPCS64 GPR + NEON argument registers populated from `args`. -/
@[expose] def armNeonInitStateAt (sp0 : BitVec 64) (n : Nat) (bs : List UInt8) {as : List Ty}
    (args : Tup Val as) : ArmNeonMData :=
  let (regs, vregs) :=
    match armNeonTarget.toIsa.assignArgs as with
    | some locs => setArmNeonAbiRegsAt sp0 locs args
    | none => ({ SP := UInt64.ofBitVec sp0, X30 := (0x1234 : Int64).toUInt64 }, {})
  ⟨{ regs := regs, vregs := vregs, dmem := armNeonInitMemAt sp0 n bs }, fun _ => 0#384⟩

/-- Concrete initial `ArmNeonMData` at `sp0 = 0x1000#64`. -/
@[expose] def armNeonInitState (n : Nat) (bs : List UInt8) {as : List Ty} (args : Tup Val as) :
    ArmNeonMData :=
  armNeonInitStateAt 0x1000#64 n bs args

private theorem trel_armNeon_imp {P Q : ∀ t, AbiReg Reg VReg t → Val t → Prop}
    (h : ∀ t a v, P t a v → Q t a v) :
    ∀ {ts : List Ty} {xs : Tup (AbiReg Reg VReg) ts} {ys : Tup Val ts},
      TRel P xs ys → TRel Q xs ys
  | [], _, _, .nil => .nil
  | _ :: _, _, _, .cons hx hxs => .cons (h _ _ _ hx) (trel_armNeon_imp h hxs)

theorem armNeonInitStateAt_get_sp (sp0 : BitVec 64) (n : Nat) (bs : List UInt8) {as : List Ty}
    (args : Tup Val as) :
    armNeonTarget.mach.getGpr (armNeonInitStateAt sp0 n bs args) armNeonTarget.frame.sp = sp0 := by
  dsimp only [armNeonTarget, armNeonMach, get, armNeonInitStateAt]
  cases h : armNeonTarget.toIsa.assignArgs as with
  | none => rfl
  | some locs =>
    change (setArmNeonAbiRegsAt sp0 locs args).1.SP.toBitVec = sp0
    rw [setArmNeonAbiRegsAt_get_sp sp0 h]

theorem armNeonInitStateAt_argsIn (sp0 : BitVec 64) (n : Nat) (bs : List UInt8) {as : List Ty}
    (args : Tup Val as) (his : (armNeonTarget.toIsa.assignArgs as).isSome) :
    armNeonTarget.ArgsIn args (armNeonInitStateAt sp0 n bs args) := by
  obtain ⟨locs, hlocs⟩ := Option.isSome_iff_exists.mp his
  refine ⟨locs, hlocs, ?_⟩
  dsimp only [armNeonInitStateAt]; rw [hlocs]; dsimp only
  exact trel_armNeon_imp (fun t loc v h => by
      cases loc <;> exact h)
    (setArmNeonAbiRegsAt_holds sp0 (by simp) (by simp) (by decide) hlocs)

theorem armNeonInitStateAt_raReg (sp0 : BitVec 64) (n : Nat) (bs : List UInt8) {as : List Ty}
    (args : Tup Val as) :
    armNeonTarget.frameSpec.raReg (armNeonInitStateAt sp0 n bs args) 0x1234 := by
  dsimp only [armNeonTarget, armNeonFrameTarget, armNeonFramePreds, get, get_reg,
    armNeonInitStateAt]
  cases h : armNeonTarget.toIsa.assignArgs as with
  | none => rfl
  | some locs =>
    have hx : (setArmNeonAbiRegsAt sp0 locs args).1.X30 = (0x1234 : Int64).toUInt64 :=
      setArmNeonAbiRegsAt_get_x30 sp0 (by simp) h
    change ((setArmNeonAbiRegsAt sp0 locs args).1.X30).toBitVec = (0x1234 : Int64).toBitVec
    rw [hx]; rfl

/-- Closed concrete execution harness for `armNeonTarget` (`sp0 = 0x1000#64`, `ra0 = 0x1234`). -/
@[expose] def armNeonInit : TargetInit armNeonTarget 2048 8192 where
  sp0 := 0x1000#64
  ra0 := 0x1234
  ret0 := .reg .X0
  arg0 := .reg .X0
  initState := armNeonInitState
  get_sp := armNeonInitStateAt_get_sp 0x1000#64
  argsIn := armNeonInitStateAt_argsIn 0x1000#64
  raReg := armNeonInitStateAt_raReg 0x1000#64
  spEntry := by dsimp only [armNeonTarget, armNeonFrameTarget, armNeonFramePreds]; decide
  mem_entry n bs {_} _ hn hbs := armNeonInitMem_entry n bs hn hbs
  retsIn_singleton v s h := by
    obtain ⟨locs, hlocs, hrel⟩ := h
    change some (AbiReg.gpr (.reg .X0), ()) = some locs at hlocs
    injection hlocs with hlocs; subst hlocs
    cases hrel with
    | cons h1 _ => exact h1.2.trans (by simp)
  argsIn_singleton v s h := by
    obtain ⟨locs, hlocs, hrel⟩ := h
    change some (AbiReg.gpr (.reg .X0), ()) = some locs at hlocs
    injection hlocs with hlocs; subst hlocs
    cases hrel with
    | cons h1 _ => exact h1.2.trans (by simp)

/-! ## 4. AAPCS64 `d8..d15` / `q8..q15` + `x18` Preservation & Concrete Kraken Projection -/

/-- AAPCS64 callee-saved SIMD (`q8..q15`, hence `d8..d15`) and platform-register (`x18`)
preservation invariant across single-step execution. -/
@[expose] def ArmNeonAbiInv (s s' : MachineData) : Prop :=
  (∀ v ∈ armVecCalleeSaved, s'.vregs.get128 v = s.vregs.get128 v) ∧
  s'.regs.getXReg .X18 = s.regs.getXReg .X18

private theorem armNeonAbiInv_refl (s : MachineData) : ArmNeonAbiInv s s :=
  ⟨fun _ _ => rfl, rfl⟩

private theorem armNeonAbiInv_trans (a b c : MachineData)
    (h1 : ArmNeonAbiInv a b) (h2 : ArmNeonAbiInv b c) : ArmNeonAbiInv a c :=
  ⟨fun v hv => (h2.1 v hv).trans (h1.1 v hv), h2.2.trans h1.2⟩

private theorem regZrClean_setRegOrZr {w : RegWidth} {dst : RegOrZr w}
    (hc : Native.regZrClean dst = true) (regs : Reg64s) (val : w.type) :
    (regs.setRegOrZr dst val).getXReg .X18 = regs.getXReg .X18 := by
  rcases dst with ⟨r⟩
  cases r with
  | XZR => cases w <;> rfl
  | reg x =>
    have hne : x ≠ .X18 := by
      intro e; subst e; cases w <;> exact Bool.false_ne_true hc
    cases w <;> exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne

private theorem regSpClean_setRegOrSp {w : RegWidth} {dst : RegOrSp w}
    (hc : Native.regSpClean dst = true) (regs : Reg64s) (val : w.type) :
    (regs.setRegOrSp dst val).getXReg .X18 = regs.getXReg .X18 := by
  rcases dst with ⟨r⟩
  cases r with
  | SP => cases w <;> rfl
  | reg x =>
    have hne : x ≠ .X18 := by
      intro e; subst e; cases w <;> exact Bool.false_ne_true hc
    cases w <;> exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne

private theorem vregClean_set128 {vd : VReg} (hc : Native.vregClean vd = true)
    (vregs : RegVs) (val : BitVec 128) :
    ∀ v ∈ armVecCalleeSaved, (vregs.set128 vd val).get128 v = vregs.get128 v := by
  intro v hv
  have hne : vd ≠ v := by
    intro e; subst e
    simp only [armVecCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Bool.false_ne_true hc
  exact RegVs.get128_set128_of_ne _ _ _ _ hne

private theorem addrClean_eval [Labels] {addr : AddrExpr} (hc : Native.addrClean addr = true)
    (s : MachineData) (p : Std.Rco Int64) :
    ArmNeonAbiInv s (addr.eval s p).2 := by
  rcases addr with ⟨base, off⟩
  cases off with
  | reg _ => exact armNeonAbiInv_refl s
  | imm im =>
    rcases im with ⟨imm, idx⟩
    cases idx with
    | none => exact armNeonAbiInv_refl s
    | some k =>
      have hsp : Native.regSpClean base = true := by
        rcases base with ⟨b⟩
        cases b with
        | SP => rfl
        | reg x =>
          cases x with
          | X18 => cases k <;> exact False.elim (Bool.false_ne_true hc)
          | _ => rfl
      cases k <;> exact ⟨fun _ _ => rfl, regSpClean_setRegOrSp hsp s.regs _⟩

private theorem abiInv_addrLoad_all [Labels] {w : MemWidth} {src : AddrExpr}
    (hc : Native.addrClean src = true) (s : MachineData) (p : Std.Rco Int64)
    {k1 k2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (src.interpLoad (w := w) s p k1).All P1)
    (hk : ∀ v s', ArmNeonAbiInv s s' → (k1 v s').All P1 → (k2 v s').All P2) :
    (src.interpLoad (w := w) s p k2).All P2 := by
  dsimp only [AddrExpr.interpLoad] at h ⊢
  exact checkSP_all_inv h fun h1 =>
    load_all_inv h1 fun v h2 => hk v (src.eval s p).2 (addrClean_eval hc s p) h2

private theorem abiInv_addrStore_all [Labels] {w : MemWidth} {dst : AddrExpr}
    (hc : Native.addrClean dst = true) (s : MachineData) (p : Std.Rco Int64) (v : w.type)
    {k1 k2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (dst.interpStore (w := w) s p v k1).All P1)
    (hk : ∀ s', ArmNeonAbiInv s s' → (k1 s').All P1 → (k2 s').All P2) :
    (dst.interpStore (w := w) s p v k2).All P2 := by
  dsimp only [AddrExpr.interpStore] at h ⊢
  exact checkSP_all_inv h fun h1 =>
    store_all_inv h1 fun h2 => hk _ (addrClean_eval hc s p) h2

private theorem abiInv_addrOrLitLoad_all [Labels] {w : MemWidth} {src : AddrOrLit}
    (hc : (match src with | .addr a => Native.addrClean a | .lit _ => true) = true)
    (s : MachineData) (p : Std.Rco Int64)
    {k1 k2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (src.interpLoad (w := w) s p k1).All P1)
    (hk : ∀ v s', ArmNeonAbiInv s s' → (k1 v s').All P1 → (k2 v s').All P2) :
    (src.interpLoad (w := w) s p k2).All P2 := by
  cases src with
  | addr a => exact abiInv_addrLoad_all hc s p h hk
  | lit l =>
    cases l with
    | addr _ => exact load_all_inv h fun v h1 => hk v s (armNeonAbiInv_refl s) h1
    | pool _ => exact hk _ s (armNeonAbiInv_refl s) h

private theorem abiInv_unscaledLoad_all [Labels] {w : MemWidth} (src : UnscaledAddrExpr)
    (s : MachineData) (p : Std.Rco Int64)
    {k1 k2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (src.interpLoad (w := w) s p k1).All P1)
    (hk : ∀ v s', ArmNeonAbiInv s s' → (k1 v s').All P1 → (k2 v s').All P2) :
    (src.interpLoad (w := w) s p k2).All P2 := by
  dsimp only [UnscaledAddrExpr.interpLoad] at h ⊢
  exact unscaled_checkSP_all_inv h fun h1 => load_all_inv h1 fun v h2 =>
    hk v s (armNeonAbiInv_refl s) h2

private theorem abiInv_unscaledStore_all [Labels] {w : MemWidth} (dst : UnscaledAddrExpr)
    (s : MachineData) (p : Std.Rco Int64) (v : w.type)
    {k1 k2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (dst.interpStore (w := w) s p v k1).All P1)
    (hk : ∀ s', ArmNeonAbiInv s s' → (k1 s').All P1 → (k2 s').All P2) :
    (dst.interpStore (w := w) s p v k2).All P2 := by
  dsimp only [UnscaledAddrExpr.interpStore] at h ⊢
  exact unscaled_checkSP_all_inv h fun h1 => store_all_inv h1 fun h2 =>
    hk _ (armNeonAbiInv_refl s) h2

/-- Every `Native.dirClean` AArch64 directive strictly preserves full 128-bit `v8..v15` (`q8..q15`,
hence AAPCS64 `d8..d15`) and platform register `x18` in Kraken operational semantics. -/
private theorem dirClean_preserves_v8_15_x18 {d : Directive} (hc : Native.dirClean d = true) :
    DirPreserves ArmNeonAbiInv d := by
  intro _ s p next1 next2 jmp1 jmp2 P1 P2 hnext hjmp h
  cases d with
  | label _ => exact hnext s (armNeonAbiInv_refl s) h
  | byteArray _ | word _ _ => cases hc
  | instr ins =>
    rcases ins with ⟨w, op⟩
    dsimp only [Native.dirClean] at hc
    dsimp only [Directive.interp, Instr.interp, Effects.All] at h ⊢
    cases op with
    | NEON nop =>
      dsimp only [Native.opClean, Native.neonOpClean] at hc
      dsimp only [Operation.interp, NeonOp.interp] at h ⊢
      cases nop with
      | VLDR ww vt src =>
        simp only [Bool.and_eq_true] at hc
        cases ww <;>
          exact abiInv_addrLoad_all hc.2 s p h fun val s' hinv h1 =>
            hnext _ (armNeonAbiInv_trans _ s' _ hinv ⟨vregClean_set128 hc.1 s'.vregs _, rfl⟩) h1
      | VSTR ww vt dst =>
        cases ww <;>
          exact abiInv_addrStore_all hc s p _ h fun s' hinv h1 => hnext s' hinv h1
      | VLDUR ww vt src =>
        cases ww <;>
          exact abiInv_unscaledLoad_all src s p h fun val s' hinv h1 =>
            hnext _ (armNeonAbiInv_trans _ s' _ hinv ⟨vregClean_set128 hc s'.vregs _, rfl⟩) h1
      | VSTUR ww vt dst =>
        cases ww <;>
          exact abiInv_unscaledStore_all dst s p _ h fun s' hinv h1 => hnext s' hinv h1
      | VADD _ vd _ _ | VSUB _ vd _ _ | VBIT2 _ vd _ _ | VMVN vd _
      | FMOV_D_X vd _ | INS_D1_X vd _ | ZIP1_2D vd _ _ | BSL_16B vd _ _ =>
        exact hnext _ ⟨vregClean_set128 hc s.vregs _, rfl⟩ h
      | SHL_I _ vd _ _ | USHR_I _ vd _ _ | EXT_16B vd _ _ _ =>
        dsimp only [Operation.interp, NeonOp.interp] at h ⊢
        split at h
        · rename_i hok; simp only [hok, ↓reduceIte]
          exact hnext _ ⟨vregClean_set128 hc s.vregs _, rfl⟩ h
        · exact False.elim h
      | FMOV_X_D xd _ | UMOV_X_D1 xd _ =>
        exact hnext _ ⟨fun _ _ => rfl, regZrClean_setRegOrZr hc s.regs _⟩ h
      | UMOV_W_S xd _ _ =>
        dsimp only [Operation.interp, NeonOp.interp] at h ⊢
        split at h
        · rename_i hok; simp only [hok, ↓reduceIte]
          exact hnext _ ⟨fun _ _ => rfl, regZrClean_setRegOrZr hc s.regs _⟩ h
        · exact False.elim h
    | LDR dst src | LDRSW dst src =>
      simp only [Native.opClean, Bool.and_eq_true] at hc
      exact abiInv_addrOrLitLoad_all hc.2 s p h fun val s' hinv h1 =>
        hnext _ (armNeonAbiInv_trans _ s' _ hinv
          ⟨fun _ _ => rfl, regZrClean_setRegOrZr hc.1 s'.regs _⟩) h1
    | LDRB dst src | LDRSB dst src | LDRH dst src | LDRSH dst src =>
      simp only [Native.opClean, Bool.and_eq_true] at hc
      exact abiInv_addrLoad_all hc.2 s p h fun val s' hinv h1 =>
        hnext _ (armNeonAbiInv_trans _ s' _ hinv
          ⟨fun _ _ => rfl, regZrClean_setRegOrZr hc.1 s'.regs _⟩) h1
    | LDUR dst src | LDURB dst src | LDURSB dst src | LDURH dst src | LDURSH dst src
    | LDURSW dst src =>
      dsimp only [Native.opClean] at hc
      exact abiInv_unscaledLoad_all src s p h fun val s' hinv h1 =>
        hnext _ (armNeonAbiInv_trans _ s' _ hinv
          ⟨fun _ _ => rfl, regZrClean_setRegOrZr hc s'.regs _⟩) h1
    | STR _ dst | STRB _ dst | STRH _ dst =>
      dsimp only [Native.opClean] at hc
      exact abiInv_addrStore_all hc s p _ h fun s' hinv h1 => hnext s' hinv h1
    | STUR _ dst | STURB _ dst | STURH _ dst =>
      exact abiInv_unscaledStore_all dst s p _ h fun s' hinv h1 => hnext s' hinv h1
    | LDP dst1 dst2 src | LDPSW dst1 dst2 src =>
      simp only [Native.opClean, Bool.and_eq_true] at hc
      dsimp only [Operation.interp] at h ⊢
      refine checkSP_all_inv h fun h1 =>
        load_all_inv h1 fun val1 h2 =>
          load_all_inv h2 fun val2 h3 =>
            hnext _ (armNeonAbiInv_trans _ _ _ (addrClean_eval hc.2 s p)
              ⟨fun _ _ => rfl,
               (regZrClean_setRegOrZr hc.1.2 _ _).trans
                 (regZrClean_setRegOrZr hc.1.1 (src.eval s p).2.regs _)⟩) h3
    | STP _ _ dst =>
      dsimp only [Native.opClean] at hc
      dsimp only [Operation.interp] at h ⊢
      refine checkSP_all_inv h fun h1 =>
        store_all_inv h1 fun h2 =>
          store_all_inv h2 fun h3 =>
            hnext _ (addrClean_eval hc s p) h3
    | ADD_e d _ _ | SUB_e d _ _ | AND_i d _ _ | ORR_i d _ _ | EOR_i d _ _ =>
      dsimp only [Native.opClean] at hc
      exact hnext _ ⟨fun _ _ => rfl, regSpClean_setRegOrSp hc s.regs _⟩ h
    | ADD_s d _ _ | ADDS_e d _ _ | ADDS_s d _ _ | SUB_s d _ _ | SUBS_e d _ _ | SUBS_s d _ _
    | ADC d _ _ | ADCS d _ _ | SBC d _ _ | SBCS d _ _ | SDIV d _ _ | UDIV d _ _
    | MADD d _ _ _ | MSUB d _ _ _ | SMULH d _ _ | UMULH d _ _ | SMADDL d _ _ _ | UMADDL d _ _ _
    | SMSUBL d _ _ _ | UMSUBL d _ _ _ | AND_s d _ _ | ANDS_i d _ _ | ANDS_s d _ _
    | ORR_s d _ _ | ORN_s d _ _ | EOR_s d _ _ | EON_s d _ _ | BIC_s d _ _ | BICS_s d _ _
    | BFM d _ _ _ | SBFM d _ _ _ | UBFM d _ _ _ | CLZ d _ | CLS d _ | RBIT d _ | REV d _
    | REV16 d _ | REV32 d _ | EXTR d _ _ _ | MOVZ d _ _ | MOVK d _ _ | MOVN d _ _
    | LSLV d _ _ | LSRV d _ _ | ASRV d _ _ | RORV d _ _ | CSEL d _ _ _ | CSINC d _ _ _
    | CSINV d _ _ _ | CSNEG d _ _ _ | ADR d _ | ADRP d _ =>
      dsimp only [Native.opClean] at hc
      exact hnext _ ⟨fun _ _ => rfl, regZrClean_setRegOrZr hc s.regs _⟩ h
    | CCMP_reg _ _ _ _ | CCMP_imm _ _ _ _ | CCMN_reg _ _ _ _ | CCMN_imm _ _ _ _
    | NOP | PRFM _ _ =>
      exact hnext _ (armNeonAbiInv_refl s) h
    | B _ | BR _ | RET _ =>
      exact hjmp _ _ (armNeonAbiInv_refl s) h
    | BL _ | BLR _ =>
      exact hjmp _ _ ⟨fun _ _ => rfl, regZrClean_setRegOrZr (dst := RegOrZr.X30) rfl s.regs _⟩ h
    | B_cond _ _ | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ =>
      dsimp only [Operation.interp] at h ⊢
      split at h
      · rename_i hbr; simp only [hbr]; exact hjmp _ _ (armNeonAbiInv_refl s) h
      · rename_i hbr; simp only [hbr]; exact hnext _ (armNeonAbiInv_refl s) h

private theorem maskOutsideHost_getElem?_label {h : Host} {k len i : Nat} {l : Sym}
    (hget : (maskOutsideHost h k len).prog[i]? = some (.label l)) :
    h.prog[i]? = some (.label l) := by
  change (maskProgOutside h.layout.toSpec h.prog k len)[i]? = some (.label l) at hget
  rw [maskProgOutside_getElem?] at hget
  cases hp : h.prog[i]? with
  | none => rw [hp] at hget; cases hget
  | some d =>
    rw [hp, Option.map_some, Option.some.injEq] at hget
    cases d with
    | label l' =>
      have : maskDirOutside h.layout.toSpec k len i (.label l') = .label l' := by
        dsimp only [maskDirOutside]; split <;> rfl
      rw [this] at hget; cases hget; rfl
    | instr _ | byteArray _ | word _ _ =>
      dsimp only [maskDirOutside] at hget
      split at hget <;> cases hget

/-- Masking non-label directives outside `[k, k + len)` preserves `LabelsUnique`. -/
private theorem maskOutsideHost_labelsUnique (h : Host) {k len : Nat}
    (hu : armNeonTarget.LabelsUnique h) :
    armNeonTarget.LabelsUnique (maskOutsideHost h k len) :=
  fun _ _ _ h1 h2 =>
    hu _ _ _ (maskOutsideHost_getElem?_label h1) (maskOutsideHost_getElem?_label h2)

private theorem armNeon_d8_d15_preserved_mask {h : Host} {k : Nat} {code : List Directive}
    (hinf : code.IsInfixAt h.prog k) (hclean : Native.abiClean code = true)
    {s : MachineData} {hi : VReg → BitVec 384} {pc : Int64} {P : ArmNeonState → Prop}
    (hev : Eventually (armNeonStep (maskOutsideHost h k code.length)) P ⟨⟨s, hi⟩, pc⟩) :
    Eventually (step1 (@Host.exe h))
      (fun st' => P ⟨⟨st'.data, hi⟩, st'.pc⟩ ∧
        (∀ v ∈ armVecCalleeSaved, st'.data.vregs.get128 v = s.vregs.get128 v) ∧
        (∀ v ∈ armVecCalleeSaved,
          (st'.data.vregs.get128 v).take 64 = (s.vregs.get128 v).take 64) ∧
        st'.data.regs.getXReg .X18 = s.regs.getXReg .X18)
      ⟨s, pc⟩ := by
  have hmem : ∀ i, k ≤ i → i < k + code.length → ∀ d, h.prog[i]? = some d → d ∈ code := by
    intro i hi1 hi2 d hd
    have hget := List.isInfixAt_iff_getElem?.mp hinf (i - k) (by omega)
    rw [show k + (i - k) = i from by omega, hd] at hget
    cases hget
    exact List.getElem_mem (by omega)
  have hinv : ∀ i, k ≤ i → i < k + code.length → ∀ d, h.prog[i]? = some d →
      DirPreserves ArmNeonAbiInv d := fun i hi1 hi2 d hd =>
    dirClean_preserves_v8_15_x18 (Native.dirClean_of_mem hclean (hmem i hi1 hi2 d hd))
  have hnsent : ∀ i, k ≤ i → i < k + code.length → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false := fun i hi1 hi2 d hd => by
    have hdc := Native.dirClean_of_mem hclean (hmem i hi1 hi2 d hd)
    cases d with
    | byteArray _ => cases hdc
    | instr _ | label _ | word _ _ => rfl
  refine eventually_weaken _ _ _ _ ?_
    (eventually_step1_of_armNeon_maskOutsideHost armNeonAbiInv_refl armNeonAbiInv_trans
      hinv hnsent hev)
  rintro st' ⟨hp, hv, hx18⟩
  exact ⟨hp, hv, fun v hvm => congrArg (BitVec.take · 64) (hv v hvm), hx18⟩

private theorem armNeon_entry_mem {s : MachineData} {ra : Int64} {b : Nat} {P R : Mem 64 → Prop}
    (hmem : s.dmem =⋆ P ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆ R) :
    armNeonTarget.mach.mem ⟨s, fun _ => 0#384⟩ =⋆
      P ⋆ armNeonTarget.Entry
        (armNeonTarget.mach.getGpr ⟨s, fun _ => 0#384⟩ armNeonTarget.frame.sp) ra b ⋆ R := by
  refine sep_mono (fun _ => sep_mono_r fun _ h => ?_) hmem
  dsimp only [Target.Entry, armNeonTarget, armNeonFrameTarget, armNeonFramePreds, get]
  simp only [region_zero, Std.ExtHashMap.sep_emp]
  exact h

/-- **Phase-1 AAPCS64 `d8..d15` / `q8..q15` + `x18` Preservation & Concrete Kraken Projection**:
For ANY host-polymorphic `armNeonTarget.FnSpec` over an `abiClean` code slice `code` embedded at
`k` in an **arbitrary** `Host` `hh` (`LabelsUnique hh`), concrete unmodified Kraken `step1 hh.exe`
satisfies the full functional postcondition while strictly preserving:
* GPR callee-saved `x19..x29` and stack pointer `SP`,
* full 128-bit NEON callee-saved `v8..v15` (`q8..q15`),
* AAPCS64 lower 64-bit `d8..d15`, and
* platform register `x18`. -/
theorem armNeon_d8_d15_preserved [hh : Host] {k : Nat} {code : List Directive}
    {sym : Sym} {b nX : Nat} {as bs : List Ty} {spec : Spec as bs}
    (hinf : code.IsInfixAt hh.prog k) (hu : armNeonTarget.LabelsUnique hh)
    (hclean : Native.abiClean code = true)
    (hfn : ∀ hm : Host, code.IsInfixAt hm.prog k → armNeonTarget.LabelsUnique hm →
      armNeonTarget.FnSpec hm sym spec b nX)
    {args : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hspec : spec args m Q (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : armNeonTarget.ArgsIn args ⟨s, fun _ => 0#384⟩)
    (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (∀ v ∈ armVecCalleeSaved, st.data.vregs.get128 v = s.vregs.get128 v) ∧
        (∀ v ∈ armVecCalleeSaved,
          (st.data.vregs.get128 v).take 64 = (s.vregs.get128 v).take 64) ∧
        st.data.regs.getXReg .X18 = s.regs.getXReg .X18 ∧
        ∃ rets m', Q rets m' ∧ armNeonTarget.RetsIn rets ⟨st.data, fun _ => 0#384⟩ ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆ R))
      ⟨s, Labels.label! sym⟩ := by
  have hra' : armNeonTarget.frameSpec.raReg ⟨s, fun _ => 0#384⟩ ra := by
    change s.regs.X30.toBitVec = ra.toBitVec
    rw [hra]; rfl
  have hfnm := hfn (maskOutsideHost hh k code.length)
    (maskOutsideHost_infix hh hinf) (maskOutsideHost_labelsUnique hh hu)
  have hev0 := hfnm args m Q (fun _ _ _ _ => False) hspec ⟨s, fun _ => 0#384⟩ ra R
    hargs hra' hsp (armNeon_entry_mem hmem)
  have hlab : hostLabel (maskOutsideHost hh k code.length) sym = Labels.label! sym :=
    maskOutsideHost_labelAddr hh k code.length sym
  change Eventually (armNeonStep (maskOutsideHost hh k code.length)) _
    ⟨⟨s, fun _ => 0#384⟩, hostLabel (maskOutsideHost hh k code.length) sym⟩ at hev0
  rw [hlab] at hev0
  refine eventually_weaken _ _ _ _ ?_
    (armNeon_d8_d15_preserved_mask (h := hh) (k := k) (code := code) hinf hclean hev0)
  rintro st ⟨(⟨hpc, rets, m', hQ, hrets, ⟨hcs, hsp'⟩, hm'⟩ | ⟨_, _, _, _, hX, _⟩),
      hq8, hd8, hx18⟩
  · refine ⟨hpc, fun r hr => ?_, ?_, hq8, hd8, hx18, rets, m', hQ, hrets, ?_⟩
    · have := hcs (.reg r) (by simp at hr ⊢; omega)
      exact UInt64.toBitVec_inj.mp this
    · have : get st.data .SP = get s .SP := by simpa [armFrame] using hsp'
      exact UInt64.toBitVec_inj.mp this
    · simp only [Target.Exit, get, Nat.add_zero] at hm'; exact hm'
  · exact hX.elim

end LeanQbe.T.Arm64
