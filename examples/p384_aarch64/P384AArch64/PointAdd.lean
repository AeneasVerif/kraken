import P384AArch64.PointAddAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open P384.FragTactics
open P384.InstrRules
open P384.CommonFrags
open P384.FieldAddSub (slice_getElem? slice_of_slice callSpec_eq_of_getElem?)
open P384.PointCommon
open P384.PointDouble (JacIn JacOut double_shortcut_spec limbs6_word0)

namespace P384.PointAdd

/-! ### Unified 5-mode aliasing abstraction for `ecp_nistz384_point_add(r, a, b)` -/

inductive AddMode where
  | disjoint -- r, a, b all disjoint
  | r_eq_a   -- r = a, b disjoint
  | r_eq_b   -- r = b, a disjoint
  | a_eq_b   -- a = b, r disjoint
  | all_eq   -- r = a = b
  deriving DecidableEq

def AddMode.rEqA : AddMode → Bool
  | .r_eq_a | .all_eq => true
  | _ => false

def AddMode.ValidPtrs (m : AddMode) (dst p1 p2 : BitVec 64) (raw1 raw2 : RawJacobianPoint) : Prop :=
  match m with
  | .disjoint => True
  | .r_eq_a   => dst = p1
  | .r_eq_b   => dst = p2
  | .a_eq_b   => p1 = p2 ∧ raw1 = raw2
  | .all_eq   => dst = p1 ∧ p1 = p2 ∧ raw1 = raw2

abbrev AddIn (m : AddMode) (dst p1 p2 : BitVec 64) (raw1 raw2 old : RawJacobianPoint) : DataMem → Prop :=
  match m with
  | .disjoint => JacAt p1 raw1 ⋆ JacAt p2 raw2 ⋆ JacAt dst old
  | .r_eq_a   => JacAt dst raw1 ⋆ JacAt p2 raw2
  | .r_eq_b   => JacAt p1 raw1 ⋆ JacAt dst raw2
  | .a_eq_b   => JacAt p1 raw1 ⋆ JacAt dst old
  | .all_eq   => JacAt dst raw1

abbrev AddOut (m : AddMode) (dst p1 p2 : BitVec 64) (raw1 raw2 out : RawJacobianPoint) : DataMem → Prop :=
  match m with
  | .disjoint => JacAt p1 raw1 ⋆ JacAt p2 raw2 ⋆ JacAt dst out
  | .r_eq_a   => JacAt dst out ⋆ JacAt p2 raw2
  | .r_eq_b   => JacAt p1 raw1 ⋆ JacAt dst out
  | .a_eq_b   => JacAt p1 raw1 ⋆ JacAt dst out
  | .all_eq   => JacAt dst out

abbrev AddCoordIn (m : AddMode) (dst p1 p2 : BitVec 64) (v1 v2 old : Limbs6) : DataMem → Prop :=
  match m with
  | .disjoint => Limbs6At p1 v1 ⋆ Limbs6At p2 v2 ⋆ Limbs6At dst old
  | .r_eq_a   => Limbs6At dst v1 ⋆ Limbs6At p2 v2
  | .r_eq_b   => Limbs6At p1 v1 ⋆ Limbs6At dst v2
  | .a_eq_b   => Limbs6At p1 v1 ⋆ Limbs6At dst old
  | .all_eq   => Limbs6At dst v1

abbrev AddCoordOut (m : AddMode) (dst p1 p2 : BitVec 64) (v1 v2 out : Limbs6) : DataMem → Prop :=
  match m with
  | .disjoint => Limbs6At p1 v1 ⋆ Limbs6At p2 v2 ⋆ Limbs6At dst out
  | .r_eq_a   => Limbs6At dst out ⋆ Limbs6At p2 v2
  | .r_eq_b   => Limbs6At p1 v1 ⋆ Limbs6At dst out
  | .a_eq_b   => Limbs6At p1 v1 ⋆ Limbs6At dst out
  | .all_eq   => Limbs6At dst out

abbrev AddCoordKeep (m : AddMode) (p1 p2 : BitVec 64) (v1 v2 : Limbs6) : DataMem → Prop :=
  match m with
  | .disjoint => Limbs6At p1 v1 ⋆ Limbs6At p2 v2
  | .r_eq_a   => Limbs6At p2 v2
  | .r_eq_b   => Limbs6At p1 v1
  | .a_eq_b   => Limbs6At p1 v1
  | .all_eq   => emp

abbrev AddCoordOld (m : AddMode) (v1 v2 old : Limbs6) : Limbs6 :=
  match m with
  | .disjoint | .a_eq_b => old
  | .r_eq_a | .all_eq => v1
  | .r_eq_b => v2

abbrev AddDoubleFrame (m : AddMode) (p2 : BitVec 64) (raw2 : RawJacobianPoint) : DataMem → Prop :=
  match m with
  | .disjoint | .r_eq_a => JacAt p2 raw2
  | .r_eq_b | .a_eq_b | .all_eq => emp

private theorem addIn_split (m : AddMode) (dst p1 p2 : BitVec 64) (raw1 raw2 old : RawJacobianPoint) :
    AddIn m dst p1 p2 raw1 raw2 old =
      AddCoordIn m dst p1 p2 raw1.X raw2.X old.X ⋆
      AddCoordIn m (dst + 48#64) (p1 + 48#64) (p2 + 48#64) raw1.Y raw2.Y old.Y ⋆
      AddCoordIn m (dst + 96#64) (p1 + 96#64) (p2 + 96#64) raw1.Z raw2.Z old.Z := by
  cases m <;> dsimp only [AddIn, AddCoordIn, JacAt] <;> ac_rfl

private theorem addOut_split (m : AddMode) (dst p1 p2 : BitVec 64) (raw1 raw2 out : RawJacobianPoint) :
    AddOut m dst p1 p2 raw1 raw2 out =
      (Limbs6At dst out.X ⋆ AddCoordKeep m p1 p2 raw1.X raw2.X) ⋆
      (Limbs6At (dst + 48#64) out.Y ⋆ AddCoordKeep m (p1 + 48#64) (p2 + 48#64) raw1.Y raw2.Y) ⋆
      (Limbs6At (dst + 96#64) out.Z ⋆ AddCoordKeep m (p1 + 96#64) (p2 + 96#64) raw1.Z raw2.Z) := by
  cases m <;> dsimp only [AddOut, AddCoordKeep, JacAt] <;> (try simp only [sep_emp]) <;> ac_rfl

abbrev AddCoordRest1 (m : AddMode) (dst p2 : BitVec 64) (v2 ov : Limbs6) : DataMem → Prop :=
  match m with
  | .disjoint => Limbs6At p2 v2 ⋆ Limbs6At dst ov
  | .r_eq_a   => Limbs6At p2 v2
  | .r_eq_b   => Limbs6At dst v2
  | .a_eq_b   => Limbs6At dst ov
  | .all_eq   => emp

abbrev AddCoordRest2 (m : AddMode) (dst p1 : BitVec 64) (v1 ov : Limbs6) : DataMem → Prop :=
  match m with
  | .disjoint => Limbs6At p1 v1 ⋆ Limbs6At dst ov
  | .r_eq_a   => Limbs6At dst v1
  | .r_eq_b   => Limbs6At p1 v1
  | .a_eq_b   => Limbs6At dst ov
  | .all_eq   => emp

private theorem addCoordIn_read1 {m : AddMode} {dst p1 p2 off : BitVec 64}
    {raw1 raw2 : RawJacobianPoint} {v1 v2 ov : Limbs6} {mem : DataMem} {R : DataMem → Prop}
    (hv : m.ValidPtrs dst p1 p2 raw1 raw2)
    (h : mem =⋆ AddCoordIn m (dst + off) (p1 + off) (p2 + off) v1 v2 ov ⋆ R) :
    mem =⋆ Limbs6At (p1 + off) v1 ⋆ (AddCoordRest1 m (dst + off) (p2 + off) v2 ov ⋆ R) := by
  cases m
  · dsimp only [AddCoordIn, AddCoordRest1] at h ⊢; ecancel using h
  · dsimp only [AddMode.ValidPtrs] at hv; rw [hv] at h; dsimp only [AddCoordIn, AddCoordRest1] at h ⊢; ecancel using h
  · dsimp only [AddCoordIn, AddCoordRest1] at h ⊢; ecancel using h
  · dsimp only [AddCoordIn, AddCoordRest1] at h ⊢; ecancel using h
  · rcases hv with ⟨h1, _, _⟩; rw [h1] at h; dsimp only [AddCoordIn, AddCoordRest1] at h ⊢; simp only [emp_sep]; exact h

private theorem addCoordIn_read2 {m : AddMode} {dst p1 p2 off : BitVec 64}
    {raw1 raw2 : RawJacobianPoint} {v1 v2 ov : Limbs6} {mem : DataMem} {R : DataMem → Prop}
    (hv : m.ValidPtrs dst p1 p2 raw1 raw2)
    (h : mem =⋆ AddCoordIn m (dst + off) (p1 + off) (p2 + off) v1 v2 ov ⋆ R)
    (heq_v : raw1 = raw2 → v1 = v2) :
    mem =⋆ Limbs6At (p2 + off) v2 ⋆ (AddCoordRest2 m (dst + off) (p1 + off) v1 ov ⋆ R) := by
  cases m
  · dsimp only [AddCoordIn, AddCoordRest2] at h ⊢; ecancel using h
  · dsimp only [AddCoordIn, AddCoordRest2] at h ⊢; ecancel using h
  · dsimp only [AddMode.ValidPtrs] at hv; rw [hv] at h; dsimp only [AddCoordIn, AddCoordRest2] at h ⊢; ecancel using h
  · rcases hv with ⟨h12, hr⟩; rw [h12, heq_v hr] at h; dsimp only [AddCoordIn, AddCoordRest2] at h ⊢; ecancel using h
  · rcases hv with ⟨h1, h2, hr⟩; rw [h1, h2, heq_v hr] at h; dsimp only [AddCoordIn, AddCoordRest2] at h ⊢; simp only [emp_sep]; exact h

private theorem addCoordIn_read1_zero {m : AddMode} {dst p1 p2 : BitVec 64}
    {raw1 raw2 : RawJacobianPoint} {v1 v2 ov : Limbs6} {mem : DataMem} {R : DataMem → Prop}
    (hv : m.ValidPtrs dst p1 p2 raw1 raw2)
    (h : mem =⋆ AddCoordIn m dst p1 p2 v1 v2 ov ⋆ R) :
    mem =⋆ Limbs6At p1 v1 ⋆ (AddCoordRest1 m dst p2 v2 ov ⋆ R) := by
  have h' : mem =⋆ AddCoordIn m (dst + 0#64) (p1 + 0#64) (p2 + 0#64) v1 v2 ov ⋆ R := by
    simp only [BitVec.add_zero]; exact h
  have hr := addCoordIn_read1 (off := 0#64) hv h'
  simp only [BitVec.add_zero] at hr; exact hr

private theorem addCoordIn_read2_zero {m : AddMode} {dst p1 p2 : BitVec 64}
    {raw1 raw2 : RawJacobianPoint} {v1 v2 ov : Limbs6} {mem : DataMem} {R : DataMem → Prop}
    (hv : m.ValidPtrs dst p1 p2 raw1 raw2)
    (h : mem =⋆ AddCoordIn m dst p1 p2 v1 v2 ov ⋆ R)
    (heq_v : raw1 = raw2 → v1 = v2) :
    mem =⋆ Limbs6At p2 v2 ⋆ (AddCoordRest2 m dst p1 v1 ov ⋆ R) := by
  have h' : mem =⋆ AddCoordIn m (dst + 0#64) (p1 + 0#64) (p2 + 0#64) v1 v2 ov ⋆ R := by
    simp only [BitVec.add_zero]; exact h
  have hr := addCoordIn_read2 (off := 0#64) hv h' heq_v
  simp only [BitVec.add_zero] at hr; exact hr

private theorem addCoordIn_write_ready {m : AddMode} {dst p1 p2 : BitVec 64}
    {v1 v2 ov : Limbs6} {mem : DataMem} {R : DataMem → Prop}
    (h : mem =⋆ AddCoordIn m dst p1 p2 v1 v2 ov ⋆ R) :
    mem =⋆ Limbs6At dst (AddCoordOld m v1 v2 ov) ⋆ AddCoordKeep m p1 p2 v1 v2 ⋆ R := by
  cases m
  · dsimp only [AddCoordIn, AddCoordOld, AddCoordKeep] at h ⊢; ecancel using h
  · dsimp only [AddCoordIn, AddCoordOld, AddCoordKeep] at h ⊢; ecancel using h
  · dsimp only [AddCoordIn, AddCoordOld, AddCoordKeep] at h ⊢; ecancel using h
  · dsimp only [AddCoordIn, AddCoordOld, AddCoordKeep] at h ⊢; ecancel using h
  · dsimp only [AddCoordIn, AddCoordOld, AddCoordKeep] at h ⊢; simp only [sep_emp]; exact h

private theorem addIn_to_jacIn (m : AddMode) (dst p1 p2 : BitVec 64) (raw1 raw2 old : RawJacobianPoint) :
    AddIn m dst p1 p2 raw1 raw2 old =
      JacIn m.rEqA dst p1 raw1 (if m = .r_eq_b then raw2 else old) ⋆ AddDoubleFrame m p2 raw2 := by
  cases m <;> simp only [AddIn, JacIn, AddMode.rEqA, AddDoubleFrame,
    Bool.false_eq_true, reduceCtorEq, ↓reduceIte, sep_emp] <;> ac_rfl

private theorem jacOut_to_addOut (m : AddMode) (dst p1 p2 : BitVec 64) (raw1 raw2 raw3 : RawJacobianPoint) :
    JacOut m.rEqA dst p1 raw1 raw3 ⋆ AddDoubleFrame m p2 raw2 =
      AddOut m dst p1 p2 raw1 raw2 raw3 := by
  cases m <;> simp only [AddOut, JacOut, AddMode.rEqA, AddDoubleFrame,
    Bool.false_eq_true, ↓reduceIte, sep_emp] <;> ac_rfl

/-! ### 15-instruction `.Ladd_double` vs `.Ladd_proceed` branch-condition helper -/

private theorem step_point_add_cond {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (h0  : prog[k]?      = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X17) .W64, 0, .LSL⟩⟩))
    (h1  : prog[k + 1]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X19) .W64) (.low (.reg .X19) .W64) ⟨.low (.reg .X20) .W64, 0, .LSL⟩⟩))
    (h2  : prog[k + 2]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X21) .W64) (.low (.reg .X21) .W64) ⟨.low (.reg .X22) .W64, 0, .LSL⟩⟩))
    (h3  : prog[k + 3]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X19) .W64, 0, .LSL⟩⟩))
    (h4  : prog[k + 4]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X21) .W64, 0, .LSL⟩⟩))
    (h5  : prog[k + 5]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low (.reg .X4) .W64) ⟨.low (.reg .X5) .W64, 0, .LSL⟩⟩))
    (h6  : prog[k + 6]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X12) .W64) (.low (.reg .X6) .W64) ⟨.low (.reg .X7) .W64, 0, .LSL⟩⟩))
    (h7  : prog[k + 7]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X14) .W64) (.low (.reg .X8) .W64) ⟨.low (.reg .X9) .W64, 0, .LSL⟩⟩))
    (h8  : prog[k + 8]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low (.reg .X10) .W64) ⟨.low (.reg .X12) .W64, 0, .LSL⟩⟩))
    (h9  : prog[k + 9]?  = some (.instr ⟨.W64, .ORR_s (.low (.reg .X10) .W64) (.low (.reg .X10) .W64) ⟨.low (.reg .X14) .W64, 0, .LSL⟩⟩))
    (h10 : prog[k + 10]? = some (.instr ⟨.W64, .ORN_s (.low (.reg .X11) .W64) (.low .XZR .W64) ⟨.low (.reg .X27) .W64, 0, .LSL⟩⟩))
    (h11 : prog[k + 11]? = some (.instr ⟨.W64, .ORN_s (.low (.reg .X12) .W64) (.low .XZR .W64) ⟨.low (.reg .X28) .W64, 0, .LSL⟩⟩))
    (h12 : prog[k + 12]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X11) .W64, 0, .LSL⟩⟩))
    (h13 : prog[k + 13]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X12) .W64, 0, .LSL⟩⟩))
    (h14 : prog[k + 14]? = some (.instr ⟨.W64, .ORR_s (.low (.reg .X16) .W64) (.low (.reg .X16) .W64) ⟨.low (.reg .X10) .W64, 0, .LSL⟩⟩))
    {s : MachineData} {H Rval : Limbs6} {p1z p2z : Bool} {post : @Post MachineState}
    (hH : RegLimbs s.regs = H) (hR : ArgLimbs s.regs = Rval)
    (h27 : s.regs.X27.toBitVec = if !p1z then 0xffffffffffffffff#64 else 0#64)
    (h28 : s.regs.X28.toBitVec = if !p2z then 0xffffffffffffffff#64 else 0#64)
    (hk : ∀ g : Reg64s,
      (g.X16.toBitVec = 0#64 ↔ (H = .zero ∧ Rval = .zero ∧ p1z = false ∧ p2z = false)) →
      ArgLimbs g = Rval → g.SP = s.regs.SP →
      g.X24 = s.regs.X24 → g.X25 = s.regs.X25 → g.X26 = s.regs.X26 →
      g.X27 = s.regs.X27 → g.X28 = s.regs.X28 → g.X29 = s.regs.X29 →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with regs := g }, prog.toExecutable.addrOf (k + 15)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hH0 : s.regs.X16.toBitVec = H.l0 := by rw [← hH]; rfl
  have hH1 : s.regs.X17.toBitVec = H.l1 := by rw [← hH]; rfl
  have hH2 : s.regs.X19.toBitVec = H.l2 := by rw [← hH]; rfl
  have hH3 : s.regs.X20.toBitVec = H.l3 := by rw [← hH]; rfl
  have hH4 : s.regs.X21.toBitVec = H.l4 := by rw [← hH]; rfl
  have hH5 : s.regs.X22.toBitVec = H.l5 := by rw [← hH]; rfl
  have hR0 : s.regs.X4.toBitVec = Rval.l0 := by rw [← hR]; rfl
  have hR1 : s.regs.X5.toBitVec = Rval.l1 := by rw [← hR]; rfl
  have hR2 : s.regs.X6.toBitVec = Rval.l2 := by rw [← hR]; rfl
  have hR3 : s.regs.X7.toBitVec = Rval.l3 := by rw [← hR]; rfl
  have hR4 : s.regs.X8.toBitVec = Rval.l4 := by rw [← hR]; rfl
  have hR5 : s.regs.X9.toBitVec = Rval.l5 := by rw [← hR]; rfl
  refine step_orr_rr h0 ?_; refine step_orr_rr h1 ?_; refine step_orr_rr h2 ?_
  refine step_orr_rr h3 ?_; refine step_orr_rr h4 ?_
  refine step_orr_rr h5 ?_; refine step_orr_rr h6 ?_; refine step_orr_rr h7 ?_
  refine step_orr_rr h8 ?_; refine step_orr_rr h9 ?_
  refine step_orn_rr h10 ?_; refine step_orn_rr h11 ?_
  refine step_orr_rr h12 ?_; refine step_orr_rr h13 ?_; refine step_orr_rr h14 ?_
  refine hk _ ?_
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact hR)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
    (by simp_xreg_fast)
  simp_xreg_fast; dsimp only [Reg64s.getXReg]
  rw [hH0, hH1, hH2, hH3, hH4, hH5, hR0, hR1, hR2, hR3, hR4, hR5, h27, h28]
  have hnot1 : (0#64 ||| ~~~(if !p1z then 0xffffffffffffffff#64 else 0#64)) =
      if p1z then 0xffffffffffffffff#64 else 0#64 := by cases p1z <;> decide
  have hnot2 : (0#64 ||| ~~~(if !p2z then 0xffffffffffffffff#64 else 0#64)) =
      if p2z then 0xffffffffffffffff#64 else 0#64 := by cases p2z <;> decide
  rw [hnot1, hnot2]
  have horH : ((H.l0 ||| H.l1) ||| (H.l2 ||| H.l3)) ||| (H.l4 ||| H.l5) =
      H.l0 ||| H.l1 ||| H.l2 ||| H.l3 ||| H.l4 ||| H.l5 := by simp only [BitVec.or_assoc]
  have horR : ((Rval.l0 ||| Rval.l1) ||| (Rval.l2 ||| Rval.l3)) ||| (Rval.l4 ||| Rval.l5) =
      Rval.l0 ||| Rval.l1 ||| Rval.l2 ||| Rval.l3 ||| Rval.l4 ||| Rval.l5 := by simp only [BitVec.or_assoc]
  rw [horH, horR]
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff,
      EccAlgebra.limbs6_or64_eq_zero_iff, EccAlgebra.limbs6_or64_eq_zero_iff]
  cases p1z <;> cases p2z <;> simp [and_assoc, and_left_comm, and_comm]

/-! ### Top-level unified AAPCS64 specification for `ecp_nistz384_point_add` (720B stack) -/

set_option maxHeartbeats 1600000 in
theorem ecp_nistz384_point_add_spec_general {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k k_dbl : Nat}
    (hk : (prog.drop k).take Asm.ecp_nistz384_point_add.length = Asm.ecp_nistz384_point_add)
    (hk_dbl : (prog.drop k_dbl).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_add" ∈ Kraken.Program.labels prog}
    (hlbl_proceed : L.label? ".Ladd_proceed" = some (prog.toExecutable.addrOf (k + 114)))
    (hlbl_dbl : L.label? ".Ldouble_shortcut" = some (prog.toExecutable.addrOf (k_dbl + 9)))
    (ops : FieldOps (L := L) (prog := prog))
    [Fact p.Prime]
    (mode : AddMode) (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint)
    (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t =>
        JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        mode.ValidPtrs t.regs.X0.toBitVec t.regs.X1.toBitVec t.regs.X2.toBitVec raw1 raw2 ∧
        AAPCS64.Call 720
          (AddIn mode t.regs.X0.toBitVec t.regs.X1.toBitVec t.regs.X2.toBitVec raw1 raw2 old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint,
        JacobianRep raw3 (P + Q) ∧
        FullRet 720
          (AddOut mode t.regs.X0.toBitVec t.regs.X1.toBitVec t.regs.X2.toBitVec raw1 raw2 raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") hmem_entry L := by
  rw [callSpec_eq_of_getElem? (slice_getElem? hk (i := 0) rfl)]
  rintro t ⟨hrep1, hrep2, hptr, hsp, hlr, hmem⟩
  have hX1c : raw1.X.Canonical := hrep1.1
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  have hX2c : raw2.X.Canonical := hrep2.1
  have hY2c : raw2.Y.Canonical := hrep2.2.1
  have hZ2c : raw2.Z.Canonical := hrep2.2.2.1
  let sp0 := t.regs.SP.toBitVec
  let fp := sp0 - 96#64
  let sp := sp0 - 720#64
  let dst := t.regs.X0.toBitVec
  let p1 := t.regs.X1.toBitVec
  let p2 := t.regs.X2.toBitVec
  let p1z : Bool := decide (raw1.Z = .zero)
  let p2z : Bool := decide (raw2.Z = .zero)
  let m27 : BitVec 64 := if !p1z then 0xffffffffffffffff#64 else 0#64
  let m28 : BitVec 64 := if !p2z then 0xffffffffffffffff#64 else 0#64
  let Ssave := Save96At fp t.regs.X29.toBitVec t.regs.X30.toBitVec
      t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
      t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec t.regs.X26.toBitVec
      t.regs.X27.toBitVec t.regs.X28.toBitVec
  let CX := AddCoordIn mode dst p1 p2 raw1.X raw2.X old.X
  let CY := AddCoordIn mode (dst + 48#64) (p1 + 48#64) (p2 + 48#64) raw1.Y raw2.Y old.Y
  let CZ := AddCoordIn mode (dst + 96#64) (p1 + 96#64) (p2 + 96#64) raw1.Z raw2.Z old.Z
  let Base := CX ⋆ CY ⋆ CZ ⋆ R
  rw [show (720 : Nat) = 624 + 96 from rfl, reserve_split_frame 624 96 sp0 (by omega)] at hmem
  -- Offset 0: label
  refine step_label (slice_getElem? hk (i := 0) rfl) ?_
  -- Offsets 1..7: save96Prologue
  refine step_fragment_slice (k := k + 1) (k' := k + 8)
    (save96Prologue_spec L (Owned 624 sp ⋆ AddIn mode dst p1 p2 raw1 raw2 old ⋆ R))
    ⟨hsp, by dsimp only [sp, sp0]; ecancel using hmem⟩ ?_ rfl
    (slice_of_slice hk (off := 1) (sub := save96Prologue) rfl (by decide))
  rintro s1 ⟨hr1, hv1, hm1⟩
  change s1.dmem =⋆ Ssave ⋆ (Owned 624 sp ⋆ AddIn mode dst p1 p2 raw1 raw2 old ⋆ R) at hm1
  -- Unpack 624B scratch into Owned 48 sp + 12 scratch slots (sp+48 .. sp+576)
  rw [owned_624_split, addIn_split] at hm1
  rcases owned48_to_limbs6 (a := sp + 48#64)  (by ecancel using hm1) with ⟨sc48,  ha1⟩
  rcases owned48_to_limbs6 (a := sp + 96#64)  (by ecancel using ha1) with ⟨sc96,  ha2⟩
  rcases owned48_to_limbs6 (a := sp + 144#64) (by ecancel using ha2) with ⟨sc144, ha3⟩
  rcases owned48_to_limbs6 (a := sp + 192#64) (by ecancel using ha3) with ⟨sc192, ha4⟩
  rcases owned48_to_limbs6 (a := sp + 240#64) (by ecancel using ha4) with ⟨sc240, ha5⟩
  rcases owned48_to_limbs6 (a := sp + 288#64) (by ecancel using ha5) with ⟨sc288, ha6⟩
  rcases owned48_to_limbs6 (a := sp + 336#64) (by ecancel using ha6) with ⟨sc336, ha7⟩
  rcases owned48_to_limbs6 (a := sp + 384#64) (by ecancel using ha7) with ⟨sc384, ha8⟩
  rcases owned48_to_limbs6 (a := sp + 432#64) (by ecancel using ha8) with ⟨sc432, ha9⟩
  rcases owned48_to_limbs6 (a := sp + 480#64) (by ecancel using ha9) with ⟨sc480, ha10⟩
  rcases owned48_to_limbs6 (a := sp + 528#64) (by ecancel using ha10) with ⟨sc528, ha11⟩
  rcases owned48_to_limbs6 (a := sp + 576#64) (by ecancel using ha11) with ⟨sc576, hm_init⟩
  have hsp_sub : (s1.regs.SP.toBitVec - (624 : Int64).toBitVec) = sp := by
    rw [hr1]; dsimp only [sp, sp0]; simp_xreg_fast
    rw [show (624 : Int64).toBitVec = 624#64 from rfl]; bv_omega
  have hsp_al : sp.toNat % 16 = 0 := aligned16_sub hsp (by decide)
  have hfp_al : fp.toNat % 16 = 0 := aligned16_sub hsp (by decide)
  -- Helper read lemmas on Base for p1/p2 coordinates
  have read1X : ∀ {m : DataMem} {F : DataMem → Prop}, (m =⋆ Base ⋆ F) →
      m =⋆ Limbs6At p1 raw1.X ⋆ (AddCoordRest1 mode dst p2 raw2.X old.X ⋆ (CY ⋆ CZ ⋆ R ⋆ F)) := by
    intro m F h; exact addCoordIn_read1_zero hptr (by dsimp only [Base, CX] at h; ecancel using h)
  have read1Y : ∀ {m : DataMem} {F : DataMem → Prop}, (m =⋆ Base ⋆ F) →
      m =⋆ Limbs6At (p1 + 48#64) raw1.Y ⋆ (AddCoordRest1 mode (dst + 48#64) (p2 + 48#64) raw2.Y old.Y ⋆ (CX ⋆ CZ ⋆ R ⋆ F)) := by
    intro m F h; exact addCoordIn_read1 (off := 48#64) hptr (by dsimp only [Base, CY] at h; ecancel using h)
  have read1Z : ∀ {m : DataMem} {F : DataMem → Prop}, (m =⋆ Base ⋆ F) →
      m =⋆ Limbs6At (p1 + 96#64) raw1.Z ⋆ (AddCoordRest1 mode (dst + 96#64) (p2 + 96#64) raw2.Z old.Z ⋆ (CX ⋆ CY ⋆ R ⋆ F)) := by
    intro m F h; exact addCoordIn_read1 (off := 96#64) hptr (by dsimp only [Base, CZ] at h; ecancel using h)
  have read2X : ∀ {m : DataMem} {F : DataMem → Prop}, (m =⋆ Base ⋆ F) →
      m =⋆ Limbs6At p2 raw2.X ⋆ (AddCoordRest2 mode dst p1 raw1.X old.X ⋆ (CY ⋆ CZ ⋆ R ⋆ F)) := by
    intro m F h; exact addCoordIn_read2_zero hptr (by dsimp only [Base, CX] at h; ecancel using h) (fun hr => by rw [hr])
  have read2Y : ∀ {m : DataMem} {F : DataMem → Prop}, (m =⋆ Base ⋆ F) →
      m =⋆ Limbs6At (p2 + 48#64) raw2.Y ⋆ (AddCoordRest2 mode (dst + 48#64) (p1 + 48#64) raw1.Y old.Y ⋆ (CX ⋆ CZ ⋆ R ⋆ F)) := by
    intro m F h; exact addCoordIn_read2 (off := 48#64) hptr (by dsimp only [Base, CY] at h; ecancel using h) (fun hr => by rw [hr])
  have read2Z : ∀ {m : DataMem} {F : DataMem → Prop}, (m =⋆ Base ⋆ F) →
      m =⋆ Limbs6At (p2 + 96#64) raw2.Z ⋆ (AddCoordRest2 mode (dst + 96#64) (p1 + 96#64) raw1.Z old.Z ⋆ (CX ⋆ CY ⋆ R ⋆ F)) := by
    intro m F h; exact addCoordIn_read2 (off := 96#64) hptr (by dsimp only [Base, CZ] at h; ecancel using h) (fun hr => by rw [hr])
  -- Offset 8: sub sp, sp, #624
  refine step_sub_imm (k := k + 8) (slice_getElem? hk (i := 8) rfl) ?_
  -- Offsets 9..11: ldp x4..x9, [x2, #96..#128] (raw2.Z)
  have hm_Z2 := read2Z (by dsimp only [Base, CX, CY, CZ]; ecancel using hm_init)
  refine step_ldp6_reg (k := k + 9)
    (slice_getElem? hk (i := 9) rfl) (slice_getElem? hk (i := 10) rfl) (slice_getElem? hk (i := 11) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw2.Z)
    (by dsimp only [Reg64s.getXReg]
        rw [hr1]; simp_xreg_fast
        simp only [show (96 : Int64).toBitVec = 96#64 from rfl]; dsimp only [p2] at hm_Z2; exact hm_Z2) ?_
  -- Offsets 12..14: mov x24,x0; mov x25,x1; mov x26,x2
  refine step_orr_rr (k := k + 12) (slice_getElem? hk (i := 12) rfl) ?_
  refine step_orr_rr (k := k + 13) (slice_getElem? hk (i := 13) rfl) ?_
  refine step_orr_rr (k := k + 14) (slice_getElem? hk (i := 14) rfl) ?_
  -- Offsets 15..21: step_nonzero_mask6 (dst := .X28) => x28 = mask(!decide(raw2.Z = .zero))
  refine step_nonzero_mask6 (k := k + 15) (dst := .X28)
    (slice_getElem? hk (i := 15) rfl) (slice_getElem? hk (i := 16) rfl)
    (slice_getElem? hk (i := 17) rfl) (slice_getElem? hk (i := 18) rfl)
    (slice_getElem? hk (i := 19) rfl) (slice_getElem? hk (i := 20) rfl)
    (slice_getElem? hk (i := 21) rfl) (by simp)
    (x := raw2.Z) (by dsimp only [ArgLimbs]; simp_xreg_fast)
    fun g1 _ hg1_28 hg1_arg hg1_sp hg1_o => ?_
  have hg1_sp' : g1.SP.toBitVec = sp := by
    rw [hg1_sp]; simp_xreg_fast; exact hsp_sub
  have hg1_24 : g1.X24.toBitVec = dst := by
    have := hg1_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; simp [dst]
  have hg1_25 : g1.X25.toBitVec = p1 := by
    have := hg1_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; simp [p1]
  have hg1_26 : g1.X26.toBitVec = p2 := by
    have := hg1_o .X26 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; simp [p2]
  have hg1_29 : g1.X29.toBitVec = fp := by
    have := hg1_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this
    simp_xreg_fast at this; rw [this, hr1]; simp_xreg_fast; rfl
  -- Offset 22: add x0, sp, #336
  refine step_add_imm (k := k + 22) (slice_getElem? hk (i := 22) rfl) ?_
  -- Offset 23: bl __ecp_nistz384_sqr_mont => Z2Z2 = raw2.Z^2 at [sp+336]
  refine ops.call_sqr_mont (k := k + 23) (slice_getElem? hk (i := 23) rfl) hZ2c
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact hg1_arg)
    (old := sc336)
    (by simp_xreg_fast; rw [hg1_sp']
        simp only [show (336 : Int64).toBitVec = 336#64 from rfl]; ecancel using hm_init)
    fun Z2Z2 s2 hZ2Z2c hZ2Z2m _ hZ2Z2sav hm2 => ?_
  rcases hZ2Z2sav with ⟨_, hsp2, h24_2, h25_2, h26_2, _, h28_2, h29_2, _, hv2⟩
  (try dsimp only at hsp2 h24_2 h25_2 h26_2 h28_2 h29_2 hv2 hm2); simp_xreg_fast at hsp2 h24_2 h25_2 h26_2 h28_2 h29_2 hv2 hm2
  have hsp2' : s2.regs.SP.toBitVec = sp := by rw [hsp2, hg1_sp']
  have h24_2' : s2.regs.X24.toBitVec = dst := by rw [h24_2, hg1_24]
  have h25_2' : s2.regs.X25.toBitVec = p1 := by rw [h25_2, hg1_25]
  have h26_2' : s2.regs.X26.toBitVec = p2 := by rw [h26_2, hg1_26]
  have h28_2' : s2.regs.X28.toBitVec = m28 := by rw [h28_2]; exact hg1_28
  have h29_2' : s2.regs.X29.toBitVec = fp := by rw [h29_2, hg1_29]
  rw [hg1_sp', show (336 : Int64).toBitVec = 336#64 from rfl] at hm2
  -- Offsets 24..26: ldp x4..x9, [x25, #96..#128] (raw1.Z)
  have hm2_Z1 := read1Z (by dsimp only [Base, CX, CY, CZ]; ecancel using hm2)
  refine step_ldp6_reg (k := k + 24)
    (slice_getElem? hk (i := 24) rfl) (slice_getElem? hk (i := 25) rfl) (slice_getElem? hk (i := 26) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw1.Z)
    (by dsimp only [Reg64s.getXReg]; rw [h25_2', show (96 : Int64).toBitVec = 96#64 from rfl]; exact hm2_Z1) ?_
  -- Offsets 27..33: step_nonzero_mask6 (dst := .X27) => x27 = mask(!decide(raw1.Z = .zero))
  refine step_nonzero_mask6 (k := k + 27) (dst := .X27)
    (slice_getElem? hk (i := 27) rfl) (slice_getElem? hk (i := 28) rfl)
    (slice_getElem? hk (i := 29) rfl) (slice_getElem? hk (i := 30) rfl)
    (slice_getElem? hk (i := 31) rfl) (slice_getElem? hk (i := 32) rfl)
    (slice_getElem? hk (i := 33) rfl) (by simp)
    (x := raw1.Z) (by dsimp only [ArgLimbs]; simp_xreg_fast)
    fun g3 _ hg3_27 hg3_arg hg3_sp hg3_o => ?_
  have hg3_sp' : g3.SP.toBitVec = sp := by rw [hg3_sp]; simp_xreg_fast; exact hsp2'
  have hg3_24 : g3.X24.toBitVec = dst := by have := hg3_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h24_2']
  have hg3_25 : g3.X25.toBitVec = p1 := by have := hg3_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h25_2']
  have hg3_26 : g3.X26.toBitVec = p2 := by have := hg3_o .X26 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h26_2']
  have hg3_28 : g3.X28.toBitVec = m28 := by have := hg3_o .X28 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h28_2']
  have hg3_29 : g3.X29.toBitVec = fp := by have := hg3_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; simp_xreg_fast at this; rw [this, h29_2']
  -- Offset 34: add x0, sp, #240
  refine step_add_imm (k := k + 34) (slice_getElem? hk (i := 34) rfl) ?_
  -- Offset 35: bl __ecp_nistz384_sqr_mont => Z1Z1 = raw1.Z^2 at [sp+240]
  refine ops.call_sqr_mont (k := k + 35) (slice_getElem? hk (i := 35) rfl) hZ1c
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact hg3_arg)
    (old := sc240)
    (by simp_xreg_fast; rw [hg3_sp']
        simp only [show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm2)
    fun Z1Z1 s3 hZ1Z1c hZ1Z1m _ hZ1Z1sav hm3 => ?_
  rcases hZ1Z1sav with ⟨_, hsp3, h24_3, h25_3, h26_3, h27_3, h28_3, h29_3, _, hv3⟩
  (try dsimp only at hsp3 h24_3 h25_3 h26_3 h27_3 h28_3 h29_3 hv3 hm3); simp_xreg_fast at hsp3 h24_3 h25_3 h26_3 h27_3 h28_3 h29_3 hv3 hm3
  have hsp3' : s3.regs.SP.toBitVec = sp := by rw [hsp3, hg3_sp']
  have h24_3' : s3.regs.X24.toBitVec = dst := by rw [h24_3, hg3_24]
  have h25_3' : s3.regs.X25.toBitVec = p1 := by rw [h25_3, hg3_25]
  have h26_3' : s3.regs.X26.toBitVec = p2 := by rw [h26_3, hg3_26]
  have h27_3' : s3.regs.X27.toBitVec = m27 := by rw [h27_3]; exact hg3_27
  have h28_3' : s3.regs.X28.toBitVec = m28 := by rw [h28_3, hg3_28]
  have h29_3' : s3.regs.X29.toBitVec = fp := by rw [h29_3, hg3_29]
  rw [hg3_sp', show (240 : Int64).toBitVec = 240#64 from rfl] at hm3
  -- Offset 36: ldr x3, [x26, #96] (raw2.Z.l0)
  have hm3_Z2 := read2Z (by dsimp only [Base, CX, CY, CZ]; ecancel using hm3)
  refine step_ldr_reg (k := k + 36) (slice_getElem? hk (i := 36) rfl) (val := raw2.Z.l0)
    (by dsimp only [Reg64s.getXReg]; rw [h26_3', show (96 : Int64).toBitVec = 96#64 from rfl]; exact limbs6_word0 hm3_Z2) ?_
  -- Offsets 37..39: ldp x4..x9, [sp+336] (Z2Z2)
  refine step_ldp6_sp (k := k + 37)
    (slice_getElem? hk (i := 37) rfl) (slice_getElem? hk (i := 38) rfl) (slice_getElem? hk (i := 39) rfl)
    (by simp_xreg_fast; rw [hsp3']; exact hsp_al) (x := Z2Z2)
    (by simp_xreg_fast; rw [hsp3', show (336 : Int64).toBitVec = 336#64 from rfl]; ecancel using hm3) ?_
  -- Offset 40: add x2, x26, #96; Offset 41: add x0, sp, #528
  refine step_add_imm (k := k + 40) (slice_getElem? hk (i := 40) rfl) ?_
  refine step_add_imm (k := k + 41) (slice_getElem? hk (i := 41) rfl) ?_
  -- Offset 42: bl __ecp_nistz384_mul_mont => Z23 = Z2Z2 * raw2.Z at [sp+528]
  refine ops.call_mul_mont (k := k + 42) (slice_getElem? hk (i := 42) rfl) hZ2Z2c hZ2c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp3']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) sc288 ⋆ Limbs6At (sp + 336#64) Z2Z2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Limbs6At (sp + 528#64) sc528 ⋆
      Limbs6At (sp + 576#64) sc576 ⋆ Ssave ⋆ Base)
    (old := sc528)
    (by simp_xreg_fast; rw [hsp3']; dsimp only [Base, CX, CY, CZ]; ecancel using hm3)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h26_3', show (96 : Int64).toBitVec = 96#64 from rfl]
        exact read2Z (by ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp3', show (528 : Int64).toBitVec = 528#64 from rfl]; ecancel using hm)
    fun Z23 s4 hZ23c hZ23m _ hZ23sav hm4 => ?_
  rcases hZ23sav with ⟨⟨_, hsp4, h24_4, h25_4, h26_4, h27_4, h28_4, h29_4, _, hv4⟩, _⟩
  (try dsimp only at hsp4 h24_4 h25_4 h26_4 h27_4 h28_4 h29_4 hv4 hm4); simp_xreg_fast at hsp4 h24_4 h25_4 h26_4 h27_4 h28_4 h29_4 hv4 hm4
  have hsp4' : s4.regs.SP.toBitVec = sp := by rw [hsp4]; simp_xreg_fast; exact hsp3'
  have h24_4' : s4.regs.X24.toBitVec = dst := by rw [h24_4]; simp_xreg_fast; exact h24_3'
  have h25_4' : s4.regs.X25.toBitVec = p1 := by rw [h25_4]; simp_xreg_fast; exact h25_3'
  have h26_4' : s4.regs.X26.toBitVec = p2 := by rw [h26_4]; simp_xreg_fast; exact h26_3'
  have h27_4' : s4.regs.X27.toBitVec = m27 := by rw [h27_4]; simp_xreg_fast; exact h27_3'
  have h28_4' : s4.regs.X28.toBitVec = m28 := by rw [h28_4]; simp_xreg_fast; exact h28_3'
  have h29_4' : s4.regs.X29.toBitVec = fp := by rw [h29_4]; simp_xreg_fast; exact h29_3'
  rw [hsp3', show (528 : Int64).toBitVec = 528#64 from rfl] at hm4
  -- Offset 43: ldr x3, [x25, #96] (raw1.Z.l0)
  have hm4_Z1 := read1Z (by ecancel using hm4)
  refine step_ldr_reg (k := k + 43) (slice_getElem? hk (i := 43) rfl) (val := raw1.Z.l0)
    (by dsimp only [Reg64s.getXReg]; rw [h25_4', show (96 : Int64).toBitVec = 96#64 from rfl]; exact limbs6_word0 hm4_Z1) ?_
  -- Offsets 44..46: ldp x4..x9, [sp+240] (Z1Z1)
  refine step_ldp6_sp (k := k + 44)
    (slice_getElem? hk (i := 44) rfl) (slice_getElem? hk (i := 45) rfl) (slice_getElem? hk (i := 46) rfl)
    (by simp_xreg_fast; rw [hsp4']; exact hsp_al) (x := Z1Z1)
    (by simp_xreg_fast; rw [hsp4', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm4) ?_
  -- Offset 47: add x2, x25, #96; Offset 48: add x0, sp, #576
  refine step_add_imm (k := k + 47) (slice_getElem? hk (i := 47) rfl) ?_
  refine step_add_imm (k := k + 48) (slice_getElem? hk (i := 48) rfl) ?_
  -- Offset 49: bl __ecp_nistz384_mul_mont => Z13 = Z1Z1 * raw1.Z at [sp+576]
  refine ops.call_mul_mont (k := k + 49) (slice_getElem? hk (i := 49) rfl) hZ1Z1c hZ1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp4']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) sc288 ⋆ Limbs6At (sp + 336#64) Z2Z2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Limbs6At (sp + 528#64) Z23 ⋆
      Limbs6At (sp + 576#64) sc576 ⋆ Ssave ⋆ Base)
    (old := sc576)
    (by simp_xreg_fast; rw [hsp4']; ecancel using hm4)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_4', show (96 : Int64).toBitVec = 96#64 from rfl]
        exact read1Z (by ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp4', show (576 : Int64).toBitVec = 576#64 from rfl]; ecancel using hm)
    fun Z13 s5 hZ13c hZ13m _ hZ13sav hm5 => ?_
  rcases hZ13sav with ⟨⟨_, hsp5, h24_5, h25_5, h26_5, h27_5, h28_5, h29_5, _, hv5⟩, _⟩
  (try dsimp only at hsp5 h24_5 h25_5 h26_5 h27_5 h28_5 h29_5 hv5 hm5); simp_xreg_fast at hsp5 h24_5 h25_5 h26_5 h27_5 h28_5 h29_5 hv5 hm5
  have hsp5' : s5.regs.SP.toBitVec = sp := by rw [hsp5]; simp_xreg_fast; exact hsp4'
  have h24_5' : s5.regs.X24.toBitVec = dst := by rw [h24_5]; simp_xreg_fast; exact h24_4'
  have h25_5' : s5.regs.X25.toBitVec = p1 := by rw [h25_5]; simp_xreg_fast; exact h25_4'
  have h26_5' : s5.regs.X26.toBitVec = p2 := by rw [h26_5]; simp_xreg_fast; exact h26_4'
  have h27_5' : s5.regs.X27.toBitVec = m27 := by rw [h27_5]; simp_xreg_fast; exact h27_4'
  have h28_5' : s5.regs.X28.toBitVec = m28 := by rw [h28_5]; simp_xreg_fast; exact h28_4'
  have h29_5' : s5.regs.X29.toBitVec = fp := by rw [h29_5]; simp_xreg_fast; exact h29_4'
  rw [hsp4', show (576 : Int64).toBitVec = 576#64 from rfl] at hm5
  -- Offset 50: ldr x3, [x25, #48] (raw1.Y.l0)
  have hm5_Y1 := read1Y (by ecancel using hm5)
  refine step_ldr_reg (k := k + 50) (slice_getElem? hk (i := 50) rfl) (val := raw1.Y.l0)
    (by dsimp only [Reg64s.getXReg]; rw [h25_5', show (48 : Int64).toBitVec = 48#64 from rfl]; exact limbs6_word0 hm5_Y1) ?_
  -- Offsets 51..56: step_ldr6_sp x4..x9, [sp+528..568] (Z23)
  refine step_ldr6_sp (k := k + 51)
    (slice_getElem? hk (i := 51) rfl) (slice_getElem? hk (i := 52) rfl)
    (slice_getElem? hk (i := 53) rfl) (slice_getElem? hk (i := 54) rfl)
    (slice_getElem? hk (i := 55) rfl) (slice_getElem? hk (i := 56) rfl)
    (by simp_xreg_fast; rw [hsp5']; exact hsp_al) (x := Z23)
    (by simp_xreg_fast; rw [hsp5', show (528 : Int64).toBitVec = 528#64 from rfl]; ecancel using hm5) ?_
  -- Offset 57: add x2, x25, #48; Offset 58: add x0, sp, #528
  refine step_add_imm (k := k + 57) (slice_getElem? hk (i := 57) rfl) ?_
  refine step_add_imm (k := k + 58) (slice_getElem? hk (i := 58) rfl) ?_
  -- Offset 59: bl __ecp_nistz384_mul_mont => S1 = Z23 * raw1.Y at [sp+528]
  refine ops.call_mul_mont (k := k + 59) (slice_getElem? hk (i := 59) rfl) hZ23c hY1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp5']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) sc288 ⋆ Limbs6At (sp + 336#64) Z2Z2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Limbs6At (sp + 528#64) Z23 ⋆
      Limbs6At (sp + 576#64) Z13 ⋆ Ssave ⋆ Base)
    (old := Z23)
    (by simp_xreg_fast; rw [hsp5']; ecancel using hm5)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h25_5', show (48 : Int64).toBitVec = 48#64 from rfl]
        exact read1Y (by ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp5', show (528 : Int64).toBitVec = 528#64 from rfl]; ecancel using hm)
    fun S1 s6 hS1c hS1m _ hS1sav hm6 => ?_
  rcases hS1sav with ⟨⟨_, hsp6, h24_6, h25_6, h26_6, h27_6, h28_6, h29_6, _, hv6⟩, _⟩
  (try dsimp only at hsp6 h24_6 h25_6 h26_6 h27_6 h28_6 h29_6 hv6 hm6); simp_xreg_fast at hsp6 h24_6 h25_6 h26_6 h27_6 h28_6 h29_6 hv6 hm6
  have hsp6' : s6.regs.SP.toBitVec = sp := by rw [hsp6]; simp_xreg_fast; exact hsp5'
  have h24_6' : s6.regs.X24.toBitVec = dst := by rw [h24_6]; simp_xreg_fast; exact h24_5'
  have h25_6' : s6.regs.X25.toBitVec = p1 := by rw [h25_6]; simp_xreg_fast; exact h25_5'
  have h26_6' : s6.regs.X26.toBitVec = p2 := by rw [h26_6]; simp_xreg_fast; exact h26_5'
  have h27_6' : s6.regs.X27.toBitVec = m27 := by rw [h27_6]; simp_xreg_fast; exact h27_5'
  have h28_6' : s6.regs.X28.toBitVec = m28 := by rw [h28_6]; simp_xreg_fast; exact h28_5'
  have h29_6' : s6.regs.X29.toBitVec = fp := by rw [h29_6]; simp_xreg_fast; exact h29_5'
  rw [hsp5', show (528 : Int64).toBitVec = 528#64 from rfl] at hm6
  -- Offset 60: ldr x3, [x26, #48] (raw2.Y.l0)
  have hm6_Y2 := read2Y (by ecancel using hm6)
  refine step_ldr_reg (k := k + 60) (slice_getElem? hk (i := 60) rfl) (val := raw2.Y.l0)
    (by dsimp only [Reg64s.getXReg]; rw [h26_6', show (48 : Int64).toBitVec = 48#64 from rfl]; exact limbs6_word0 hm6_Y2) ?_
  -- Offsets 61..66: step_ldr6_sp x4..x9, [sp+576..616] (Z13)
  refine step_ldr6_sp (k := k + 61)
    (slice_getElem? hk (i := 61) rfl) (slice_getElem? hk (i := 62) rfl)
    (slice_getElem? hk (i := 63) rfl) (slice_getElem? hk (i := 64) rfl)
    (slice_getElem? hk (i := 65) rfl) (slice_getElem? hk (i := 66) rfl)
    (by simp_xreg_fast; rw [hsp6']; exact hsp_al) (x := Z13)
    (by simp_xreg_fast; rw [hsp6', show (576 : Int64).toBitVec = 576#64 from rfl]; ecancel using hm6) ?_
  -- Offset 67: add x2, x26, #48; Offset 68: add x0, sp, #576
  refine step_add_imm (k := k + 67) (slice_getElem? hk (i := 67) rfl) ?_
  refine step_add_imm (k := k + 68) (slice_getElem? hk (i := 68) rfl) ?_
  -- Offset 69: bl __ecp_nistz384_mul_mont => S2 = Z13 * raw2.Y at [sp+576]
  refine ops.call_mul_mont (k := k + 69) (slice_getElem? hk (i := 69) rfl) hZ13c hY2c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp6']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) sc288 ⋆ Limbs6At (sp + 336#64) Z2Z2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Limbs6At (sp + 528#64) S1 ⋆
      Limbs6At (sp + 576#64) Z13 ⋆ Ssave ⋆ Base)
    (old := Z13)
    (by simp_xreg_fast; rw [hsp6']; ecancel using hm6)
    (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
        rw [h26_6', show (48 : Int64).toBitVec = 48#64 from rfl]
        exact read2Y (by ecancel using hm))
    (by intro m hm; simp_xreg_fast
        rw [hsp6', show (576 : Int64).toBitVec = 576#64 from rfl]; ecancel using hm)
    fun S2 s7 hS2c hS2m hS2reg hS2sav hm7 => ?_
  rcases hS2sav with ⟨⟨_, hsp7, h24_7, h25_7, h26_7, h27_7, h28_7, h29_7, _, hv7⟩, _⟩
  (try dsimp only at hsp7 h24_7 h25_7 h26_7 h27_7 h28_7 h29_7 hv7 hm7); simp_xreg_fast at hsp7 h24_7 h25_7 h26_7 h27_7 h28_7 h29_7 hv7 hm7
  have hsp7' : s7.regs.SP.toBitVec = sp := by rw [hsp7]; simp_xreg_fast; exact hsp6'
  have h24_7' : s7.regs.X24.toBitVec = dst := by rw [h24_7]; simp_xreg_fast; exact h24_6'
  have h25_7' : s7.regs.X25.toBitVec = p1 := by rw [h25_7]; simp_xreg_fast; exact h25_6'
  have h26_7' : s7.regs.X26.toBitVec = p2 := by rw [h26_7]; simp_xreg_fast; exact h26_6'
  have h27_7' : s7.regs.X27.toBitVec = m27 := by rw [h27_7]; simp_xreg_fast; exact h27_6'
  have h28_7' : s7.regs.X28.toBitVec = m28 := by rw [h28_7]; simp_xreg_fast; exact h28_6'
  have h29_7' : s7.regs.X29.toBitVec = fp := by rw [h29_7]; simp_xreg_fast; exact h29_6'
  rw [hsp6', show (576 : Int64).toBitVec = 576#64 from rfl] at hm7
  -- Offset 70: add x2, sp, #528
  refine step_add_imm (k := k + 70) (slice_getElem? hk (i := 70) rfl) ?_
  -- Offset 71: ldr x3, [sp, #336] (Z2Z2.l0)
  refine step_ldr_sp (k := k + 71) (slice_getElem? hk (i := 71) rfl)
    (by simp_xreg_fast; rw [hsp7']; exact hsp_al) (val := Z2Z2.l0)
    (by simp_xreg_fast; rw [hsp7', show (336 : Int64).toBitVec = 336#64 from rfl]
        exact limbs6_word0 (by ecancel using hm7)) ?_
  -- Offsets 72..74: ldp x4..x9, [x25, #0..#32] (raw1.X)
  have hm7_X1 := read1X (by ecancel using hm7)
  refine step_ldp6_reg (k := k + 72)
    (slice_getElem? hk (i := 72) rfl) (slice_getElem? hk (i := 73) rfl) (slice_getElem? hk (i := 74) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw1.X)
    (by dsimp only [Reg64s.getXReg]; simp_xreg_fast
        rw [h25_7', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact hm7_X1) ?_
  -- Offset 75: add x0, sp, #288
  refine step_add_imm (k := k + 75) (slice_getElem? hk (i := 75) rfl) ?_
  -- Offset 76: bl __ecp_nistz384_sub_from => Rval = S2 - S1 at [sp+288] (preserves x3 = Z2Z2.l0, ArgLimbs = raw1.X!)
  refine ops.call_sub_from (k := k + 76) (slice_getElem? hk (i := 76) rfl) hS2c hS1c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hS2reg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) sc288 ⋆ Limbs6At (sp + 336#64) Z2Z2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Limbs6At (sp + 528#64) S1 ⋆
      Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
    (old := sc288)
    (by ecancel using hm7)
    (by intro m hm; simp_xreg_fast
        rw [hsp7', show (528 : Int64).toBitVec = 528#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp7', show (288 : Int64).toBitVec = 288#64 from rfl]; ecancel using hm)
    fun Rval s8 hRc hRm _ hRsav hm8 => ?_
  rcases hRsav with ⟨⟨_, hsp8, h24_8, h25_8, h26_8, h27_8, h28_8, h29_8, _, hv8⟩,
      h3_8, h4_8, h5_8, h6_8, h7_8, h8_8, h9_8⟩
  (try dsimp only at hsp8 h24_8 h25_8 h26_8 h27_8 h28_8 h29_8 hv8 h3_8 h4_8 h5_8 h6_8 h7_8 h8_8 h9_8 hm8); simp_xreg_fast at hsp8 h24_8 h25_8 h26_8 h27_8 h28_8 h29_8 hv8 h3_8 h4_8 h5_8 h6_8 h7_8 h8_8 h9_8 hm8
  have hsp8' : s8.regs.SP.toBitVec = sp := by rw [hsp8]; simp_xreg_fast; exact hsp7'
  have h24_8' : s8.regs.X24.toBitVec = dst := by rw [h24_8]; simp_xreg_fast; exact h24_7'
  have h25_8' : s8.regs.X25.toBitVec = p1 := by rw [h25_8]; simp_xreg_fast; exact h25_7'
  have h26_8' : s8.regs.X26.toBitVec = p2 := by rw [h26_8]; simp_xreg_fast; exact h26_7'
  have h27_8' : s8.regs.X27.toBitVec = m27 := by rw [h27_8]; simp_xreg_fast; exact h27_7'
  have h28_8' : s8.regs.X28.toBitVec = m28 := by rw [h28_8]; simp_xreg_fast; exact h28_7'
  have h29_8' : s8.regs.X29.toBitVec = fp := by rw [h29_8]; simp_xreg_fast; exact h29_7'
  have h3_8' : s8.regs.X3.toBitVec = Z2Z2.l0 := by rw [h3_8]; simp_xreg_fast
  have harg8 : ArgLimbs s8.regs = raw1.X := by
    dsimp only [ArgLimbs]; rw [h4_8, h5_8, h6_8, h7_8, h8_8, h9_8]; simp_xreg_fast
  rw [hsp7', show (288 : Int64).toBitVec = 288#64 from rfl] at hm8
  -- Offset 77: add x2, sp, #336; Offset 78: add x0, sp, #432
  refine step_add_imm (k := k + 77) (slice_getElem? hk (i := 77) rfl) ?_
  refine step_add_imm (k := k + 78) (slice_getElem? hk (i := 78) rfl) ?_
  -- Offset 79: bl __ecp_nistz384_mul_mont => U1 = raw1.X * Z2Z2 at [sp+432]
  refine ops.call_mul_mont (k := k + 79) (slice_getElem? hk (i := 79) rfl) hX1c hZ2Z2c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp8']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg8)
    (by simp_xreg_fast; exact h3_8')
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) Z2Z2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) sc432 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Limbs6At (sp + 528#64) S1 ⋆
      Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
    (old := sc432)
    (by simp_xreg_fast; rw [hsp8']; ecancel using hm8)
    (by intro m hm; simp_xreg_fast
        rw [hsp8', show (336 : Int64).toBitVec = 336#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp8', show (432 : Int64).toBitVec = 432#64 from rfl]; ecancel using hm)
    fun U1 s9 hU1c hU1m _ hU1sav hm9 => ?_
  rcases hU1sav with ⟨⟨_, hsp9, h24_9, h25_9, h26_9, h27_9, h28_9, h29_9, _, hv9⟩, _⟩
  (try dsimp only at hsp9 h24_9 h25_9 h26_9 h27_9 h28_9 h29_9 hv9 hm9); simp_xreg_fast at hsp9 h24_9 h25_9 h26_9 h27_9 h28_9 h29_9 hv9 hm9
  have hsp9' : s9.regs.SP.toBitVec = sp := by rw [hsp9, hsp8']
  have h24_9' : s9.regs.X24.toBitVec = dst := by rw [h24_9, h24_8']
  have h25_9' : s9.regs.X25.toBitVec = p1 := by rw [h25_9, h25_8']
  have h26_9' : s9.regs.X26.toBitVec = p2 := by rw [h26_9, h26_8']
  have h27_9' : s9.regs.X27.toBitVec = m27 := by rw [h27_9, h27_8']
  have h28_9' : s9.regs.X28.toBitVec = m28 := by rw [h28_9, h28_8']
  have h29_9' : s9.regs.X29.toBitVec = fp := by rw [h29_9, h29_8']
  rw [hsp8', show (432 : Int64).toBitVec = 432#64 from rfl] at hm9
  -- Offset 80: ldr x3, [sp, #240] (Z1Z1.l0)
  refine step_ldr_sp (k := k + 80) (slice_getElem? hk (i := 80) rfl)
    (by rw [hsp9']; exact hsp_al) (val := Z1Z1.l0)
    (by rw [hsp9', show (240 : Int64).toBitVec = 240#64 from rfl]; exact limbs6_word0 (by ecancel using hm9)) ?_
  -- Offsets 81..83: ldp x4..x9, [x26, #0..#32] (raw2.X)
  have hm9_X2 := read2X (by ecancel using hm9)
  refine step_ldp6_reg (k := k + 81)
    (slice_getElem? hk (i := 81) rfl) (slice_getElem? hk (i := 82) rfl) (slice_getElem? hk (i := 83) rfl)
    (by decide) (by decide) (by decide) (by decide) (x := raw2.X)
    (by dsimp only [Reg64s.getXReg]; simp_xreg_fast
        rw [h26_9', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact hm9_X2) ?_
  -- Offset 84: add x2, sp, #240; Offset 85: add x0, sp, #480
  refine step_add_imm (k := k + 84) (slice_getElem? hk (i := 84) rfl) ?_
  refine step_add_imm (k := k + 85) (slice_getElem? hk (i := 85) rfl) ?_
  -- Offset 86: bl __ecp_nistz384_mul_mont => U2 = raw2.X * Z1Z1 at [sp+480]
  refine ops.call_mul_mont (k := k + 86) (slice_getElem? hk (i := 86) rfl) hX2c hZ1Z1c
    (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp9']; exact hsp_al)
    (by dsimp only [ArgLimbs]; simp_xreg_fast)
    (by simp_xreg_fast)
    (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) Z2Z2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) sc480 ⋆ Limbs6At (sp + 528#64) S1 ⋆
      Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
    (old := sc480)
    (by simp_xreg_fast; rw [hsp9']; ecancel using hm9)
    (by intro m hm; simp_xreg_fast
        rw [hsp9', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp9', show (480 : Int64).toBitVec = 480#64 from rfl]; ecancel using hm)
    fun U2 s10 hU2c hU2m hU2reg hU2sav hm10 => ?_
  rcases hU2sav with ⟨⟨_, hsp10, h24_10, h25_10, h26_10, h27_10, h28_10, h29_10, _, hv10⟩, _⟩
  (try dsimp only at hsp10 h24_10 h25_10 h26_10 h27_10 h28_10 h29_10 hv10 hm10); simp_xreg_fast at hsp10 h24_10 h25_10 h26_10 h27_10 h28_10 h29_10 hv10 hm10
  have hsp10' : s10.regs.SP.toBitVec = sp := by rw [hsp10]; simp_xreg_fast; exact hsp9'
  have h24_10' : s10.regs.X24.toBitVec = dst := by rw [h24_10]; simp_xreg_fast; exact h24_9'
  have h25_10' : s10.regs.X25.toBitVec = p1 := by rw [h25_10]; simp_xreg_fast; exact h25_9'
  have h26_10' : s10.regs.X26.toBitVec = p2 := by rw [h26_10]; simp_xreg_fast; exact h26_9'
  have h27_10' : s10.regs.X27.toBitVec = m27 := by rw [h27_10]; simp_xreg_fast; exact h27_9'
  have h28_10' : s10.regs.X28.toBitVec = m28 := by rw [h28_10]; simp_xreg_fast; exact h28_9'
  have h29_10' : s10.regs.X29.toBitVec = fp := by rw [h29_10]; simp_xreg_fast; exact h29_9'
  rw [hsp9', show (480 : Int64).toBitVec = 480#64 from rfl] at hm10
  -- Offset 87: add x2, sp, #432
  refine step_add_imm (k := k + 87) (slice_getElem? hk (i := 87) rfl) ?_
  -- Offsets 88..90: ldp x4..x9, [sp+288] (Rval)
  refine step_ldp6_sp (k := k + 88)
    (slice_getElem? hk (i := 88) rfl) (slice_getElem? hk (i := 89) rfl) (slice_getElem? hk (i := 90) rfl)
    (by simp_xreg_fast; rw [hsp10']; exact hsp_al) (x := Rval)
    (by simp_xreg_fast; rw [hsp10', show (288 : Int64).toBitVec = 288#64 from rfl]
        ecancel using hm10) ?_
  -- Offset 91: add x0, sp, #192
  refine step_add_imm (k := k + 91) (slice_getElem? hk (i := 91) rfl) ?_
  -- Offset 92: bl __ecp_nistz384_sub_from => H = U2 - U1 at [sp+192] (preserves ArgLimbs = Rval!)
  refine ops.call_sub_from (k := k + 92) (slice_getElem? hk (i := 92) rfl) hU2c hU1c
    (by dsimp only [RegLimbs]; simp_xreg_fast; exact hU2reg)
    (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
      Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) sc192 ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
      Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) Z2Z2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
      Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
      Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
    (old := sc192)
    (by ecancel using hm10)
    (by intro m hm; simp_xreg_fast
        rw [hsp10', show (432 : Int64).toBitVec = 432#64 from rfl]; ecancel using hm)
    (by intro m hm; simp_xreg_fast
        rw [hsp10', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm)
    fun H s11 hHc hHm hHreg hHsav hm11 => ?_
  rcases hHsav with ⟨⟨_, hsp11, h24_11, h25_11, h26_11, h27_11, h28_11, h29_11, _, hv11⟩,
      _, h4_11, h5_11, h6_11, h7_11, h8_11, h9_11⟩
  (try dsimp only at hsp11 h24_11 h25_11 h26_11 h27_11 h28_11 h29_11 hv11 h4_11 h5_11 h6_11 h7_11 h8_11 h9_11 hm11); simp_xreg_fast at hsp11 h24_11 h25_11 h26_11 h27_11 h28_11 h29_11 hv11 h4_11 h5_11 h6_11 h7_11 h8_11 h9_11 hm11
  have hsp11' : s11.regs.SP.toBitVec = sp := by rw [hsp11]; simp_xreg_fast; exact hsp10'
  have h24_11' : s11.regs.X24.toBitVec = dst := by rw [h24_11]; simp_xreg_fast; exact h24_10'
  have h25_11' : s11.regs.X25.toBitVec = p1 := by rw [h25_11]; simp_xreg_fast; exact h25_10'
  have h26_11' : s11.regs.X26.toBitVec = p2 := by rw [h26_11]; simp_xreg_fast; exact h26_10'
  have h27_11' : s11.regs.X27.toBitVec = m27 := by rw [h27_11]; simp_xreg_fast; exact h27_10'
  have h28_11' : s11.regs.X28.toBitVec = m28 := by rw [h28_11]; simp_xreg_fast; exact h28_10'
  have h29_11' : s11.regs.X29.toBitVec = fp := by rw [h29_11]; simp_xreg_fast; exact h29_10'
  have harg11 : ArgLimbs s11.regs = Rval := by
    dsimp only [ArgLimbs]; rw [h4_11, h5_11, h6_11, h7_11, h8_11, h9_11]; simp_xreg_fast
  rw [hsp10', show (192 : Int64).toBitVec = 192#64 from rfl] at hm11
  -- Offsets 93..107: step_point_add_cond
  refine step_point_add_cond (k := k + 93)
    (slice_getElem? hk (i := 93) rfl) (slice_getElem? hk (i := 94) rfl)
    (slice_getElem? hk (i := 95) rfl) (slice_getElem? hk (i := 96) rfl)
    (slice_getElem? hk (i := 97) rfl) (slice_getElem? hk (i := 98) rfl)
    (slice_getElem? hk (i := 99) rfl) (slice_getElem? hk (i := 100) rfl)
    (slice_getElem? hk (i := 101) rfl) (slice_getElem? hk (i := 102) rfl)
    (slice_getElem? hk (i := 103) rfl) (slice_getElem? hk (i := 104) rfl)
    (slice_getElem? hk (i := 105) rfl) (slice_getElem? hk (i := 106) rfl)
    (slice_getElem? hk (i := 107) rfl)
    hHreg harg11 h27_11' h28_11'
    fun gc hcond hgc_arg hgc_sp hgc_24 hgc_25 hgc_26 hgc_27 hgc_28 hgc_29 => ?_
  have hgc_sp' : gc.SP.toBitVec = sp := by rw [hgc_sp, hsp11']
  have hgc_24' : gc.X24.toBitVec = dst := by rw [hgc_24, h24_11']
  have hgc_25' : gc.X25.toBitVec = p1 := by rw [hgc_25, h25_11']
  have hgc_26' : gc.X26.toBitVec = p2 := by rw [hgc_26, h26_11']
  have hgc_27' : gc.X27.toBitVec = m27 := by rw [hgc_27, h27_11']
  have hgc_28' : gc.X28.toBitVec = m28 := by rw [hgc_28, h28_11']
  have hgc_29' : gc.X29.toBitVec = fp := by rw [hgc_29, h29_11']
  -- Offset 108: cbnz x16, .Ladd_proceed
  refine step_cbnz_label (k := k + 108) (slice_getElem? hk (i := 108) rfl) hlbl_proceed ?_ ?_
  · -- Branch 1 (taken): x16 ≠ 0 => .Ladd_proceed (offset 114)!
    intro hne16
    dsimp only [Reg64s.getXReg] at hne16
    have hbr : raw1.Z = .zero ∨ raw2.Z = .zero ∨
        raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
        raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) ≠ 0 ∨
        raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
        raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) ≠ 0 := by
      have hnot : ¬(H = .zero ∧ Rval = .zero ∧ p1z = false ∧ p2z = false) := fun h => hne16 (hcond.mpr h)
      by_cases hz1 : raw1.Z = .zero
      · exact Or.inl hz1
      · by_cases hz2 : raw2.Z = .zero
        · exact Or.inr (Or.inl hz2)
        · have hp1z : p1z = false := by simp [p1z, hz1]
          have hp2z : p2z = false := by simp [p2z, hz2]
          by_cases hHz : H = .zero
          · have hRnz : Rval ≠ .zero := fun hRz => hnot ⟨hHz, hRz, hp1z, hp2z⟩
            have hRfp : Rval.toFpMont ≠ 0 := fun h => hRnz ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hRc).mp h)
            refine Or.inr (Or.inr (Or.inr ?_))
            intro h0; apply hRfp; rw [hRm, hS2m, hS1m, hZ13m, hZ23m, hZ1Z1m, hZ2Z2m]; linear_combination h0
          · have hHfp : H.toFpMont ≠ 0 := fun h => hHz ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hHc).mp h)
            refine Or.inr (Or.inr (Or.inl ?_))
            intro h0; apply hHfp; rw [hHm, hU2m, hU1m, hZ1Z1m, hZ2Z2m]; linear_combination h0
    -- Offset 114: .Ladd_proceed:
    refine step_label (slice_getElem? hk (i := 114) rfl) ?_
    -- Offset 115: add x0, sp, #336
    refine step_add_imm (k := k + 115) (slice_getElem? hk (i := 115) rfl) ?_
    -- Offset 116: bl __ecp_nistz384_sqr_mont => R2 = Rval * Rval at [sp+336]
    refine ops.call_sqr_mont (k := k + 116) (slice_getElem? hk (i := 116) rfl) hRc
      (by dsimp only [ArgLimbs]; simp_xreg_fast; exact hgc_arg)
      (old := Z2Z2)
      (by simp_xreg_fast; rw [hgc_sp']
          simp only [show (336 : Int64).toBitVec = 336#64 from rfl]; ecancel using hm11)
      fun R2 s12 hR2c hR2m _ hR2sav hm12 => ?_
    rcases hR2sav with ⟨_, hsp12, h24_12, h25_12, h26_12, h27_12, h28_12, h29_12, _, hv12⟩
    (try dsimp only at hsp12 h24_12 h25_12 h26_12 h27_12 h28_12 h29_12 hv12 hm12); simp_xreg_fast at hsp12 h24_12 h25_12 h26_12 h27_12 h28_12 h29_12 hv12 hm12
    have hsp12' : s12.regs.SP.toBitVec = sp := by rw [hsp12, hgc_sp']
    have h24_12' : s12.regs.X24.toBitVec = dst := by rw [h24_12, hgc_24']
    have h25_12' : s12.regs.X25.toBitVec = p1 := by rw [h25_12, hgc_25']
    have h26_12' : s12.regs.X26.toBitVec = p2 := by rw [h26_12, hgc_26']
    have h27_12' : s12.regs.X27.toBitVec = m27 := by rw [h27_12, hgc_27']
    have h28_12' : s12.regs.X28.toBitVec = m28 := by rw [h28_12, hgc_28']
    have h29_12' : s12.regs.X29.toBitVec = fp := by rw [h29_12, hgc_29']
    rw [hgc_sp', show (336 : Int64).toBitVec = 336#64 from rfl] at hm12
    -- Offset 117: ldr x3, [x25, #96] (raw1.Z.l0)
    have hm12_Z1 := read1Z (by ecancel using hm12)
    refine step_ldr_reg (k := k + 117) (slice_getElem? hk (i := 117) rfl) (val := raw1.Z.l0)
      (by dsimp only [Reg64s.getXReg]; rw [h25_12', show (96 : Int64).toBitVec = 96#64 from rfl]; exact limbs6_word0 hm12_Z1) ?_
    -- Offsets 118..120: ldp x4..x9, [sp+192] (H)
    refine step_ldp6_sp (k := k + 118)
      (slice_getElem? hk (i := 118) rfl) (slice_getElem? hk (i := 119) rfl) (slice_getElem? hk (i := 120) rfl)
      (by simp_xreg_fast; rw [hsp12']; exact hsp_al) (x := H)
      (by simp_xreg_fast; rw [hsp12', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm12) ?_
    -- Offset 121: add x2, x25, #96; Offset 122: add x0, sp, #144
    refine step_add_imm (k := k + 121) (slice_getElem? hk (i := 121) rfl) ?_
    refine step_add_imm (k := k + 122) (slice_getElem? hk (i := 122) rfl) ?_
    -- Offset 123: bl __ecp_nistz384_mul_mont => HZ1 = H * raw1.Z at [sp+144]
    refine ops.call_mul_mont (k := k + 123) (slice_getElem? hk (i := 123) rfl) hHc hZ1c
      (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp12']; exact hsp_al)
      (by dsimp only [ArgLimbs]; simp_xreg_fast)
      (by simp_xreg_fast)
      (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
        Limbs6At (sp + 144#64) sc144 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) Z1Z1 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
      (old := sc144)
      (by simp_xreg_fast; rw [hsp12']; ecancel using hm12)
      (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
          rw [h25_12', show (96 : Int64).toBitVec = 96#64 from rfl]
          exact read1Z (by ecancel using hm))
      (by intro m hm; simp_xreg_fast
          rw [hsp12', show (144 : Int64).toBitVec = 144#64 from rfl]; ecancel using hm)
      fun HZ1 s13 hHZ1c hHZ1m _ hHZ1sav hm13 => ?_
    rcases hHZ1sav with ⟨⟨_, hsp13, h24_13, h25_13, h26_13, h27_13, h28_13, h29_13, _, hv13⟩, _⟩
    (try dsimp only at hsp13 h24_13 h25_13 h26_13 h27_13 h28_13 h29_13 hv13 hm13); simp_xreg_fast at hsp13 h24_13 h25_13 h26_13 h27_13 h28_13 h29_13 hv13 hm13
    have hsp13' : s13.regs.SP.toBitVec = sp := by rw [hsp13]; simp_xreg_fast; exact hsp12'
    have h24_13' : s13.regs.X24.toBitVec = dst := by rw [h24_13]; simp_xreg_fast; exact h24_12'
    have h25_13' : s13.regs.X25.toBitVec = p1 := by rw [h25_13]; simp_xreg_fast; exact h25_12'
    have h26_13' : s13.regs.X26.toBitVec = p2 := by rw [h26_13]; simp_xreg_fast; exact h26_12'
    have h27_13' : s13.regs.X27.toBitVec = m27 := by rw [h27_13]; simp_xreg_fast; exact h27_12'
    have h28_13' : s13.regs.X28.toBitVec = m28 := by rw [h28_13]; simp_xreg_fast; exact h28_12'
    have h29_13' : s13.regs.X29.toBitVec = fp := by rw [h29_13]; simp_xreg_fast; exact h29_12'
    rw [hsp12', show (144 : Int64).toBitVec = 144#64 from rfl] at hm13
    -- Offsets 124..126: ldp x4..x9, [sp+192] (H)
    refine step_ldp6_sp (k := k + 124)
      (slice_getElem? hk (i := 124) rfl) (slice_getElem? hk (i := 125) rfl) (slice_getElem? hk (i := 126) rfl)
      (by rw [hsp13']; exact hsp_al) (x := H)
      (by rw [hsp13', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm13) ?_
    -- Offset 127: add x0, sp, #240
    refine step_add_imm (k := k + 127) (slice_getElem? hk (i := 127) rfl) ?_
    -- Offset 128: bl __ecp_nistz384_sqr_mont => H2 = H * H at [sp+240]
    refine ops.call_sqr_mont (k := k + 128) (slice_getElem? hk (i := 128) rfl) hHc
      (by dsimp only [ArgLimbs]; simp_xreg_fast)
      (old := Z1Z1)
      (by simp_xreg_fast; rw [hsp13']
          simp only [show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm13)
      fun H2 s14 hH2c hH2m _ hH2sav hm14 => ?_
    rcases hH2sav with ⟨_, hsp14, h24_14, h25_14, h26_14, h27_14, h28_14, h29_14, _, hv14⟩
    (try dsimp only at hsp14 h24_14 h25_14 h26_14 h27_14 h28_14 h29_14 hv14 hm14); simp_xreg_fast at hsp14 h24_14 h25_14 h26_14 h27_14 h28_14 h29_14 hv14 hm14
    have hsp14' : s14.regs.SP.toBitVec = sp := by rw [hsp14]; simp_xreg_fast; exact hsp13'
    have h24_14' : s14.regs.X24.toBitVec = dst := by rw [h24_14]; simp_xreg_fast; exact h24_13'
    have h25_14' : s14.regs.X25.toBitVec = p1 := by rw [h25_14]; simp_xreg_fast; exact h25_13'
    have h26_14' : s14.regs.X26.toBitVec = p2 := by rw [h26_14]; simp_xreg_fast; exact h26_13'
    have h27_14' : s14.regs.X27.toBitVec = m27 := by rw [h27_14]; simp_xreg_fast; exact h27_13'
    have h28_14' : s14.regs.X28.toBitVec = m28 := by rw [h28_14]; simp_xreg_fast; exact h28_13'
    have h29_14' : s14.regs.X29.toBitVec = fp := by rw [h29_14]; simp_xreg_fast; exact h29_13'
    rw [hsp13', show (240 : Int64).toBitVec = 240#64 from rfl] at hm14
    -- Offset 129: ldr x3, [x26, #96] (raw2.Z.l0)
    have hm14_Z2 := read2Z (by ecancel using hm14)
    refine step_ldr_reg (k := k + 129) (slice_getElem? hk (i := 129) rfl) (val := raw2.Z.l0)
      (by dsimp only [Reg64s.getXReg]; rw [h26_14', show (96 : Int64).toBitVec = 96#64 from rfl]; exact limbs6_word0 hm14_Z2) ?_
    -- Offsets 130..132: ldp x4..x9, [sp+144] (HZ1)
    refine step_ldp6_sp (k := k + 130)
      (slice_getElem? hk (i := 130) rfl) (slice_getElem? hk (i := 131) rfl) (slice_getElem? hk (i := 132) rfl)
      (by simp_xreg_fast; rw [hsp14']; exact hsp_al) (x := HZ1)
      (by simp_xreg_fast; rw [hsp14', show (144 : Int64).toBitVec = 144#64 from rfl]; ecancel using hm14) ?_
    -- Offset 133: add x2, x26, #96; Offset 134: add x0, sp, #144
    refine step_add_imm (k := k + 133) (slice_getElem? hk (i := 133) rfl) ?_
    refine step_add_imm (k := k + 134) (slice_getElem? hk (i := 134) rfl) ?_
    -- Offset 135: bl __ecp_nistz384_mul_mont => Z3 = HZ1 * raw2.Z at [sp+144]
    refine ops.call_mul_mont (k := k + 135) (slice_getElem? hk (i := 135) rfl) hHZ1c hZ2c
      (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp14']; exact hsp_al)
      (by dsimp only [ArgLimbs]; simp_xreg_fast)
      (by simp_xreg_fast)
      (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
        Limbs6At (sp + 144#64) HZ1 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
      (old := HZ1)
      (by simp_xreg_fast; rw [hsp14']; ecancel using hm14)
      (by intro m hm; simp_xreg_fast; dsimp only [Reg64s.getXReg]
          rw [h26_14', show (96 : Int64).toBitVec = 96#64 from rfl]
          exact read2Z (by ecancel using hm))
      (by intro m hm; simp_xreg_fast
          rw [hsp14', show (144 : Int64).toBitVec = 144#64 from rfl]; ecancel using hm)
      fun Z3 s15 hZ3c hZ3m _ hZ3sav hm15 => ?_
    rcases hZ3sav with ⟨⟨_, hsp15, h24_15, h25_15, h26_15, h27_15, h28_15, h29_15, _, hv15⟩, _⟩
    (try dsimp only at hsp15 h24_15 h25_15 h26_15 h27_15 h28_15 h29_15 hv15 hm15); simp_xreg_fast at hsp15 h24_15 h25_15 h26_15 h27_15 h28_15 h29_15 hv15 hm15
    have hsp15' : s15.regs.SP.toBitVec = sp := by rw [hsp15]; simp_xreg_fast; exact hsp14'
    have h24_15' : s15.regs.X24.toBitVec = dst := by rw [h24_15]; simp_xreg_fast; exact h24_14'
    have h25_15' : s15.regs.X25.toBitVec = p1 := by rw [h25_15]; simp_xreg_fast; exact h25_14'
    have h26_15' : s15.regs.X26.toBitVec = p2 := by rw [h26_15]; simp_xreg_fast; exact h26_14'
    have h27_15' : s15.regs.X27.toBitVec = m27 := by rw [h27_15]; simp_xreg_fast; exact h27_14'
    have h28_15' : s15.regs.X28.toBitVec = m28 := by rw [h28_15]; simp_xreg_fast; exact h28_14'
    have h29_15' : s15.regs.X29.toBitVec = fp := by rw [h29_15]; simp_xreg_fast; exact h29_14'
    rw [hsp14', show (144 : Int64).toBitVec = 144#64 from rfl] at hm15
    -- Offset 136: ldr x3, [sp, #192] (H.l0)
    refine step_ldr_sp (k := k + 136) (slice_getElem? hk (i := 136) rfl)
      (by rw [hsp15']; exact hsp_al) (val := H.l0)
      (by rw [hsp15', show (192 : Int64).toBitVec = 192#64 from rfl]; exact limbs6_word0 (by ecancel using hm15)) ?_
    -- Offsets 137..139: ldp x4..x9, [sp+240] (H2)
    refine step_ldp6_sp (k := k + 137)
      (slice_getElem? hk (i := 137) rfl) (slice_getElem? hk (i := 138) rfl) (slice_getElem? hk (i := 139) rfl)
      (by simp_xreg_fast; rw [hsp15']; exact hsp_al) (x := H2)
      (by simp_xreg_fast; rw [hsp15', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm15) ?_
    -- Offset 140: add x2, sp, #192; Offset 141: add x0, sp, #384
    refine step_add_imm (k := k + 140) (slice_getElem? hk (i := 140) rfl) ?_
    refine step_add_imm (k := k + 141) (slice_getElem? hk (i := 141) rfl) ?_
    -- Offset 142: bl __ecp_nistz384_mul_mont => H3 = H2 * H at [sp+384]
    refine ops.call_mul_mont (k := k + 142) (slice_getElem? hk (i := 142) rfl) hH2c hHc
      (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp15']; exact hsp_al)
      (by dsimp only [ArgLimbs]; simp_xreg_fast)
      (by simp_xreg_fast)
      (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
        Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) sc384 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
      (old := sc384)
      (by simp_xreg_fast; rw [hsp15']; ecancel using hm15)
      (by intro m hm; simp_xreg_fast
          rw [hsp15', show (192 : Int64).toBitVec = 192#64 from rfl]; ecancel using hm)
      (by intro m hm; simp_xreg_fast
          rw [hsp15', show (384 : Int64).toBitVec = 384#64 from rfl]; ecancel using hm)
      fun H3 s16 hH3c hH3m _ hH3sav hm16 => ?_
    rcases hH3sav with ⟨⟨_, hsp16, h24_16, h25_16, h26_16, h27_16, h28_16, h29_16, _, hv16⟩, _⟩
    (try dsimp only at hsp16 h24_16 h25_16 h26_16 h27_16 h28_16 h29_16 hv16 hm16); simp_xreg_fast at hsp16 h24_16 h25_16 h26_16 h27_16 h28_16 h29_16 hv16 hm16
    have hsp16' : s16.regs.SP.toBitVec = sp := by rw [hsp16]; simp_xreg_fast; exact hsp15'
    have h24_16' : s16.regs.X24.toBitVec = dst := by rw [h24_16]; simp_xreg_fast; exact h24_15'
    have h25_16' : s16.regs.X25.toBitVec = p1 := by rw [h25_16]; simp_xreg_fast; exact h25_15'
    have h26_16' : s16.regs.X26.toBitVec = p2 := by rw [h26_16]; simp_xreg_fast; exact h26_15'
    have h27_16' : s16.regs.X27.toBitVec = m27 := by rw [h27_16]; simp_xreg_fast; exact h27_15'
    have h28_16' : s16.regs.X28.toBitVec = m28 := by rw [h28_16]; simp_xreg_fast; exact h28_15'
    have h29_16' : s16.regs.X29.toBitVec = fp := by rw [h29_16]; simp_xreg_fast; exact h29_15'
    rw [hsp15', show (384 : Int64).toBitVec = 384#64 from rfl] at hm16
    -- Offset 143: ldr x3, [sp, #240] (H2.l0)
    refine step_ldr_sp (k := k + 143) (slice_getElem? hk (i := 143) rfl)
      (by rw [hsp16']; exact hsp_al) (val := H2.l0)
      (by rw [hsp16', show (240 : Int64).toBitVec = 240#64 from rfl]; exact limbs6_word0 (by ecancel using hm16)) ?_
    -- Offsets 144..146: ldp x4..x9, [sp+432] (U1)
    refine step_ldp6_sp (k := k + 144)
      (slice_getElem? hk (i := 144) rfl) (slice_getElem? hk (i := 145) rfl) (slice_getElem? hk (i := 146) rfl)
      (by simp_xreg_fast; rw [hsp16']; exact hsp_al) (x := U1)
      (by simp_xreg_fast; rw [hsp16', show (432 : Int64).toBitVec = 432#64 from rfl]; ecancel using hm16) ?_
    -- Offset 147: add x2, sp, #240; Offset 148: add x0, sp, #480
    refine step_add_imm (k := k + 147) (slice_getElem? hk (i := 147) rfl) ?_
    refine step_add_imm (k := k + 148) (slice_getElem? hk (i := 148) rfl) ?_
    -- Offset 149: bl __ecp_nistz384_mul_mont => U1H2 = U1 * H2 at [sp+480]
    refine ops.call_mul_mont (k := k + 149) (slice_getElem? hk (i := 149) rfl) hU1c hH2c
      (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp16']; exact hsp_al)
      (by dsimp only [ArgLimbs]; simp_xreg_fast)
      (by simp_xreg_fast)
      (P := Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
        Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) H3 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
      (old := U2)
      (by simp_xreg_fast; rw [hsp16']; ecancel using hm16)
      (by intro m hm; simp_xreg_fast
          rw [hsp16', show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm)
      (by intro m hm; simp_xreg_fast
          rw [hsp16', show (480 : Int64).toBitVec = 480#64 from rfl]; ecancel using hm)
      fun U1H2 s17 hU1H2c hU1H2m hU1H2reg hU1H2sav hm17 => ?_
    rcases hU1H2sav with ⟨⟨_, hsp17, h24_17, h25_17, h26_17, h27_17, h28_17, h29_17, _, hv17⟩, _⟩
    (try dsimp only at hsp17 h24_17 h25_17 h26_17 h27_17 h28_17 h29_17 hv17 hm17); simp_xreg_fast at hsp17 h24_17 h25_17 h26_17 h27_17 h28_17 h29_17 hv17 hm17
    have hsp17' : s17.regs.SP.toBitVec = sp := by rw [hsp17]; simp_xreg_fast; exact hsp16'
    have h24_17' : s17.regs.X24.toBitVec = dst := by rw [h24_17]; simp_xreg_fast; exact h24_16'
    have h25_17' : s17.regs.X25.toBitVec = p1 := by rw [h25_17]; simp_xreg_fast; exact h25_16'
    have h26_17' : s17.regs.X26.toBitVec = p2 := by rw [h26_17]; simp_xreg_fast; exact h26_16'
    have h27_17' : s17.regs.X27.toBitVec = m27 := by rw [h27_17]; simp_xreg_fast; exact h27_16'
    have h28_17' : s17.regs.X28.toBitVec = m28 := by rw [h28_17]; simp_xreg_fast; exact h28_16'
    have h29_17' : s17.regs.X29.toBitVec = fp := by rw [h29_17]; simp_xreg_fast; exact h29_16'
    rw [hsp16', show (480 : Int64).toBitVec = 480#64 from rfl] at hm17
    -- Offsets 150..155: x10..x15 := U1H2
    refine step_mov6_reg_to_alt (k := k + 150)
      (slice_getElem? hk (i := 150) rfl) (slice_getElem? hk (i := 151) rfl)
      (slice_getElem? hk (i := 152) rfl) (slice_getElem? hk (i := 153) rfl)
      (slice_getElem? hk (i := 154) rfl) (slice_getElem? hk (i := 155) rfl) fun g18 hg18_alt hg18_reg hg18_sp hg18_o => ?_
    have hg18_sp' : g18.SP.toBitVec = sp := by rw [hg18_sp, hsp17']
    have hg18_24 : g18.X24.toBitVec = dst := by have := hg18_o .X24 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h24_17']
    have hg18_25 : g18.X25.toBitVec = p1 := by have := hg18_o .X25 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h25_17']
    have hg18_26 : g18.X26.toBitVec = p2 := by have := hg18_o .X26 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h26_17']
    have hg18_27 : g18.X27.toBitVec = m27 := by have := hg18_o .X27 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h27_17']
    have hg18_28 : g18.X28.toBitVec = m28 := by have := hg18_o .X28 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h28_17']
    have hg18_29 : g18.X29.toBitVec = fp := by have := hg18_o .X29 (by simp); dsimp only [Reg64s.getXReg] at this; rw [this, h29_17']
    -- Offset 156: add x0, sp, #240
    refine step_add_imm (k := k + 156) (slice_getElem? hk (i := 156) rfl) ?_
    -- Offset 157: bl __ecp_nistz384_add_to => twoU1H2 = U1H2 + U1H2 at [sp+240]
    refine ops.call_add_to (k := k + 157) (slice_getElem? hk (i := 157) rfl) hU1H2c hU1H2c
      (by rw [← hU1H2reg, ← hg18_reg]; dsimp only [RegLimbs]; simp_xreg_fast)
      (by rw [← hU1H2reg, ← hg18_alt]; dsimp only [AltLimbs]; simp_xreg_fast)
      (old := H2)
      (by simp_xreg_fast; rw [hg18_sp']
          simp only [show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hm17)
      fun twoU1H2 s19 h2Uc h2Um h2Ureg h2Usav hm19 => ?_
    rcases h2Usav with ⟨⟨_, hsp19, h24_19, h25_19, h26_19, h27_19, h28_19, h29_19, _, hv19⟩, _⟩
    (try dsimp only at hsp19 h24_19 h25_19 h26_19 h27_19 h28_19 h29_19 hv19 hm19); simp_xreg_fast at hsp19 h24_19 h25_19 h26_19 h27_19 h28_19 h29_19 hv19 hm19
    have hsp19' : s19.regs.SP.toBitVec = sp := by rw [hsp19, hg18_sp']
    have h24_19' : s19.regs.X24.toBitVec = dst := by rw [h24_19, hg18_24]
    have h25_19' : s19.regs.X25.toBitVec = p1 := by rw [h25_19, hg18_25]
    have h26_19' : s19.regs.X26.toBitVec = p2 := by rw [h26_19, hg18_26]
    have h27_19' : s19.regs.X27.toBitVec = m27 := by rw [h27_19, hg18_27]
    have h28_19' : s19.regs.X28.toBitVec = m28 := by rw [h28_19, hg18_28]
    have h29_19' : s19.regs.X29.toBitVec = fp := by rw [h29_19, hg18_29]
    rw [hg18_sp', show (240 : Int64).toBitVec = 240#64 from rfl] at hm19
    -- Offset 158: add x2, sp, #336; Offset 159: add x0, sp, #48
    refine step_add_imm (k := k + 158) (slice_getElem? hk (i := 158) rfl) ?_
    refine step_add_imm (k := k + 159) (slice_getElem? hk (i := 159) rfl) ?_
    -- Offset 160: bl __ecp_nistz384_sub_morf => X3a = R2 - twoU1H2 at [sp+48] (preserves x0 = sp+48)
    refine ops.call_sub_morf (k := k + 160) (slice_getElem? hk (i := 160) rfl) hR2c h2Uc
      (by dsimp only [RegLimbs]; simp_xreg_fast; exact h2Ureg)
      (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) sc48 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
        Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) twoU1H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) H3 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U1H2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
      (old := sc48)
      (by ecancel using hm19)
      (by intro m hm; simp_xreg_fast
          rw [hsp19', show (336 : Int64).toBitVec = 336#64 from rfl]; ecancel using hm)
      (by intro m hm; simp_xreg_fast
          rw [hsp19', show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm)
      fun X3a s20 hX3ac hX3am hX3areg hX3asav hm20 => ?_
    rcases hX3asav with ⟨⟨hx0_20, hsp20, h24_20, h25_20, h26_20, h27_20, h28_20, h29_20, _, hv20⟩, _⟩
    (try dsimp only at hx0_20 hsp20 h24_20 h25_20 h26_20 h27_20 h28_20 h29_20 hv20 hm20); simp_xreg_fast at hx0_20 hsp20 h24_20 h25_20 h26_20 h27_20 h28_20 h29_20 hv20 hm20
    have hx0_20' : s20.regs.X0.toBitVec = sp + 48#64 := by rw [hx0_20]; simp_xreg_fast; rw [hsp19', show (48 : Int64).toBitVec = 48#64 from rfl]
    have hsp20' : s20.regs.SP.toBitVec = sp := by rw [hsp20, hsp19']
    have h24_20' : s20.regs.X24.toBitVec = dst := by rw [h24_20, h24_19']
    have h25_20' : s20.regs.X25.toBitVec = p1 := by rw [h25_20, h25_19']
    have h26_20' : s20.regs.X26.toBitVec = p2 := by rw [h26_20, h26_19']
    have h27_20' : s20.regs.X27.toBitVec = m27 := by rw [h27_20, h27_19']
    have h28_20' : s20.regs.X28.toBitVec = m28 := by rw [h28_20, h28_19']
    have h29_20' : s20.regs.X29.toBitVec = fp := by rw [h29_20, h29_19']
    rw [hsp19', show (48 : Int64).toBitVec = 48#64 from rfl] at hm20
    -- Offset 161: add x2, sp, #384
    refine step_add_imm (k := k + 161) (slice_getElem? hk (i := 161) rfl) ?_
    -- Offset 162: bl __ecp_nistz384_sub_from => X3 = X3a - H3 at [x0] = [sp+48]
    refine ops.call_sub_from (k := k + 162) (slice_getElem? hk (i := 162) rfl) hX3ac hH3c
      (by dsimp only [RegLimbs]; simp_xreg_fast; exact hX3areg)
      (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) X3a ⋆ Limbs6At (sp + 96#64) sc96 ⋆
        Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) twoU1H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) H3 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U1H2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
      (old := X3a)
      (by ecancel using hm20)
      (by intro m hm; simp_xreg_fast
          rw [hsp20', show (384 : Int64).toBitVec = 384#64 from rfl]; ecancel using hm)
      (by intro m hm; simp_xreg_fast; rw [hx0_20']; ecancel using hm)
      fun X3 s21 hX3c hX3m hX3reg hX3sav hm21 => ?_
    rcases hX3sav with ⟨⟨_, hsp21, h24_21, h25_21, h26_21, h27_21, h28_21, h29_21, _, hv21⟩, _⟩
    (try dsimp only at hsp21 h24_21 h25_21 h26_21 h27_21 h28_21 h29_21 hv21 hm21); simp_xreg_fast at hsp21 h24_21 h25_21 h26_21 h27_21 h28_21 h29_21 hv21 hm21
    have hsp21' : s21.regs.SP.toBitVec = sp := by rw [hsp21, hsp20']
    have h24_21' : s21.regs.X24.toBitVec = dst := by rw [h24_21, h24_20']
    have h25_21' : s21.regs.X25.toBitVec = p1 := by rw [h25_21, h25_20']
    have h26_21' : s21.regs.X26.toBitVec = p2 := by rw [h26_21, h26_20']
    have h27_21' : s21.regs.X27.toBitVec = m27 := by rw [h27_21, h27_20']
    have h28_21' : s21.regs.X28.toBitVec = m28 := by rw [h28_21, h28_20']
    have h29_21' : s21.regs.X29.toBitVec = fp := by rw [h29_21, h29_20']
    rw [hx0_20'] at hm21
    -- Offset 163: add x2, sp, #480
    refine step_add_imm (k := k + 163) (slice_getElem? hk (i := 163) rfl) ?_
    -- Offset 164: ldr x3, [sp, #384] (H3.l0)
    refine step_ldr_sp (k := k + 164) (slice_getElem? hk (i := 164) rfl)
      (by simp_xreg_fast; rw [hsp21']; exact hsp_al) (val := H3.l0)
      (by simp_xreg_fast; rw [hsp21', show (384 : Int64).toBitVec = 384#64 from rfl]
          exact limbs6_word0 (by ecancel using hm21)) ?_
    -- Offsets 165..170: step_ldr6_sp x4..x9, [sp+528..568] (S1)
    refine step_ldr6_sp (k := k + 165)
      (slice_getElem? hk (i := 165) rfl) (slice_getElem? hk (i := 166) rfl)
      (slice_getElem? hk (i := 167) rfl) (slice_getElem? hk (i := 168) rfl)
      (slice_getElem? hk (i := 169) rfl) (slice_getElem? hk (i := 170) rfl)
      (by simp_xreg_fast; rw [hsp21']; exact hsp_al) (x := S1)
      (by simp_xreg_fast; rw [hsp21', show (528 : Int64).toBitVec = 528#64 from rfl]
          ecancel using hm21) ?_
    -- Offset 171: add x0, sp, #96
    refine step_add_imm (k := k + 171) (slice_getElem? hk (i := 171) rfl) ?_
    -- Offset 172: bl __ecp_nistz384_sub_morf => U1H2mX3 = U1H2 - X3 at [sp+96] (preserves x3 = H3.l0, ArgLimbs = S1!)
    refine ops.call_sub_morf (k := k + 172) (slice_getElem? hk (i := 172) rfl) hU1H2c hX3c
      (by dsimp only [RegLimbs]; simp_xreg_fast; exact hX3reg)
      (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) sc96 ⋆
        Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) twoU1H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) H3 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U1H2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
      (old := sc96)
      (by ecancel using hm21)
      (by intro m hm; simp_xreg_fast
          rw [hsp21', show (480 : Int64).toBitVec = 480#64 from rfl]; ecancel using hm)
      (by intro m hm; simp_xreg_fast
          rw [hsp21', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm)
      fun U1H2mX3 s22 hU1mX3c hU1mX3m _ hU1mX3sav hm22 => ?_
    rcases hU1mX3sav with ⟨⟨_, hsp22, h24_22, h25_22, h26_22, h27_22, h28_22, h29_22, _, hv22⟩,
        h3_22, h4_22, h5_22, h6_22, h7_22, h8_22, h9_22⟩
    (try dsimp only at hsp22 h24_22 h25_22 h26_22 h27_22 h28_22 h29_22 hv22 h3_22 h4_22 h5_22 h6_22 h7_22 h8_22 h9_22 hm22); simp_xreg_fast at hsp22 h24_22 h25_22 h26_22 h27_22 h28_22 h29_22 hv22 h3_22 h4_22 h5_22 h6_22 h7_22 h8_22 h9_22 hm22
    have hsp22' : s22.regs.SP.toBitVec = sp := by rw [hsp22]; simp_xreg_fast; exact hsp21'
    have h24_22' : s22.regs.X24.toBitVec = dst := by rw [h24_22]; simp_xreg_fast; exact h24_21'
    have h25_22' : s22.regs.X25.toBitVec = p1 := by rw [h25_22]; simp_xreg_fast; exact h25_21'
    have h26_22' : s22.regs.X26.toBitVec = p2 := by rw [h26_22]; simp_xreg_fast; exact h26_21'
    have h27_22' : s22.regs.X27.toBitVec = m27 := by rw [h27_22]; simp_xreg_fast; exact h27_21'
    have h28_22' : s22.regs.X28.toBitVec = m28 := by rw [h28_22]; simp_xreg_fast; exact h28_21'
    have h29_22' : s22.regs.X29.toBitVec = fp := by rw [h29_22]; simp_xreg_fast; exact h29_21'
    have h3_22' : s22.regs.X3.toBitVec = H3.l0 := by rw [h3_22]; simp_xreg_fast
    have harg22 : ArgLimbs s22.regs = S1 := by
      dsimp only [ArgLimbs]; rw [h4_22, h5_22, h6_22, h7_22, h8_22, h9_22]; simp_xreg_fast
    rw [hsp21', show (96 : Int64).toBitVec = 96#64 from rfl] at hm22
    -- Offset 173: add x2, sp, #384; Offset 174: add x0, sp, #576
    refine step_add_imm (k := k + 173) (slice_getElem? hk (i := 173) rfl) ?_
    refine step_add_imm (k := k + 174) (slice_getElem? hk (i := 174) rfl) ?_
    -- Offset 175: bl __ecp_nistz384_mul_mont => S1H3 = S1 * H3 at [sp+576]
    refine ops.call_mul_mont (k := k + 175) (slice_getElem? hk (i := 175) rfl) hS1c hH3c
      (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp22']; exact hsp_al)
      (by dsimp only [ArgLimbs]; simp_xreg_fast; exact harg22)
      (by simp_xreg_fast; exact h3_22')
      (P := Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) U1H2mX3 ⋆
        Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) twoU1H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) H3 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U1H2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S2 ⋆ Ssave ⋆ Base)
      (old := S2)
      (by simp_xreg_fast; rw [hsp22']; ecancel using hm22)
      (by intro m hm; simp_xreg_fast
          rw [hsp22', show (384 : Int64).toBitVec = 384#64 from rfl]; ecancel using hm)
      (by intro m hm; simp_xreg_fast
          rw [hsp22', show (576 : Int64).toBitVec = 576#64 from rfl]; ecancel using hm)
      fun S1H3 s23 hS1H3c hS1H3m _ hS1H3sav hm23 => ?_
    rcases hS1H3sav with ⟨⟨_, hsp23, h24_23, h25_23, h26_23, h27_23, h28_23, h29_23, _, hv23⟩, _⟩
    (try dsimp only at hsp23 h24_23 h25_23 h26_23 h27_23 h28_23 h29_23 hv23 hm23); simp_xreg_fast at hsp23 h24_23 h25_23 h26_23 h27_23 h28_23 h29_23 hv23 hm23
    have hsp23' : s23.regs.SP.toBitVec = sp := by rw [hsp23, hsp22']
    have h24_23' : s23.regs.X24.toBitVec = dst := by rw [h24_23, h24_22']
    have h25_23' : s23.regs.X25.toBitVec = p1 := by rw [h25_23, h25_22']
    have h26_23' : s23.regs.X26.toBitVec = p2 := by rw [h26_23, h26_22']
    have h27_23' : s23.regs.X27.toBitVec = m27 := by rw [h27_23, h27_22']
    have h28_23' : s23.regs.X28.toBitVec = m28 := by rw [h28_23, h28_22']
    have h29_23' : s23.regs.X29.toBitVec = fp := by rw [h29_23, h29_22']
    rw [hsp22', show (576 : Int64).toBitVec = 576#64 from rfl] at hm23
    -- Offset 176: ldr x3, [sp, #288] (Rval.l0)
    refine step_ldr_sp (k := k + 176) (slice_getElem? hk (i := 176) rfl)
      (by rw [hsp23']; exact hsp_al) (val := Rval.l0)
      (by rw [hsp23', show (288 : Int64).toBitVec = 288#64 from rfl]; exact limbs6_word0 (by ecancel using hm23)) ?_
    -- Offsets 177..179: ldp x4..x9, [sp+96] (U1H2mX3)
    refine step_ldp6_sp (k := k + 177)
      (slice_getElem? hk (i := 177) rfl) (slice_getElem? hk (i := 178) rfl) (slice_getElem? hk (i := 179) rfl)
      (by simp_xreg_fast; rw [hsp23']; exact hsp_al) (x := U1H2mX3)
      (by simp_xreg_fast; rw [hsp23', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm23) ?_
    -- Offset 180: add x2, sp, #288; Offset 181: add x0, sp, #96
    refine step_add_imm (k := k + 180) (slice_getElem? hk (i := 180) rfl) ?_
    refine step_add_imm (k := k + 181) (slice_getElem? hk (i := 181) rfl) ?_
    -- Offset 182: bl __ecp_nistz384_mul_mont => RU1 = U1H2mX3 * Rval at [sp+96] (preserves x0 = sp+96)
    refine ops.call_mul_mont (k := k + 182) (slice_getElem? hk (i := 182) rfl) hU1mX3c hRc
      (by dsimp only [EntryAligned]; simp_xreg_fast; rw [hsp23']; exact hsp_al)
      (by dsimp only [ArgLimbs]; simp_xreg_fast)
      (by simp_xreg_fast)
      (P := Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) U1H2mX3 ⋆
        Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) twoU1H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) H3 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U1H2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S1H3 ⋆ Ssave ⋆ Base)
      (old := U1H2mX3)
      (by simp_xreg_fast; rw [hsp23']; ecancel using hm23)
      (by intro m hm; simp_xreg_fast
          rw [hsp23', show (288 : Int64).toBitVec = 288#64 from rfl]; ecancel using hm)
      (by intro m hm; simp_xreg_fast
          rw [hsp23', show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm)
      fun RU1 s24 hRU1c hRU1m hRU1reg hRU1sav hm24 => ?_
    rcases hRU1sav with ⟨⟨hx0_24, hsp24, h24_24, h25_24, h26_24, h27_24, h28_24, h29_24, _, hv24⟩, _⟩
    (try dsimp only at hx0_24 hsp24 h24_24 h25_24 h26_24 h27_24 h28_24 h29_24 hv24 hm24); simp_xreg_fast at hx0_24 hsp24 h24_24 h25_24 h26_24 h27_24 h28_24 h29_24 hv24 hm24
    have hx0_24' : s24.regs.X0.toBitVec = sp + 96#64 := by rw [hx0_24]; simp_xreg_fast; rw [hsp23', show (96 : Int64).toBitVec = 96#64 from rfl]
    have hsp24' : s24.regs.SP.toBitVec = sp := by rw [hsp24]; simp_xreg_fast; exact hsp23'
    have h24_24' : s24.regs.X24.toBitVec = dst := by rw [h24_24]; simp_xreg_fast; exact h24_23'
    have h25_24' : s24.regs.X25.toBitVec = p1 := by rw [h25_24]; simp_xreg_fast; exact h25_23'
    have h26_24' : s24.regs.X26.toBitVec = p2 := by rw [h26_24]; simp_xreg_fast; exact h26_23'
    have h27_24' : s24.regs.X27.toBitVec = m27 := by rw [h27_24]; simp_xreg_fast; exact h27_23'
    have h28_24' : s24.regs.X28.toBitVec = m28 := by rw [h28_24]; simp_xreg_fast; exact h28_23'
    have h29_24' : s24.regs.X29.toBitVec = fp := by rw [h29_24]; simp_xreg_fast; exact h29_23'
    rw [hsp23', show (96 : Int64).toBitVec = 96#64 from rfl] at hm24
    -- Offset 183: add x2, sp, #576
    refine step_add_imm (k := k + 183) (slice_getElem? hk (i := 183) rfl) ?_
    -- Offset 184: bl __ecp_nistz384_sub_from => Y3 = RU1 - S1H3 at [x0] = [sp+96]
    refine ops.call_sub_from (k := k + 184) (slice_getElem? hk (i := 184) rfl) hRU1c hS1H3c
      (by dsimp only [RegLimbs]; simp_xreg_fast; exact hRU1reg)
      (P := Owned 48 sp ⋆ Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) RU1 ⋆
        Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) twoU1H2 ⋆
        Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) H3 ⋆
        Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U1H2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
        Limbs6At (sp + 576#64) S1H3 ⋆ Ssave ⋆ Base)
      (old := RU1)
      (by ecancel using hm24)
      (by intro m hm; simp_xreg_fast
          rw [hsp24', show (576 : Int64).toBitVec = 576#64 from rfl]; ecancel using hm)
      (by intro m hm; simp_xreg_fast; rw [hx0_24']; ecancel using hm)
      fun Y3 s25 hY3c hY3m _ hY3sav hm25 => ?_
    rcases hY3sav with ⟨⟨_, hsp25, h24_25, h25_25, h26_25, h27_25, h28_25, h29_25, _, hv25⟩, _⟩
    (try dsimp only at hsp25 h24_25 h25_25 h26_25 h27_25 h28_25 h29_25 hv25 hm25); simp_xreg_fast at hsp25 h24_25 h25_25 h26_25 h27_25 h28_25 h29_25 hv25 hm25
    have hsp25' : s25.regs.SP.toBitVec = sp := by rw [hsp25, hsp24']
    have h24_25' : s25.regs.X24.toBitVec = dst := by rw [h24_25, h24_24']
    have h25_25' : s25.regs.X25.toBitVec = p1 := by rw [h25_25, h25_24']
    have h26_25' : s25.regs.X26.toBitVec = p2 := by rw [h26_25, h26_24']
    have h27_25' : s25.regs.X27.toBitVec = m27 := by rw [h27_25, h27_24']
    have h28_25' : s25.regs.X28.toBitVec = m28 := by rw [h28_25, h28_24']
    have h29_25' : s25.regs.X29.toBitVec = fp := by rw [h29_25, h29_24']
    rw [hx0_24'] at hm25
    let ScRest : DataMem → Prop :=
      Owned 48 sp ⋆ Limbs6At (sp + 48#64) X3 ⋆ Limbs6At (sp + 96#64) Y3 ⋆
      Limbs6At (sp + 144#64) Z3 ⋆ Limbs6At (sp + 192#64) H ⋆ Limbs6At (sp + 240#64) twoU1H2 ⋆
      Limbs6At (sp + 288#64) Rval ⋆ Limbs6At (sp + 336#64) R2 ⋆ Limbs6At (sp + 384#64) H3 ⋆
      Limbs6At (sp + 432#64) U1 ⋆ Limbs6At (sp + 480#64) U1H2 ⋆ Limbs6At (sp + 528#64) S1 ⋆
      Limbs6At (sp + 576#64) S1H3 ⋆ Ssave ⋆ R
    -- Offsets 185..210: step_ct_select6 for X
    refine step_ct_select6 (k := k + 185) (spOff := 48) (coordOff := 0)
      (slice_getElem? hk (i := 185) rfl) (slice_getElem? hk (i := 186) rfl)
      (slice_getElem? hk (i := 187) rfl) (slice_getElem? hk (i := 188) rfl)
      (slice_getElem? hk (i := 189) rfl) (slice_getElem? hk (i := 190) rfl)
      (slice_getElem? hk (i := 191) rfl) (slice_getElem? hk (i := 192) rfl)
      (slice_getElem? hk (i := 193) rfl) (slice_getElem? hk (i := 194) rfl)
      (slice_getElem? hk (i := 195) rfl) (slice_getElem? hk (i := 196) rfl)
      (slice_getElem? hk (i := 197) rfl) (slice_getElem? hk (i := 198) rfl)
      (slice_getElem? hk (i := 199) rfl) (slice_getElem? hk (i := 200) rfl)
      (slice_getElem? hk (i := 201) rfl) (slice_getElem? hk (i := 202) rfl)
      (slice_getElem? hk (i := 203) rfl) (slice_getElem? hk (i := 204) rfl)
      (slice_getElem? hk (i := 205) rfl) (slice_getElem? hk (i := 206) rfl)
      (slice_getElem? hk (i := 207) rfl) (slice_getElem? hk (i := 208) rfl)
      (slice_getElem? hk (i := 209) rfl) (slice_getElem? hk (i := 210) rfl)
      (v3 := X3) (v2 := raw2.X) (v1 := raw1.X) (old := AddCoordOld mode raw1.X raw2.X old.X)
      (p1z := p1z) (p2z := p2z)
      (P := ScRest ⋆ CX ⋆ CY ⋆ CZ)
      (R_out := ScRest ⋆ AddCoordKeep mode p1 p2 raw1.X raw2.X ⋆ CY ⋆ CZ)
      (by dsimp only [EntryAligned]; rw [hsp25']; exact hsp_al) h27_25' h28_25'
      (by dsimp only [ScRest, Base] at hm25 ⊢; ecancel using hm25)
      (by intro m hm; rw [hsp25', show (48 : Int64).toBitVec = 48#64 from rfl]; dsimp only [ScRest] at hm; ecancel using hm)
      (by intro m hm; rw [h26_25', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
          exact addCoordIn_read2_zero (m := mode) (dst := dst) (p1 := p1) (p2 := p2) (v1 := raw1.X) (v2 := raw2.X) (ov := old.X) hptr
            (by dsimp only [CX] at hm; ecancel using hm) (fun hr => by rw [hr]))
      (by intro m hm; rw [h25_25', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
          exact addCoordIn_read1_zero (m := mode) (dst := dst) (p1 := p1) (p2 := p2) (v1 := raw1.X) (v2 := raw2.X) (ov := old.X) hptr
            (by dsimp only [CX] at hm; ecancel using hm))
      (by intro m hm; rw [h24_25', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
          have := addCoordIn_write_ready (m := mode) (dst := dst) (p1 := p1) (p2 := p2) (v1 := raw1.X) (v2 := raw2.X) (ov := old.X) (by dsimp only [CX] at hm; ecancel using hm)
          ecancel using this)
      fun g26 _ m26 hg26_sp hg26_24 hg26_25 hg26_26 hg26_27 hg26_28 hg26_29 hm26 => ?_
    let selX : Limbs6 := if p2z then raw1.X else if p1z then raw2.X else X3
    have hg26_sp' : g26.SP.toBitVec = sp := by rw [hg26_sp, hsp25']
    have hg26_24' : g26.X24.toBitVec = dst := by rw [hg26_24, h24_25']
    have hg26_25' : g26.X25.toBitVec = p1 := by rw [hg26_25, h25_25']
    have hg26_26' : g26.X26.toBitVec = p2 := by rw [hg26_26, h26_25']
    have hg26_27' : g26.X27.toBitVec = m27 := by rw [hg26_27, h27_25']
    have hg26_28' : g26.X28.toBitVec = m28 := by rw [hg26_28, h28_25']
    have hg26_29' : g26.X29.toBitVec = fp := by rw [hg26_29, h29_25']
    rw [h24_25', show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm26
    -- Offsets 211..236: step_ct_select6 for Y
    refine step_ct_select6 (k := k + 211) (spOff := 96) (coordOff := 48)
      (slice_getElem? hk (i := 211) rfl) (slice_getElem? hk (i := 212) rfl)
      (slice_getElem? hk (i := 213) rfl) (slice_getElem? hk (i := 214) rfl)
      (slice_getElem? hk (i := 215) rfl) (slice_getElem? hk (i := 216) rfl)
      (slice_getElem? hk (i := 217) rfl) (slice_getElem? hk (i := 218) rfl)
      (slice_getElem? hk (i := 219) rfl) (slice_getElem? hk (i := 220) rfl)
      (slice_getElem? hk (i := 221) rfl) (slice_getElem? hk (i := 222) rfl)
      (slice_getElem? hk (i := 223) rfl) (slice_getElem? hk (i := 224) rfl)
      (slice_getElem? hk (i := 225) rfl) (slice_getElem? hk (i := 226) rfl)
      (slice_getElem? hk (i := 227) rfl) (slice_getElem? hk (i := 228) rfl)
      (slice_getElem? hk (i := 229) rfl) (slice_getElem? hk (i := 230) rfl)
      (slice_getElem? hk (i := 231) rfl) (slice_getElem? hk (i := 232) rfl)
      (slice_getElem? hk (i := 233) rfl) (slice_getElem? hk (i := 234) rfl)
      (slice_getElem? hk (i := 235) rfl) (slice_getElem? hk (i := 236) rfl)
      (v3 := Y3) (v2 := raw2.Y) (v1 := raw1.Y) (old := AddCoordOld mode raw1.Y raw2.Y old.Y)
      (p1z := p1z) (p2z := p2z)
      (P := ScRest ⋆ Limbs6At dst selX ⋆ AddCoordKeep mode p1 p2 raw1.X raw2.X ⋆ CY ⋆ CZ)
      (R_out := ScRest ⋆ Limbs6At dst selX ⋆ AddCoordKeep mode p1 p2 raw1.X raw2.X ⋆
        AddCoordKeep mode (p1 + 48#64) (p2 + 48#64) raw1.Y raw2.Y ⋆ CZ)
      (by dsimp only [EntryAligned]; rw [hg26_sp']; exact hsp_al) hg26_27' hg26_28'
      (by ecancel using hm26)
      (by intro m hm; rw [hg26_sp', show (96 : Int64).toBitVec = 96#64 from rfl]; dsimp only [ScRest] at hm; ecancel using hm)
      (by intro m hm; rw [hg26_26', show (48 : Int64).toBitVec = 48#64 from rfl]
          exact addCoordIn_read2 (m := mode) (dst := dst) (p1 := p1) (p2 := p2) (off := 48#64) (v1 := raw1.Y) (v2 := raw2.Y) (ov := old.Y) hptr
            (by dsimp only [CY] at hm; ecancel using hm) (fun hr => by rw [hr]))
      (by intro m hm; rw [hg26_25', show (48 : Int64).toBitVec = 48#64 from rfl]
          exact addCoordIn_read1 (m := mode) (dst := dst) (p1 := p1) (p2 := p2) (off := 48#64) (v1 := raw1.Y) (v2 := raw2.Y) (ov := old.Y) hptr
            (by dsimp only [CY] at hm; ecancel using hm))
      (by intro m hm; rw [hg26_24', show (48 : Int64).toBitVec = 48#64 from rfl]
          have := addCoordIn_write_ready (m := mode) (dst := dst + 48#64) (p1 := p1 + 48#64) (p2 := p2 + 48#64) (v1 := raw1.Y) (v2 := raw2.Y) (ov := old.Y) (by dsimp only [CY] at hm; ecancel using hm)
          ecancel using this)
      fun g27 _ mem27 hg27_sp hg27_24 hg27_25 hg27_26 hg27_27 hg27_28 hg27_29 hm27 => ?_
    let selY : Limbs6 := if p2z then raw1.Y else if p1z then raw2.Y else Y3
    have hg27_sp' : g27.SP.toBitVec = sp := by rw [hg27_sp, hg26_sp']
    have hg27_24' : g27.X24.toBitVec = dst := by rw [hg27_24, hg26_24']
    have hg27_25' : g27.X25.toBitVec = p1 := by rw [hg27_25, hg26_25']
    have hg27_26' : g27.X26.toBitVec = p2 := by rw [hg27_26, hg26_26']
    have hg27_27' : g27.X27.toBitVec = m27 := by rw [hg27_27, hg26_27']
    have hg27_28' : g27.X28.toBitVec = m28 := by rw [hg27_28, hg26_28']
    have hg27_29' : g27.X29.toBitVec = fp := by rw [hg27_29, hg26_29']
    rw [hg26_24', show (48 : Int64).toBitVec = 48#64 from rfl] at hm27
    -- Offsets 237..262: step_ct_select6 for Z
    refine step_ct_select6 (k := k + 237) (spOff := 144) (coordOff := 96)
      (slice_getElem? hk (i := 237) rfl) (slice_getElem? hk (i := 238) rfl)
      (slice_getElem? hk (i := 239) rfl) (slice_getElem? hk (i := 240) rfl)
      (slice_getElem? hk (i := 241) rfl) (slice_getElem? hk (i := 242) rfl)
      (slice_getElem? hk (i := 243) rfl) (slice_getElem? hk (i := 244) rfl)
      (slice_getElem? hk (i := 245) rfl) (slice_getElem? hk (i := 246) rfl)
      (slice_getElem? hk (i := 247) rfl) (slice_getElem? hk (i := 248) rfl)
      (slice_getElem? hk (i := 249) rfl) (slice_getElem? hk (i := 250) rfl)
      (slice_getElem? hk (i := 251) rfl) (slice_getElem? hk (i := 252) rfl)
      (slice_getElem? hk (i := 253) rfl) (slice_getElem? hk (i := 254) rfl)
      (slice_getElem? hk (i := 255) rfl) (slice_getElem? hk (i := 256) rfl)
      (slice_getElem? hk (i := 257) rfl) (slice_getElem? hk (i := 258) rfl)
      (slice_getElem? hk (i := 259) rfl) (slice_getElem? hk (i := 260) rfl)
      (slice_getElem? hk (i := 261) rfl) (slice_getElem? hk (i := 262) rfl)
      (v3 := Z3) (v2 := raw2.Z) (v1 := raw1.Z) (old := AddCoordOld mode raw1.Z raw2.Z old.Z)
      (p1z := p1z) (p2z := p2z)
      (P := ScRest ⋆ Limbs6At dst selX ⋆ AddCoordKeep mode p1 p2 raw1.X raw2.X ⋆
        Limbs6At (dst + 48#64) selY ⋆ AddCoordKeep mode (p1 + 48#64) (p2 + 48#64) raw1.Y raw2.Y ⋆ CZ)
      (R_out := ScRest ⋆ Limbs6At dst selX ⋆ AddCoordKeep mode p1 p2 raw1.X raw2.X ⋆
        Limbs6At (dst + 48#64) selY ⋆ AddCoordKeep mode (p1 + 48#64) (p2 + 48#64) raw1.Y raw2.Y ⋆
        AddCoordKeep mode (p1 + 96#64) (p2 + 96#64) raw1.Z raw2.Z)
      (by dsimp only [EntryAligned]; rw [hg27_sp']; exact hsp_al) hg27_27' hg27_28'
      (by ecancel using hm27)
      (by intro m hm; rw [hg27_sp', show (144 : Int64).toBitVec = 144#64 from rfl]; dsimp only [ScRest] at hm; ecancel using hm)
      (by intro m hm; rw [hg27_26', show (96 : Int64).toBitVec = 96#64 from rfl]
          exact addCoordIn_read2 (m := mode) (dst := dst) (p1 := p1) (p2 := p2) (off := 96#64) (v1 := raw1.Z) (v2 := raw2.Z) (ov := old.Z) hptr
            (by dsimp only [CZ] at hm; ecancel using hm) (fun hr => by rw [hr]))
      (by intro m hm; rw [hg27_25', show (96 : Int64).toBitVec = 96#64 from rfl]
          exact addCoordIn_read1 (m := mode) (dst := dst) (p1 := p1) (p2 := p2) (off := 96#64) (v1 := raw1.Z) (v2 := raw2.Z) (ov := old.Z) hptr
            (by dsimp only [CZ] at hm; ecancel using hm))
      (by intro m hm; rw [hg27_24', show (96 : Int64).toBitVec = 96#64 from rfl]
          have := addCoordIn_write_ready (m := mode) (dst := dst + 96#64) (p1 := p1 + 96#64) (p2 := p2 + 96#64) (v1 := raw1.Z) (v2 := raw2.Z) (ov := old.Z) (by dsimp only [CZ] at hm; ecancel using hm)
          ecancel using this)
      fun g28 _ mem28 _ _ _ _ _ _ hg28_29 hm28 => ?_
    let selZ : Limbs6 := if p2z then raw1.Z else if p1z then raw2.Z else Z3
    let out : RawJacobianPoint := ⟨selX, selY, selZ⟩
    have hg28_29' : g28.X29.toBitVec = fp := by rw [hg28_29, hg27_29']
    -- Offset 263: .Ladd_done:
    refine step_label (slice_getElem? hk (i := 263) rfl) ?_
    -- Pack all 12 scratch slots back into Owned 624 sp and out into AddOut
    have hm28_packed : mem28 =⋆ Ssave ⋆ (Owned 624 sp ⋆ AddOut mode dst p1 p2 raw1 raw2 out ⋆ R) := by
      rw [hg27_24', show (96 : Int64).toBitVec = 96#64 from rfl] at hm28
      dsimp only [ScRest] at hm28
      have h1  := words6_to_owned48 (a := sp + 48#64)  (x := X3)      (by ecancel using hm28)
      have h2  := words6_to_owned48 (a := sp + 96#64)  (x := Y3)      (by ecancel using h1)
      have h3  := words6_to_owned48 (a := sp + 144#64) (x := Z3)      (by ecancel using h2)
      have h4  := words6_to_owned48 (a := sp + 192#64) (x := H)       (by ecancel using h3)
      have h5  := words6_to_owned48 (a := sp + 240#64) (x := twoU1H2) (by ecancel using h4)
      have h6  := words6_to_owned48 (a := sp + 288#64) (x := Rval)    (by ecancel using h5)
      have h7  := words6_to_owned48 (a := sp + 336#64) (x := R2)      (by ecancel using h6)
      have h8  := words6_to_owned48 (a := sp + 384#64) (x := H3)      (by ecancel using h7)
      have h9  := words6_to_owned48 (a := sp + 432#64) (x := U1)      (by ecancel using h8)
      have h10 := words6_to_owned48 (a := sp + 480#64) (x := U1H2)    (by ecancel using h9)
      have h11 := words6_to_owned48 (a := sp + 528#64) (x := S1)      (by ecancel using h10)
      have h12 := words6_to_owned48 (a := sp + 576#64) (x := S1H3)    (by ecancel using h11)
      rw [owned_624_split, addOut_split]; dsimp only [out]; ecancel using h12
    -- Offsets 264..271: restore96EpiloguePoint
    refine step_call_slice (k := k + 264)
      (restore96EpiloguePoint_spec L ra t.regs.X29.toBitVec
        t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec t.regs.X22.toBitVec
        t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec t.regs.X26.toBitVec
        t.regs.X27.toBitVec t.regs.X28.toBitVec
        (Owned 624 sp ⋆ AddOut mode dst p1 p2 raw1 raw2 out ⋆ R))
      (by refine ⟨by rw [hg28_29']; exact hfp_al, by rw [hg28_29', ← hlr]; dsimp only [Ssave] at hm28_packed; exact hm28_packed⟩)
      ?_
      (slice_of_slice hk (off := 264) (sub := restore96EpiloguePoint) rfl (by decide))
    rintro s29 ⟨hsp29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hv29, hm29⟩
    rw [hg28_29'] at hsp29 hm29
    have hout_eq : out =
        (if raw2.Z = .zero then raw1
         else if raw1.Z = .zero then raw2
         else ⟨X3, Y3, Z3⟩) := by
      dsimp only [out, selX, selY, selZ, p1z, p2z]
      by_cases h2 : raw2.Z = .zero
      · simp [h2]
      · by_cases h1 : raw1.Z = .zero
        · simp [h2, h1]
        · simp [h2, h1]
    have hrep_out : JacobianRep out (P + Q) := by
      rw [hout_eq]
      apply EccAlgebra.point_add_proceed_algebra (raw3 := ⟨X3, Y3, Z3⟩) hrep1 hrep2 hbr hX3c hY3c hZ3c
      · dsimp only; rw [hZ3m, hHZ1m, hHm, hU2m, hU1m, hZ1Z1m, hZ2Z2m]; ring
      · dsimp only; rw [hX3m, hX3am, hR2m, h2Um, hH3m, hU1H2m, hH2m, hRm, hS2m, hS1m, hZ13m, hZ23m, hHm, hU2m, hU1m, hZ1Z1m, hZ2Z2m]; ring
      · dsimp only; rw [hY3m, hRU1m, hU1mX3m, hS1H3m, hH3m, hU1H2m, hH2m, hRm, hS2m, hS1m, hZ13m, hZ23m, hHm, hU2m, hU1m, hZ1Z1m, hZ2Z2m]; ring
    refine ⟨rfl, out, hrep_out,
      ⟨⟨by rw [hsp29]; dsimp only [fp, sp0]; bv_omega,
        ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
         UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
         UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
         UInt64.eq_of_toBitVec_eq h25, UInt64.eq_of_toBitVec_eq h26,
         UInt64.eq_of_toBitVec_eq h27, UInt64.eq_of_toBitVec_eq h28,
         UInt64.eq_of_toBitVec_eq h29⟩,
        by rw [show (720 : Nat) = 624 + 96 from rfl, reserve_split_frame 624 96 sp0 (by omega)]
           dsimp only [sp, fp, sp0] at hm29 ⊢; ecancel using hm29⟩,
       by dsimp only [SavedVRegs]; rw [hv29, hv25, hv24, hv23, hv22, hv21, hv20, hv19, hv17, hv16, hv15, hv14, hv13, hv12,
              hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · -- Branch 2 (fallthrough): x16 = 0 => .Ladd_double => b .Ldouble_shortcut!
    intro hzero16
    dsimp only [Reg64s.getXReg] at hzero16
    rcases hcond.mp hzero16 with ⟨hHz, hRz, hp1z, hp2z⟩
    have hZ1nz : raw1.Z.toFpMont ≠ 0 := by
      have hne : raw1.Z ≠ .zero := by simpa [p1z] using hp1z
      exact fun h => hne ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hZ1c).mp h)
    have hZ2nz : raw2.Z.toFpMont ≠ 0 := by
      have hne : raw2.Z ≠ .zero := by simpa [p2z] using hp2z
      exact fun h => hne ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hZ2c).mp h)
    have hPQ : P = Q := by
      apply EccAlgebra.point_add_eq_of_H_R_zero hrep1 hrep2 hZ1nz hZ2nz
      · have hH0 : H.toFpMont = 0 := (EccAlgebra.limbs6_toFpMont_eq_zero_iff hHc).mpr hHz
        rw [hHm, hU2m, hU1m, hZ1Z1m, hZ2Z2m] at hH0; linear_combination hH0
      · have hR0 : Rval.toFpMont = 0 := (EccAlgebra.limbs6_toFpMont_eq_zero_iff hRc).mpr hRz
        rw [hRm, hS2m, hS1m, hZ13m, hZ23m, hZ1Z1m, hZ2Z2m] at hR0; linear_combination hR0
    -- Offset 109: .Ladd_double:
    refine step_label (slice_getElem? hk (i := 109) rfl) ?_
    -- Offset 110: mov x1, x25; Offset 111: mov x0, x24; Offset 112: add sp, sp, #384
    refine step_orr_rr (k := k + 110) (slice_getElem? hk (i := 110) rfl) ?_
    refine step_orr_rr (k := k + 111) (slice_getElem? hk (i := 111) rfl) ?_
    refine step_add_imm (k := k + 112) (slice_getElem? hk (i := 112) rfl) ?_
    -- Offset 113: b .Ldouble_shortcut
    refine step_b_label (k := k + 113) (slice_getElem? hk (i := 113) rfl) hlbl_dbl ?_
    -- Repack all 12 scratch slots into Owned 384 sp ⋆ Owned 240 (sp + 384#64), and Base into JacIn ⋆ AddDoubleFrame!
    have hm11_dbl : s11.dmem =⋆
        Owned 240 (sp + 384#64) ⋆ Ssave ⋆
        JacIn mode.rEqA dst p1 raw1 (if mode = .r_eq_b then raw2 else old) ⋆
        (Owned 384 sp ⋆ AddDoubleFrame mode p2 raw2 ⋆ R) := by
      have h1  := words6_to_owned48 (a := sp + 48#64)  (x := sc48)  (by ecancel using hm11)
      have h2  := words6_to_owned48 (a := sp + 96#64)  (x := sc96)  (by ecancel using h1)
      have h3  := words6_to_owned48 (a := sp + 144#64) (x := sc144) (by ecancel using h2)
      have h4  := words6_to_owned48 (a := sp + 192#64) (x := H)     (by ecancel using h3)
      have h5  := words6_to_owned48 (a := sp + 240#64) (x := Z1Z1)  (by ecancel using h4)
      have h6  := words6_to_owned48 (a := sp + 288#64) (x := Rval)  (by ecancel using h5)
      have h7  := words6_to_owned48 (a := sp + 336#64) (x := Z2Z2)  (by ecancel using h6)
      have h8  := words6_to_owned48 (a := sp + 384#64) (x := sc384) (by ecancel using h7)
      have h9  := words6_to_owned48 (a := sp + 432#64) (x := U1)    (by ecancel using h8)
      have h10 := words6_to_owned48 (a := sp + 480#64) (x := U2)    (by ecancel using h9)
      have h11 := words6_to_owned48 (a := sp + 528#64) (x := S1)    (by ecancel using h10)
      have h12 := words6_to_owned48 (a := sp + 576#64) (x := S2)    (by ecancel using h11)
      have h624 : s11.dmem =⋆ Owned 624 sp ⋆ Ssave ⋆ AddIn mode dst p1 p2 raw1 raw2 old ⋆ R := by
        rw [owned_624_split, addIn_split]; dsimp only [Base, CX, CY, CZ] at h12; ecancel using h12
      rw [owned_624_split_double, addIn_to_jacIn] at h624
      ecancel using h624
    have hsp_dbl : (gc.SP.toBitVec + (384 : Int64).toBitVec) = sp + 384#64 := by
      rw [hgc_sp', show (384 : Int64).toBitVec = 384#64 from rfl]
    refine eventually_weaken _ _ _ _ ?_
      (double_shortcut_spec hk_dbl ops mode.rEqA raw1 (if mode = .r_eq_b then raw2 else old) P ra
        t.regs.X29.toBitVec t.regs.X19.toBitVec t.regs.X20.toBitVec t.regs.X21.toBitVec
        t.regs.X22.toBitVec t.regs.X23.toBitVec t.regs.X24.toBitVec t.regs.X25.toBitVec
        t.regs.X26.toBitVec t.regs.X27.toBitVec t.regs.X28.toBitVec
        (Owned 384 sp ⋆ AddDoubleFrame mode p2 raw2 ⋆ R) _
        hrep1
        (by simp_xreg_fast; dsimp only [Reg64s.getXReg]
            rw [hgc_24', hgc_25']; simp only [BitVec.zero_or]
            cases mode <;> simp [AddMode.rEqA, AddMode.ValidPtrs] at hptr ⊢
            · exact hptr
            · exact hptr.1)
        (by dsimp only [EntryAligned]; simp_xreg_fast
            rw [hsp_dbl]; have : sp + 384#64 = sp0 - 336#64 := by dsimp only [sp, sp0]; bv_omega
            rw [this]; exact aligned16_sub hsp (by decide))
        (by simp_xreg_fast; rw [hgc_29']; exact hfp_al)
        (by (try dsimp only)
            simp_xreg_fast; dsimp only [Reg64s.getXReg]
            rw [hsp_dbl, hgc_29', hgc_24', hgc_25', ← hlr]
            simp only [BitVec.zero_or]
            dsimp only [Ssave] at hm11_dbl; exact hm11_dbl))
    rintro ⟨st, pc⟩ ⟨hpc, raw3, hrep3, hsp', h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hv', hm'⟩
    (try dsimp only at hsp' hv' hm'); simp_xreg_fast at hsp' hv' hm'
    dsimp only [Reg64s.getXReg] at hsp' hm'
    rw [hgc_29'] at hsp'
    rw [hsp_dbl, hgc_29', hgc_24', hgc_25'] at hm'
    simp only [BitVec.zero_or] at hm'
    refine ⟨hpc, raw3, by rw [← hPQ]; exact hrep3,
      ⟨⟨by rw [hsp']; dsimp only [fp, sp0]; bv_omega,
        ⟨UInt64.eq_of_toBitVec_eq h19, UInt64.eq_of_toBitVec_eq h20,
         UInt64.eq_of_toBitVec_eq h21, UInt64.eq_of_toBitVec_eq h22,
         UInt64.eq_of_toBitVec_eq h23, UInt64.eq_of_toBitVec_eq h24,
         UInt64.eq_of_toBitVec_eq h25, UInt64.eq_of_toBitVec_eq h26,
         UInt64.eq_of_toBitVec_eq h27, UInt64.eq_of_toBitVec_eq h28,
         UInt64.eq_of_toBitVec_eq h29⟩,
        by rw [show (720 : Nat) = 624 + 96 from rfl, reserve_split_frame 624 96 sp0 (by omega),
               owned_624_split_double, ← jacOut_to_addOut]
           dsimp only [sp, fp, sp0] at hm' ⊢; ecancel using hm'⟩,
       by dsimp only [SavedVRegs]; rw [hv', hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

/-! ### All 5 aliasing corollaries for `ecp_nistz384_point_add` -/

theorem ecp_nistz384_point_add_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k k_dbl : Nat}
    (hk : (prog.drop k).take Asm.ecp_nistz384_point_add.length = Asm.ecp_nistz384_point_add)
    (hk_dbl : (prog.drop k_dbl).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_add" ∈ Kraken.Program.labels prog}
    (hlbl_proceed : L.label? ".Ladd_proceed" = some (prog.toExecutable.addrOf (k + 114)))
    (hlbl_dbl : L.label? ".Ldouble_shortcut" = some (prog.toExecutable.addrOf (k_dbl + 9)))
    (ops : FieldOps (L := L) (prog := prog)) [Fact p.Prime]
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        AAPCS64.Call 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X2.toBitVec raw2 ⋆
          JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q) ∧
        FullRet 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X2.toBitVec raw2 ⋆
          JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") hmem_entry L := by
  intro t ⟨h1, h2, hcall⟩
  exact ecp_nistz384_point_add_spec_general hk hk_dbl (hmem_entry := hmem_entry) hlbl_proceed hlbl_dbl ops
    .disjoint raw1 raw2 old P Q ra R t ⟨h1, h2, trivial, hcall⟩

theorem ecp_nistz384_point_add_ra_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k k_dbl : Nat}
    (hk : (prog.drop k).take Asm.ecp_nistz384_point_add.length = Asm.ecp_nistz384_point_add)
    (hk_dbl : (prog.drop k_dbl).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_add" ∈ Kraken.Program.labels prog}
    (hlbl_proceed : L.label? ".Ladd_proceed" = some (prog.toExecutable.addrOf (k + 114)))
    (hlbl_dbl : L.label? ".Ldouble_shortcut" = some (prog.toExecutable.addrOf (k_dbl + 9)))
    (ops : FieldOps (L := L) (prog := prog)) [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.X0 = t.regs.X1 ∧
        AAPCS64.Call 720 (JacAt t.regs.X0.toBitVec raw1 ⋆ JacAt t.regs.X2.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q) ∧
        FullRet 720 (JacAt t.regs.X0.toBitVec raw3 ⋆ JacAt t.regs.X2.toBitVec raw2 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") hmem_entry L := by
  intro t ⟨h1, h2, heq, hcall⟩
  exact ecp_nistz384_point_add_spec_general hk hk_dbl (hmem_entry := hmem_entry) hlbl_proceed hlbl_dbl ops
    .r_eq_a raw1 raw2 raw1 P Q ra R t ⟨h1, h2, congrArg UInt64.toBitVec heq, hcall⟩

theorem ecp_nistz384_point_add_rb_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k k_dbl : Nat}
    (hk : (prog.drop k).take Asm.ecp_nistz384_point_add.length = Asm.ecp_nistz384_point_add)
    (hk_dbl : (prog.drop k_dbl).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_add" ∈ Kraken.Program.labels prog}
    (hlbl_proceed : L.label? ".Ladd_proceed" = some (prog.toExecutable.addrOf (k + 114)))
    (hlbl_dbl : L.label? ".Ldouble_shortcut" = some (prog.toExecutable.addrOf (k_dbl + 9)))
    (ops : FieldOps (L := L) (prog := prog)) [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.X0 = t.regs.X2 ∧
        AAPCS64.Call 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q) ∧
        FullRet 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") hmem_entry L := by
  intro t ⟨h1, h2, heq, hcall⟩
  exact ecp_nistz384_point_add_spec_general hk hk_dbl (hmem_entry := hmem_entry) hlbl_proceed hlbl_dbl ops
    .r_eq_b raw1 raw2 raw2 P Q ra R t ⟨h1, h2, congrArg UInt64.toBitVec heq, hcall⟩

theorem ecp_nistz384_point_add_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k k_dbl : Nat}
    (hk : (prog.drop k).take Asm.ecp_nistz384_point_add.length = Asm.ecp_nistz384_point_add)
    (hk_dbl : (prog.drop k_dbl).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_add" ∈ Kraken.Program.labels prog}
    (hlbl_proceed : L.label? ".Ladd_proceed" = some (prog.toExecutable.addrOf (k + 114)))
    (hlbl_dbl : L.label? ".Ldouble_shortcut" = some (prog.toExecutable.addrOf (k_dbl + 9)))
    (ops : FieldOps (L := L) (prog := prog)) [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.X1 = t.regs.X2 ∧
        AAPCS64.Call 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + P) ∧
        FullRet 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") hmem_entry L := by
  intro t ⟨h1, heq, hcall⟩
  exact ecp_nistz384_point_add_spec_general hk hk_dbl (hmem_entry := hmem_entry) hlbl_proceed hlbl_dbl ops
    .a_eq_b raw1 raw1 old P P ra R t ⟨h1, h1, ⟨congrArg UInt64.toBitVec heq, rfl⟩, hcall⟩

theorem ecp_nistz384_point_add_all_eq_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    {k k_dbl : Nat}
    (hk : (prog.drop k).take Asm.ecp_nistz384_point_add.length = Asm.ecp_nistz384_point_add)
    (hk_dbl : (prog.drop k_dbl).take Asm.ecp_nistz384_point_double.length = Asm.ecp_nistz384_point_double)
    {hmem_entry : "ecp_nistz384_point_add" ∈ Kraken.Program.labels prog}
    (hlbl_proceed : L.label? ".Ladd_proceed" = some (prog.toExecutable.addrOf (k + 114)))
    (hlbl_dbl : L.label? ".Ldouble_shortcut" = some (prog.toExecutable.addrOf (k_dbl + 9)))
    (ops : FieldOps (L := L) (prog := prog)) [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.X0 = t.regs.X1 ∧ t.regs.X1 = t.regs.X2 ∧
        AAPCS64.Call 720 (JacAt t.regs.X0.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + P) ∧
        FullRet 720 (JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") hmem_entry L := by
  intro t ⟨h1, h01, h12, hcall⟩
  exact ecp_nistz384_point_add_spec_general hk hk_dbl (hmem_entry := hmem_entry) hlbl_proceed hlbl_dbl ops
    .all_eq raw1 raw1 raw1 P P ra R t
    ⟨h1, h1, ⟨congrArg UInt64.toBitVec h01, congrArg UInt64.toBitVec h12, rfl⟩, hcall⟩

end P384.PointAdd
