import P384.PointAddAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.AvxRules
open P384.PointCommon
open P384.PointDouble
open P384.PointAddAffine

namespace P384.PointAddProceed

theorem step_mul_mont_stack_in_b {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {oa ob : Int64} {oabv obbv : BitVec 64}
    (ops : AffineFieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (hoa : oa.toBitVec = oabv) (hob : ob.toBitVec = obbv)
    (h0 : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 ob⟩))))))
    (h1 : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.lea (.low .rbp .W64) ⟨some (.reg .rsp), none, .int64 ob⟩))))
    (h2 : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.lea (.low .rsi .W64) ⟨some (.reg .rsp), none, .int64 oa⟩))))
    (h3 : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) ⟨some (.reg .rsp), none, .int64 ob⟩))))
    (h4 : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))))
    {s : MachineData} {a b : Limbs6} {R : DataMem → Prop} {post : @Post MachineState}
    (ha : a.Canonical) (hb : b.Canonical)
    (hmem : s.dmem =⋆
      Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
      LpolyAt lpoly.toBitVec ⋆
      Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
      Limbs6At (s.regs.rsp.toBitVec + obbv) b ⋆ R)
    (hk : ∀ (res : Limbs6) (st : MachineData),
      res.Canonical → res.toFpMont = a.toFpMont * b.toFpMont → RegLimbs st.regs = res →
      st.regs.rsp = s.regs.rsp → st.df = s.df → st.zmms = s.zmms →
      (st.dmem =⋆
        Owned 8 (s.regs.rsp.toBitVec - 8#64) ⋆ Owned 48 s.regs.rsp.toBitVec ⋆
        LpolyAt lpoly.toBitVec ⋆
        Limbs6At (s.regs.rsp.toBitVec + oabv) a ⋆
        Limbs6At (s.regs.rsp.toBitVec + obbv) res ⋆ R) →
      Eventually (step1 prog.toExecutable) post ⟨st, prog.toExecutable.addrOf (k + 5)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  rcases hv with ⟨hnsp, hnsi, hnbp, hndi⟩
  let sp := s.regs.rsp.toBitVec
  have hbl0 : s.dmem =⋆ Word64At (sp + obbv) b.l0 ⋆
      (Word64At (sp + obbv + 8#64) b.l1 ⋆ Word64At (sp + obbv + 16#64) b.l2 ⋆
       Word64At (sp + obbv + 24#64) b.l3 ⋆ Word64At (sp + obbv + 32#64) b.l4 ⋆
       Word64At (sp + obbv + 40#64) b.l5 ⋆
       Owned 8 (sp - 8#64) ⋆ Owned 48 sp ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ R) := by
    have h1' : s.dmem =⋆ Limbs6At (sp + obbv) b ⋆
        (Owned 8 (sp - 8#64) ⋆ Owned 48 sp ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ R) :=
      sep_mp (by dsimp only [sp]; sep_ac) hmem
    rw [Limbs6At] at h1'; exact sep_mp (by sep_ac) h1'
  refine step_mov_rm h0 (val := b.l0) (by dsimp only [Reg64s.get64]; rw [hob]; exact hbl0) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h1 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h2 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp h3 ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hsp1 : (s.regs.set64 v.mulArgReg b.l0).get64 .rsp = sp := by
    rw [get64_set64_ne _ hnsp]; rfl
  have hsp_eq (v1 v2 v3 : BitVec 64) :
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp v1).set64 .rsi v2).set64 .rdi v3).rsp = s.regs.rsp := by
    apply UInt64.eq_of_toBitVec_eq
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp v1).set64 .rsi v2).set64 .rdi v3).get64 .rsp = sp
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1]
  have hsi_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        ob.toBitVec)).rsi.toBitVec = sp + oabv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rsi = sp + oabv
    rw [get64_set64_ne _ (by decide), get64_set64_self, get64_set64_ne _ (by decide), hsp1, hoa]
  have hbp_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        ob.toBitVec)).rbp.toBitVec = sp + obbv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rbp = sp + obbv
    rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self, hsp1, hob]
  have hdi_eq : ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
      ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
      (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).set64 .rdi
      ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
        ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).set64 .rsi
        (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp
          ((s.regs.set64 v.mulArgReg b.l0).get64 .rsp + ob.toBitVec)).get64 .rsp + oa.toBitVec)).get64 .rsp +
        ob.toBitVec)).rdi.toBitVec = sp + obbv := by
    change ((((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _).get64 .rdi = sp + obbv
    rw [get64_set64_self, get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), hsp1, hob]
  refine ops.call_mul_mont h4 ha hb
    (by dsimp only; rw [get64_set64_ne _ hndi.symm, get64_set64_ne _ hnsi.symm,
          get64_set64_ne _ hnbp.symm, get64_set64_self])
    (P := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + obbv) b ⋆ R)
    (R_poly := Limbs6At (sp + oabv) a ⋆ Limbs6At (sp + obbv) b ⋆ R)
    (R_a := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + obbv) b ⋆ R)
    (R_b := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ R)
    (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At (sp + oabv) a ⋆ R)
    (by dsimp only; rw [hsp_eq]; exact sep_mp (by dsimp only [sp]; sep_ac) hmem)
    (fun _ h => sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hsi_eq]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hbp_eq]; exact sep_mp (by sep_ac) h)
    (fun _ h => by dsimp only; rw [hdi_eq]; exact sep_mp (by sep_ac) h)
    fun res st hrc hrm hrl hrsp' _ _ hdf' hzmms' hm' => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hsp_eq, hdi_eq] at hm'
  exact hk res st hrc hrm hrl (hrsp'.trans (hsp_eq _ _ _)) hdf' hzmms' (sep_mp (by sep_ac) hm')

theorem reserve1024_eq (sp : BitVec 64) :
    let sp_b := sp - 1016#64
    Reserve 1024 sp =
      Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
      Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
      Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
      Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
      Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ Owned 48 (sp_b + 912#64) ⋆
      Owned 8 (sp_b + 960#64) ⋆ Owned 48 (sp - 48#64) := by
  dsimp only
  generalize hsp_b : sp - 1016#64 = sp_b
  have h1 : sp - 1024#64 = sp_b - 8#64 := by rw [← hsp_b, BitVec.sub_sub]; rfl
  have h2 : sp_b - 8#64 + 8#64 = sp_b := BitVec.sub_add_cancel _ _
  have h3 : sp_b + 968#64 = sp - 48#64 := by rw [← hsp_b]; bv_omega
  rw [Reserve, show BitVec.ofNat 64 1024 = 1024#64 from rfl, h1]
  rw [show (1024 : Nat) = 8 + 1016 from rfl, Owned.split 8 1016 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl, h2]
  rw [show (1016 : Nat) = 48 + 968 from rfl, Owned.split 48 968 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl]
  rw [show (968 : Nat) = 48 + 920 from rfl, Owned.split 48 920 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 48#64 + 48#64 = sp_b + 96#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (920 : Nat) = 48 + 872 from rfl, Owned.split 48 872 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 96#64 + 48#64 = sp_b + 144#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (872 : Nat) = 48 + 824 from rfl, Owned.split 48 824 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 144#64 + 48#64 = sp_b + 192#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (824 : Nat) = 48 + 776 from rfl, Owned.split 48 776 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 192#64 + 48#64 = sp_b + 240#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (776 : Nat) = 48 + 728 from rfl, Owned.split 48 728 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 240#64 + 48#64 = sp_b + 288#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (728 : Nat) = 48 + 680 from rfl, Owned.split 48 680 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 288#64 + 48#64 = sp_b + 336#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (680 : Nat) = 48 + 632 from rfl, Owned.split 48 632 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 336#64 + 48#64 = sp_b + 384#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (632 : Nat) = 48 + 584 from rfl, Owned.split 48 584 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 384#64 + 48#64 = sp_b + 432#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (584 : Nat) = 48 + 536 from rfl, Owned.split 48 536 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 432#64 + 48#64 = sp_b + 480#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (536 : Nat) = 48 + 488 from rfl, Owned.split 48 488 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 480#64 + 48#64 = sp_b + 528#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (488 : Nat) = 48 + 440 from rfl, Owned.split 48 440 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 528#64 + 48#64 = sp_b + 576#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (440 : Nat) = 48 + 392 from rfl, Owned.split 48 392 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 576#64 + 48#64 = sp_b + 624#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (392 : Nat) = 48 + 344 from rfl, Owned.split 48 344 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 624#64 + 48#64 = sp_b + 672#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (344 : Nat) = 48 + 296 from rfl, Owned.split 48 296 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 672#64 + 48#64 = sp_b + 720#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (296 : Nat) = 48 + 248 from rfl, Owned.split 48 248 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 720#64 + 48#64 = sp_b + 768#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (248 : Nat) = 48 + 200 from rfl, Owned.split 48 200 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 768#64 + 48#64 = sp_b + 816#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (200 : Nat) = 48 + 152 from rfl, Owned.split 48 152 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 816#64 + 48#64 = sp_b + 864#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (152 : Nat) = 48 + 104 from rfl, Owned.split 48 104 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 864#64 + 48#64 = sp_b + 912#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (104 : Nat) = 48 + 56 from rfl, Owned.split 48 56 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl,
      show sp_b + 912#64 + 48#64 = sp_b + 960#64 by rw [BitVec.add_assoc]; rfl]
  rw [show (56 : Nat) = 8 + 48 from rfl, Owned.split 8 48 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl,
      show sp_b + 960#64 + 8#64 = sp_b + 968#64 by rw [BitVec.add_assoc]; rfl, h3]
  ac_rfl

theorem reserve1024_eq_624_add_400 (sp : BitVec 64) :
    Reserve 1024 sp = Owned 624 ((sp - 1016#64) - 8#64) ⋆ Reserve 400 sp := by
  rw [Reserve, Reserve,
      show BitVec.ofNat 64 1024 = 1024#64 from rfl,
      show BitVec.ofNat 64 400 = 400#64 from rfl,
      show sp - 1024#64 = (sp - 1016#64) - 8#64 by rw [BitVec.sub_sub]; rfl,
      show (1024 : Nat) = 624 + 400 from rfl,
      Owned.split 624 400 _ (by omega),
      show BitVec.ofNat 64 624 = 624#64 from rfl,
      show ((sp - 1016#64) - 8#64) + 624#64 = sp - 400#64 by bv_omega]

structure PointAddLabels where
  entry    : Label
  body     : Label
  proceed  : Label
  double   : Label
  dblShort : Label
  done     : Label
  epilogue : Label

def pointAddLabelsNohw : PointAddLabels :=
  { entry    := "ecp_nistz384_point_add_nohw"
    body     := ".Lpoint_addq_body"
    proceed  := ".Ladd_proceedq"
    double   := ".Ladd_doubleq"
    dblShort := ".Lpoint_double_shortcutq"
    done     := ".Ladd_doneq"
    epilogue := ".Lpoint_addq_epilogue" }

def pointAddLabelsAdx : PointAddLabels :=
  { entry    := "ecp_nistz384_point_add_adx"
    body     := ".Lpoint_addx_body"
    proceed  := ".Ladd_proceedx"
    double   := ".Ladd_doublex"
    dblShort := ".Lpoint_double_shortcutx"
    done     := ".Ladd_donex"
    epilogue := ".Lpoint_addx_epilogue" }

def pointAddDir (v : FieldVariant) (L : PointAddLabels) (i : Nat) (d : Directive) : Directive :=
  match i with
  | 0   => .label L.entry
  | 8   => .label L.body
  | 74  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 82  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 83  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 912⟩))))
  | 87  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 88  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 768⟩))))
  | 92  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 93  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 720⟩))))
  | 97  => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 98  => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 864⟩))))
  | 102 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 105 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 114 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 672⟩))))
  | 118 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 119 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 816⟩))))
  | 123 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 126 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 136 => .instr (.regular .W64 .W64 (.jcc .nz L.proceed))
  | 138 => .instr (.regular .W64 .W64 (.jcc .z L.double))
  | 150 => .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label L.done) .after_current_instruction))))
  | 152 => .label L.double
  | 156 => .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label L.dblShort) .after_current_instruction))))
  | 158 => .label L.proceed
  | 166 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 167 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 768⟩))))
  | 171 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 179 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSqrMont) .after_current_instruction))))
  | 180 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 912⟩))))
  | 184 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 185 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 96⟩))))
  | 189 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 190 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 336⟩))))
  | 194 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 224 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSub) .after_current_instruction))))
  | 227 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 230 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSub) .after_current_instruction))))
  | 231 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 288⟩))))
  | 235 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 236 => .instr (.regular .W64 .W64 (.mov (.reg (.low v.mulArgReg .W64)) (.regOrMem (.mem ⟨some (.reg .rsp), none, .int64 576⟩))))
  | 240 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblMulMont) .after_current_instruction))))
  | 243 => .instr (.regular .W64 .W64 (.call (.rel (.sub (.label v.lblSubFrom) .after_current_instruction))))
  | 344 => .label L.done
  | 353 => .label L.epilogue
  | _   => d

def pointAddProg (v : FieldVariant) (L : PointAddLabels) : Program :=
  AsmE.point_add_nohw.zipIdx.map fun (d, i) => pointAddDir v L i d

theorem pointAddProg_nohw_eq :
    pointAddProg variantNohw pointAddLabelsNohw = AsmE.point_add_nohw := rfl

theorem pointAddProg_adx_eq :
    pointAddProg variantAdx pointAddLabelsAdx = AsmE.point_add_adx := rfl

theorem pointAddProg_len (v : FieldVariant) (L : PointAddLabels) :
    (pointAddProg v L).length = 355 := rfl

theorem pointAddProg_get {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {L : PointAddLabels}
    (hk : (pointAddProg v L).IsInfixAt prog k)
    (i : Nat) (hi : i < 355) :
    prog[k + i]? = some (pointAddDir v L i (AsmE.point_add_nohw[i]'hi)) := by
  have hlen : (pointAddProg v L).length = 355 := pointAddProg_len v L
  have h1 := List.IsInfixAt.getElem?_eq hk (i := i) (by rw [hlen]; exact hi) rfl
  rw [h1]
  simp only [pointAddProg, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]; rfl

theorem pointAddProg_push6 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {L : PointAddLabels}
    (hk : (pointAddProg v L).IsInfixAt prog k) :
    push6CalleeSavedProg.IsInfixAt prog (k + 1) := by
  have hsub : ((pointAddProg v L).drop 1).take 6 = push6CalleeSavedProg := rfl
  exact isInfixAt_slice (m := 1) (len := 6) (by rw [pointAddProg_len]; omega) hsub hk

theorem pointAddProg_mul2 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {L : PointAddLabels}
    (hk : (pointAddProg v L).IsInfixAt prog k) :
    inlineMulBy2Prog.IsInfixAt prog (k + 195) := by
  have hsub : ((pointAddProg v L).drop 195).take 27 = inlineMulBy2Prog := rfl
  exact isInfixAt_slice (m := 195) (len := 27) (by rw [pointAddProg_len]; omega) hsub hk

theorem pointAddProg_rest6 {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {L : PointAddLabels}
    (hk : (pointAddProg v L).IsInfixAt prog k) :
    (restore6AndRetProg L.epilogue).IsInfixAt prog (k + 346) := by
  have hsub : (pointAddProg v L).drop 346 = restore6AndRetProg L.epilogue := rfl
  exact hsub ▸ isInfixAt_split_drop (m := 346) (by rw [pointAddProg_len]; omega) hk

theorem point_add_done_core {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {L : PointAddLabels}
    {lpoly llone ra : Int64}
    (hk : (pointAddProg v L).IsInfixAt prog k)
    {s t0 : MachineData} {res : RawJacobianPoint} {R_out : DataMem → Prop}
    (hrsp : s.regs.rsp.toBitVec = t0.regs.rsp.toBitVec - 1016#64)
    (hdf : s.df = false)
    (hmem : s.dmem =⋆
      RetCell ra t0.regs.rsp.toBitVec ⋆
      Saved6At t0.regs.rsp.toBitVec
        t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆
      Owned 8 ((t0.regs.rsp.toBitVec - 1016#64) - 8#64) ⋆
      Owned 48 (t0.regs.rsp.toBitVec - 1016#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 48#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 96#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 144#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 192#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 240#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 288#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 336#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 384#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 432#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 480#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 528#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 576#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 624#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 672#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 720#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 768#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 816#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 864#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 912#64) ⋆
      Owned 8 ((t0.regs.rsp.toBitVec - 1016#64) + 960#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
      JacAt t0.regs.rdi.toBitVec res ⋆ R_out) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t0 st.data ∧
        st.data.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆
          Reserve 1024 t0.regs.rsp.toBitVec ⋆
          LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t0.regs.rdi.toBitVec res ⋆ R_out)
      ⟨s, prog.toExecutable.addrOf (k + 344)⟩ := by
  have hstep := pointAddProg_get hk
  refine step_label (hstep 344 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_lea_disp (hstep 345 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine eventually_weaken _ _ _ _ ?_
    (step_restore6_and_ret (pointAddProg_rest6 hk) (t0 := t0) (ra := ra)
      (R := Owned 8 ((t0.regs.rsp.toBitVec - 1016#64) - 8#64) ⋆
        Owned 48 (t0.regs.rsp.toBitVec - 1016#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 48#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 96#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 144#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 192#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 240#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 288#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 336#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 384#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 432#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 480#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 528#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 576#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 624#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 672#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 720#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 768#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 816#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 864#64) ⋆
        Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 912#64) ⋆
        Owned 8 ((t0.regs.rsp.toBitVec - 1016#64) + 960#64) ⋆
        LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
        JacAt t0.regs.rdi.toBitVec res ⋆ R_out)
      (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
          rw [hrsp, show (1016 : Int64).toBitVec = 1016#64 from rfl, BitVec.sub_add_cancel])
      hdf (sep_mp (by sep_ac) hmem))
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  refine ⟨hpc', hrsp', hdf', hsaved', ?_⟩
  rw [reserve1024_eq t0.regs.rsp.toBitVec]
  exact sep_mp (by sep_ac) hm'

theorem point_add_proceed_core {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {L : PointAddLabels} {lpoly llone ra : Int64}
    (hk : (pointAddProg v L).IsInfixAt prog k)
    (ops : AffineFieldOps (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    {s t0 : MachineData} {raw1 raw2 old : RawJacobianPoint} {P Q : JacobianPoint}
    {H Z1Z1 R_v Z2Z2 s288 U1 U2 S1 S2 s528 s576 s624 : Limbs6}
    {R_out : DataMem → Prop}
    (hrep1 : JacobianRep raw1 P) (hrep2 : JacobianRep raw2 Q)
    (hbr : raw1.Z = .zero ∨ raw2.Z = .zero ∨
           raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
           raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) ≠ 0)
    (hHc : H.Canonical) (hRc : R_v.Canonical) (hU1c : U1.Canonical) (hS1c : S1.Canonical)
    (hU1m : U1.toFpMont = raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont))
    (hS1m : S1.toFpMont = raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)))
    (hHm : H.toFpMont = raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) - U1.toFpMont)
    (hRm : R_v.toFpMont = raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) - S1.toFpMont)
    (hrsp : s.regs.rsp.toBitVec = t0.regs.rsp.toBitVec - 1016#64)
    (halign : (t0.regs.rsp.toBitVec - 1016#64).toNat % 16 = 0)
    (hdf : s.df = false)
    (hz0 : (s.zmms.get (.xmm .mm0)).take 64 = t0.regs.rdi.toBitVec)
    (hz5 : s.zmms.get (.xmm .mm5) = if decide (raw1.Z = .zero) then BitVec.allOnes 128 else 0#128)
    (hz4 : s.zmms.get (.xmm .mm4) = if decide (raw2.Z = .zero) then BitVec.allOnes 128 else 0#128)
    (hmem : s.dmem =⋆
      RetCell ra t0.regs.rsp.toBitVec ⋆
      Saved6At t0.regs.rsp.toBitVec
        t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆
      Owned 8 ((t0.regs.rsp.toBitVec - 1016#64) - 8#64) ⋆
      Owned 48 (t0.regs.rsp.toBitVec - 1016#64) ⋆
      Owned 48 ((t0.regs.rsp.toBitVec - 1016#64) + 48#64) ⋆
      Owned 8 ((t0.regs.rsp.toBitVec - 1016#64) + 960#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 96#64) H ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 144#64) Z1Z1 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 192#64) R_v ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 240#64) Z2Z2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 288#64) s288 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 336#64) U1 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 384#64) U2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 432#64) S1 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 480#64) S2 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 528#64) s528 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 576#64) s576 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 624#64) s624 ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 672#64) raw1.X ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 720#64) raw1.Y ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 768#64) raw1.Z ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 816#64) raw2.X ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 864#64) raw2.Y ⋆
      Limbs6At ((t0.regs.rsp.toBitVec - 1016#64) + 912#64) raw2.Z ⋆
      JacAt t0.regs.rdi.toBitVec old ⋆ R_out) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : RawJacobianPoint,
          JacobianRep res (P + Q) ∧
          st.data.regs.rsp.toBitVec = t0.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t0 st.data ∧
          st.data.dmem =⋆ Owned 8 t0.regs.rsp.toBitVec ⋆
            Reserve 1024 t0.regs.rsp.toBitVec ⋆
            LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
            JacAt t0.regs.rdi.toBitVec res ⋆ R_out)
      ⟨s, prog.toExecutable.addrOf (k + 158)⟩ := by
  let sp := t0.regs.rsp.toBitVec
  let sp_b := sp - 1016#64
  let out_ptr := t0.regs.rdi.toBitVec
  let sv := Saved6At sp t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
              t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec
  let F_in := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b + 960#64) ⋆
              Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
              Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆
              JacAt out_ptr old ⋆ R_out
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  have hZ2c : raw2.Z.Canonical := hrep2.2.2.1
  have hstep := pointAddProg_get hk
  refine step_label (hstep 158 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_load_sqr_stack_out (k := k + 159) ops (oa := 192) (od := 240) (oabv := 192#64) (odbv := 240#64) rfl rfl
    (hstep 159 (by omega)) (by rw [Nat.add_assoc]; exact hstep 160 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 161 (by omega)) (by rw [Nat.add_assoc]; exact hstep 162 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 163 (by omega)) (by rw [Nat.add_assoc]; exact hstep 164 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 165 (by omega)) (by rw [Nat.add_assoc]; exact hstep 166 (by omega))
    hRc
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆
      Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U2 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
      Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) s624 ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hrsp]; dsimp only [F_in, sv, sp, sp_b, out_ptr]; exact sep_mp (by sep_ac) hmem)
    fun R2 s1 hR2c hR2m _ hs1_sp hs1_df hs1_z hm1 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs1_sp_bv : s1.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs1_sp).trans hrsp
  rw [hrsp] at hm1
  refine step_mul_mont_stack_out (k := k + 167) ops hv (oa := 96) (ob := 768) (od := 624)
    (oabv := 96#64) (obbv := 768#64) (odbv := 624#64) rfl rfl rfl
    (hstep 167 (by omega)) (by rw [Nat.add_assoc]; exact hstep 168 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 169 (by omega)) (by rw [Nat.add_assoc]; exact hstep 170 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 171 (by omega))
    hHc hZ1c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 144#64) Z1Z1 ⋆
      Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 240#64) R2 ⋆ Limbs6At (sp_b + 288#64) s288 ⋆
      Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆
      Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆
      Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs1_sp_bv]; exact sep_mp (by sep_ac) hm1)
    fun HZ1 s2 hHZ1c hHZ1m _ hs2_sp _ _ hs2_df hs2_z hm2 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs2_sp_bv : s2.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs2_sp).trans hs1_sp_bv
  rw [hs1_sp_bv] at hm2
  refine step_load_sqr_stack_out (k := k + 172) ops (oa := 96) (od := 144) (oabv := 96#64) (odbv := 144#64) rfl rfl
    (hstep 172 (by omega)) (by rw [Nat.add_assoc]; exact hstep 173 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 174 (by omega)) (by rw [Nat.add_assoc]; exact hstep 175 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 176 (by omega)) (by rw [Nat.add_assoc]; exact hstep 177 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 178 (by omega)) (by rw [Nat.add_assoc]; exact hstep 179 (by omega))
    hHc
    (R := LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 240#64) R2 ⋆
      Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U2 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
      Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) HZ1 ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs2_sp_bv]; exact sep_mp (by sep_ac) hm2)
    fun H2 s3 hH2c hH2m _ hs3_sp hs3_df hs3_z hm3 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs3_sp_bv : s3.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs3_sp).trans hs2_sp_bv
  rw [hs2_sp_bv] at hm3
  refine step_mul_mont_stack_in (k := k + 180) ops hv (oa := 624) (ob := 912) (oabv := 624#64) (obbv := 912#64) rfl rfl
    (hstep 180 (by omega)) (by rw [Nat.add_assoc]; exact hstep 181 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 182 (by omega)) (by rw [Nat.add_assoc]; exact hstep 183 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 184 (by omega))
    hHZ1c hZ2c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) H ⋆
      Limbs6At (sp_b + 144#64) H2 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 240#64) R2 ⋆
      Limbs6At (sp_b + 288#64) s288 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U2 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
      Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆ F_in)
    (by rw [hs3_sp_bv]; exact sep_mp (by sep_ac) hm3)
    fun Z3 s4 hZ3c hZ3m _ hs4_sp _ _ hs4_df hs4_z hm4 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs4_sp_bv : s4.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs4_sp).trans hs3_sp_bv
  rw [hs3_sp_bv] at hm4
  refine step_mul_mont_stack_out (k := k + 185) ops hv (oa := 144) (ob := 96) (od := 288)
    (oabv := 144#64) (obbv := 96#64) (odbv := 288#64) rfl rfl rfl
    (hstep 185 (by omega)) (by rw [Nat.add_assoc]; exact hstep 186 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 187 (by omega)) (by rw [Nat.add_assoc]; exact hstep 188 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 189 (by omega))
    hH2c hHc
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
      Limbs6At (sp_b + 240#64) R2 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U2 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
      Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) Z3 ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs4_sp_bv]; exact sep_mp (by sep_ac) hm4)
    fun H3 s5 hH3c hH3m _ hs5_sp _ _ hs5_df hs5_z hm5 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs5_sp_bv : s5.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs5_sp).trans hs4_sp_bv
  rw [hs4_sp_bv] at hm5
  refine step_mul_mont_stack_out (k := k + 190) ops hv (oa := 144) (ob := 336) (od := 384)
    (oabv := 144#64) (obbv := 336#64) (odbv := 384#64) rfl rfl rfl
    (hstep 190 (by omega)) (by rw [Nat.add_assoc]; exact hstep 191 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 192 (by omega)) (by rw [Nat.add_assoc]; exact hstep 193 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 194 (by omega))
    hH2c hU1c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) H ⋆
      Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 240#64) R2 ⋆ Limbs6At (sp_b + 288#64) H3 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) s528 ⋆
      Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) Z3 ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs5_sp_bv]; exact sep_mp (by sep_ac) hm5)
    fun U1H2 s6 hU1H2c hU1H2m hU1H2_rl hs6_sp _ _ hs6_df hs6_z hm6 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs6_sp_bv : s6.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs6_sp).trans hs5_sp_bv
  rw [hs5_sp_bv] at hm6
  refine step_inline_mul_by_2 (pointAddProg_mul2 hk) ops.hlpoly hU1H2c hU1H2_rl
    (R := Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆
      Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) H2 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
      Limbs6At (sp_b + 240#64) R2 ⋆ Limbs6At (sp_b + 288#64) H3 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆
      Limbs6At (sp_b + 384#64) U1H2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆
      Limbs6At (sp_b + 528#64) s528 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆ Limbs6At (sp_b + 624#64) Z3 ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (sep_mp (by sep_ac) hm6)
    fun twoU1H2 g7 _ h2Uc _ h2Um h2U_rl hg7_sp => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hg7_sp_bv : g7.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hg7_sp).trans hs6_sp_bv
  refine step_sub_stack_out (k := k + 222) ops (oa := 240) (od := 528) (oabv := 240#64) (odbv := 528#64) rfl rfl
    (hstep 222 (by omega)) (by rw [Nat.add_assoc]; exact hstep 223 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 224 (by omega))
    hR2c h2Uc h2U_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) H2 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
      Limbs6At (sp_b + 288#64) H3 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U1H2 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆
      Limbs6At (sp_b + 624#64) Z3 ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by dsimp only; rw [hg7_sp_bv]; exact sep_mp (by sep_ac) hm6)
    fun X3t s8 hX3tc hX3tm hX3t_rl hs8_sp hs8_df hs8_z hm8 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs8_sp_bv : s8.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs8_sp).trans hg7_sp_bv
  rw [hg7_sp_bv] at hm8
  refine step_sub_from_stack_out (k := k + 225) ops (ob := 288) (od := 528) (obbv := 288#64) (odbv := 528#64) rfl rfl
    (hstep 225 (by omega)) (by rw [Nat.add_assoc]; exact hstep 226 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 227 (by omega))
    hX3tc hH3c hX3t_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) H2 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
      Limbs6At (sp_b + 240#64) R2 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U1H2 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 576#64) s576 ⋆
      Limbs6At (sp_b + 624#64) Z3 ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs8_sp_bv]; exact sep_mp (by sep_ac) hm8)
    fun X3 s9 hX3c hX3m hX3_rl hs9_sp hs9_df hs9_z hm9 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs9_sp_bv : s9.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs9_sp).trans hs8_sp_bv
  rw [hs8_sp_bv] at hm9
  refine step_sub_stack_out (k := k + 228) ops (oa := 384) (od := 576) (oabv := 384#64) (odbv := 576#64) rfl rfl
    (hstep 228 (by omega)) (by rw [Nat.add_assoc]; exact hstep 229 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 230 (by omega))
    hU1H2c hX3c hX3_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) H2 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
      Limbs6At (sp_b + 240#64) R2 ⋆ Limbs6At (sp_b + 288#64) H3 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆
      Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 480#64) S2 ⋆ Limbs6At (sp_b + 528#64) X3 ⋆
      Limbs6At (sp_b + 624#64) Z3 ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs9_sp_bv]; exact sep_mp (by sep_ac) hm9)
    fun UmX s10 hUmXc hUmXm _ hs10_sp hs10_df hs10_z hm10 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs10_sp_bv : s10.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs10_sp).trans hs9_sp_bv
  rw [hs9_sp_bv] at hm10
  refine step_mul_mont_stack_out (k := k + 231) ops hv (oa := 432) (ob := 288) (od := 480)
    (oabv := 432#64) (obbv := 288#64) (odbv := 480#64) rfl rfl rfl
    (hstep 231 (by omega)) (by rw [Nat.add_assoc]; exact hstep 232 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 233 (by omega)) (by rw [Nat.add_assoc]; exact hstep 234 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 235 (by omega))
    hS1c hH3c
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) H ⋆
      Limbs6At (sp_b + 144#64) H2 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 240#64) R2 ⋆
      Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U1H2 ⋆ Limbs6At (sp_b + 528#64) X3 ⋆
      Limbs6At (sp_b + 576#64) UmX ⋆ Limbs6At (sp_b + 624#64) Z3 ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs10_sp_bv]; exact sep_mp (by sep_ac) hm10)
    fun S1H3 s11 hS1H3c hS1H3m _ hs11_sp _ _ hs11_df hs11_z hm11 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs11_sp_bv : s11.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs11_sp).trans hs10_sp_bv
  rw [hs10_sp_bv] at hm11
  refine step_mul_mont_stack_in_b (k := k + 236) ops hv (oa := 192) (ob := 576) (oabv := 192#64) (obbv := 576#64) rfl rfl
    (hstep 236 (by omega)) (by rw [Nat.add_assoc]; exact hstep 237 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 238 (by omega)) (by rw [Nat.add_assoc]; exact hstep 239 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 240 (by omega))
    hRc hUmXc
    (R := Owned 48 (sp_b + 48#64) ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At (sp_b + 96#64) H ⋆
      Limbs6At (sp_b + 144#64) H2 ⋆ Limbs6At (sp_b + 240#64) R2 ⋆ Limbs6At (sp_b + 288#64) H3 ⋆
      Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U1H2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆
      Limbs6At (sp_b + 480#64) S1H3 ⋆ Limbs6At (sp_b + 528#64) X3 ⋆ Limbs6At (sp_b + 624#64) Z3 ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs11_sp_bv]; exact sep_mp (by sep_ac) hm11)
    fun Rm s12 hRmc hRmm hRm_rl hs12_sp hs12_df hs12_z hm12 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs12_sp_bv : s12.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs12_sp).trans hs11_sp_bv
  rw [hs11_sp_bv] at hm12
  refine step_sub_from_stack_out (k := k + 241) ops (ob := 480) (od := 576) (obbv := 480#64) (odbv := 576#64) rfl rfl
    (hstep 241 (by omega)) (by rw [Nat.add_assoc]; exact hstep 242 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 243 (by omega))
    hRmc hS1H3c hRm_rl
    (R := Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) H2 ⋆ Limbs6At (sp_b + 192#64) R_v ⋆
      Limbs6At (sp_b + 240#64) R2 ⋆ Limbs6At (sp_b + 288#64) H3 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆
      Limbs6At (sp_b + 384#64) U1H2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆ Limbs6At (sp_b + 528#64) X3 ⋆
      Limbs6At (sp_b + 624#64) Z3 ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_in)
    (by rw [hs12_sp_bv]; exact sep_mp (by sep_ac) hm12)
    fun Y3 s13 hY3c hY3m _ hs13_sp hs13_df hs13_z hm13 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hs13_sp_bv : s13.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs13_sp).trans hs12_sp_bv
  rw [hs12_sp_bv] at hm13
  have hs13_z_eq : s13.zmms = s.zmms :=
    hs13_z.trans (hs12_z.trans (hs11_z.trans (hs10_z.trans (hs9_z.trans (hs8_z.trans
      (hs6_z.trans (hs5_z.trans (hs4_z.trans (hs3_z.trans (hs2_z.trans hs1_z))))))))))
  have hs13_df_eq : s13.df = false :=
    hs13_df.trans (hs12_df.trans (hs11_df.trans (hs10_df.trans (hs9_df.trans (hs8_df.trans
      (hs6_df.trans (hs5_df.trans (hs4_df.trans (hs3_df.trans (hs2_df.trans (hs1_df.trans hdf)))))))))))
  refine step_movq_xmm_r64 (hstep 244 (by omega)) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hdi_245 : (s13.regs.set64 .rdi ((s13.zmms.get (.xmm .mm0)).take 64)).rdi.toBitVec = out_ptr := by
    dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs13_z_eq]; exact hz0
  have hrsp_245 : (s13.regs.set64 .rdi ((s13.zmms.get (.xmm .mm0)).take 64)).rsp.toBitVec = sp_b := hs13_sp_bv
  let c1 := decide (raw1.Z = .zero)
  let c2 := decide (raw2.Z = .zero)
  let F_ct := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆
              Owned 48 (sp_b + 48#64) ⋆ Owned 8 (sp_b + 960#64) ⋆
              LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
              Limbs6At (sp_b + 96#64) H ⋆ Limbs6At (sp_b + 144#64) H2 ⋆
              Limbs6At (sp_b + 192#64) R_v ⋆ Limbs6At (sp_b + 240#64) R2 ⋆
              Limbs6At (sp_b + 288#64) H3 ⋆ Limbs6At (sp_b + 336#64) U1 ⋆
              Limbs6At (sp_b + 384#64) U1H2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆
              Limbs6At (sp_b + 480#64) S1H3 ⋆ R_out
  refine step_ct_select48_mem (k := k + 245) (d3 := 624) (d2 := 912) (d1 := 768) (dout := 96)
    (hstep 245 (by omega)) (by rw [Nat.add_assoc]; exact hstep 246 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 247 (by omega)) (by rw [Nat.add_assoc]; exact hstep 248 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 249 (by omega)) (by rw [Nat.add_assoc]; exact hstep 250 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 251 (by omega)) (by rw [Nat.add_assoc]; exact hstep 252 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 253 (by omega)) (by rw [Nat.add_assoc]; exact hstep 254 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 255 (by omega)) (by rw [Nat.add_assoc]; exact hstep 256 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 257 (by omega)) (by rw [Nat.add_assoc]; exact hstep 258 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 259 (by omega)) (by rw [Nat.add_assoc]; exact hstep 260 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 261 (by omega)) (by rw [Nat.add_assoc]; exact hstep 262 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 263 (by omega)) (by rw [Nat.add_assoc]; exact hstep 264 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 265 (by omega)) (by rw [Nat.add_assoc]; exact hstep 266 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 267 (by omega)) (by rw [Nat.add_assoc]; exact hstep 268 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 269 (by omega)) (by rw [Nat.add_assoc]; exact hstep 270 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 271 (by omega)) (by rw [Nat.add_assoc]; exact hstep 272 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 273 (by omega)) (by rw [Nat.add_assoc]; exact hstep 274 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 275 (by omega)) (by rw [Nat.add_assoc]; exact hstep 276 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 277 (by omega))
    (c1 := c1) (c2 := c2) (x3 := Z3) (x2 := raw2.Z) (x1 := raw1.Z) (old := old.Z)
    (R := Limbs6At (sp_b + 528#64) X3 ⋆ Limbs6At (sp_b + 576#64) Y3 ⋆
      Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
      Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆
      Limbs6At out_ptr old.X ⋆ Limbs6At (out_ptr + 48#64) old.Y ⋆ F_ct)
    (by rw [hs13_z_eq]; exact hz5) (by rw [hs13_z_eq]; exact hz4)
    (by rw [hrsp_245, show (624 : Int64).toBitVec = 624#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (912 : Int64).toBitVec = 912#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (768 : Int64).toBitVec = 768#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, hdi_245, show (624 : Int64).toBitVec = 624#64 from rfl,
            show (912 : Int64).toBitVec = 912#64 from rfl, show (768 : Int64).toBitVec = 768#64 from rfl,
            show (96 : Int64).toBitVec = 96#64 from rfl]
        dsimp only [F_in, JacAt] at hm13; dsimp only [F_ct]; exact sep_mp (by sep_ac) hm13)
    fun z14 m14 hz14_5 hz14_4 hm14 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_245, hdi_245, show (624 : Int64).toBitVec = 624#64 from rfl,
      show (912 : Int64).toBitVec = 912#64 from rfl, show (768 : Int64).toBitVec = 768#64 from rfl,
      show (96 : Int64).toBitVec = 96#64 from rfl] at hm14
  let resZ := if c2 then raw1.Z else if c1 then raw2.Z else Z3
  refine step_ct_select48_mem (k := k + 278) (d3 := 528) (d2 := 816) (d1 := 672) (dout := 0)
    (hstep 278 (by omega)) (by rw [Nat.add_assoc]; exact hstep 279 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 280 (by omega)) (by rw [Nat.add_assoc]; exact hstep 281 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 282 (by omega)) (by rw [Nat.add_assoc]; exact hstep 283 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 284 (by omega)) (by rw [Nat.add_assoc]; exact hstep 285 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 286 (by omega)) (by rw [Nat.add_assoc]; exact hstep 287 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 288 (by omega)) (by rw [Nat.add_assoc]; exact hstep 289 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 290 (by omega)) (by rw [Nat.add_assoc]; exact hstep 291 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 292 (by omega)) (by rw [Nat.add_assoc]; exact hstep 293 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 294 (by omega)) (by rw [Nat.add_assoc]; exact hstep 295 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 296 (by omega)) (by rw [Nat.add_assoc]; exact hstep 297 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 298 (by omega)) (by rw [Nat.add_assoc]; exact hstep 299 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 300 (by omega)) (by rw [Nat.add_assoc]; exact hstep 301 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 302 (by omega)) (by rw [Nat.add_assoc]; exact hstep 303 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 304 (by omega)) (by rw [Nat.add_assoc]; exact hstep 305 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 306 (by omega)) (by rw [Nat.add_assoc]; exact hstep 307 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 308 (by omega)) (by rw [Nat.add_assoc]; exact hstep 309 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 310 (by omega))
    (c1 := c1) (c2 := c2) (x3 := X3) (x2 := raw2.X) (x1 := raw1.X) (old := old.X)
    (R := Limbs6At (sp_b + 624#64) Z3 ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆
      Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 576#64) Y3 ⋆
      Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆
      Limbs6At (out_ptr + 48#64) old.Y ⋆ Limbs6At (out_ptr + 96#64) resZ ⋆ F_ct)
    hz14_5 hz14_4
    (by rw [hrsp_245, show (528 : Int64).toBitVec = 528#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (816 : Int64).toBitVec = 816#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (672 : Int64).toBitVec = 672#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, hdi_245, show (528 : Int64).toBitVec = 528#64 from rfl,
            show (816 : Int64).toBitVec = 816#64 from rfl, show (672 : Int64).toBitVec = 672#64 from rfl,
            show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        dsimp only [resZ]; exact sep_mp (by sep_ac) hm14)
    fun z15 m15 hz15_5 hz15_4 hm15 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_245, hdi_245, show (528 : Int64).toBitVec = 528#64 from rfl,
      show (816 : Int64).toBitVec = 816#64 from rfl, show (672 : Int64).toBitVec = 672#64 from rfl,
      show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm15
  let resX := if c2 then raw1.X else if c1 then raw2.X else X3
  refine step_ct_select48_mem (k := k + 311) (d3 := 576) (d2 := 864) (d1 := 720) (dout := 48)
    (hstep 311 (by omega)) (by rw [Nat.add_assoc]; exact hstep 312 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 313 (by omega)) (by rw [Nat.add_assoc]; exact hstep 314 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 315 (by omega)) (by rw [Nat.add_assoc]; exact hstep 316 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 317 (by omega)) (by rw [Nat.add_assoc]; exact hstep 318 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 319 (by omega)) (by rw [Nat.add_assoc]; exact hstep 320 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 321 (by omega)) (by rw [Nat.add_assoc]; exact hstep 322 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 323 (by omega)) (by rw [Nat.add_assoc]; exact hstep 324 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 325 (by omega)) (by rw [Nat.add_assoc]; exact hstep 326 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 327 (by omega)) (by rw [Nat.add_assoc]; exact hstep 328 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 329 (by omega)) (by rw [Nat.add_assoc]; exact hstep 330 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 331 (by omega)) (by rw [Nat.add_assoc]; exact hstep 332 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 333 (by omega)) (by rw [Nat.add_assoc]; exact hstep 334 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 335 (by omega)) (by rw [Nat.add_assoc]; exact hstep 336 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 337 (by omega)) (by rw [Nat.add_assoc]; exact hstep 338 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 339 (by omega)) (by rw [Nat.add_assoc]; exact hstep 340 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 341 (by omega)) (by rw [Nat.add_assoc]; exact hstep 342 (by omega))
    (by rw [Nat.add_assoc]; exact hstep 343 (by omega))
    (c1 := c1) (c2 := c2) (x3 := Y3) (x2 := raw2.Y) (x1 := raw1.Y) (old := old.Y)
    (R := Limbs6At (sp_b + 528#64) X3 ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆
      Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 624#64) Z3 ⋆
      Limbs6At (sp_b + 912#64) raw2.Z ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆
      Limbs6At out_ptr resX ⋆ Limbs6At (out_ptr + 96#64) resZ ⋆ F_ct)
    hz15_5 hz15_4
    (by rw [hrsp_245, show (576 : Int64).toBitVec = 576#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (864 : Int64).toBitVec = 864#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (720 : Int64).toBitVec = 720#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, hdi_245, show (576 : Int64).toBitVec = 576#64 from rfl,
            show (864 : Int64).toBitVec = 864#64 from rfl, show (720 : Int64).toBitVec = 720#64 from rfl,
            show (48 : Int64).toBitVec = 48#64 from rfl]
        dsimp only [resX]; exact sep_mp (by sep_ac) hm15)
    fun z16 m16 _ _ hm16 => ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrsp_245, hdi_245, show (576 : Int64).toBitVec = 576#64 from rfl,
      show (864 : Int64).toBitVec = 864#64 from rfl, show (720 : Int64).toBitVec = 720#64 from rfl,
      show (48 : Int64).toBitVec = 48#64 from rfl] at hm16
  let resY := if c2 then raw1.Y else if c1 then raw2.Y else Y3
  let res : RawJacobianPoint := ⟨resX, resY, resZ⟩
  have hres_eq : res =
      if raw2.Z = .zero then raw1
      else if raw1.Z = .zero then raw2
      else ⟨X3, Y3, Z3⟩ := by
    dsimp only [res, resX, resY, resZ, c1, c2]
    by_cases h2 : raw2.Z = .zero
    · simp [h2]
    · by_cases h1 : raw1.Z = .zero <;> simp [h2, h1]
  have hrep_res : JacobianRep res (P + Q) := by
    rw [hres_eq]
    refine EccAlgebra.point_add_proceed_algebra hrep1 hrep2 hbr hX3c hY3c hZ3c
      (by rw [hZ3m, hHZ1m, hHm, hU1m]; ring)
      (by rw [hX3m, hX3tm, h2Um, hR2m, hU1H2m, hH3m, hH2m, hHm, hRm, hU1m, hS1m]; ring)
      (by rw [hY3m, hRmm, hUmXm, hS1H3m, hU1H2m, hH3m, hH2m, hHm, hRm, hU1m, hS1m]; ring)
  have hm16_own : m16 =⋆ RetCell ra sp ⋆ sv ⋆
      Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
      Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
      Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
      Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
      Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ Owned 48 (sp_b + 912#64) ⋆
      Owned 8 (sp_b + 960#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ JacAt out_ptr res ⋆ R_out := by
    dsimp only [F_ct] at hm16
    let F_rest := RetCell ra sp ⋆ sv ⋆ Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆
                  Owned 48 (sp_b + 48#64) ⋆ Owned 8 (sp_b + 960#64) ⋆
                  LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
                  Limbs6At out_ptr resX ⋆ Limbs6At (out_ptr + 48#64) resY ⋆
                  Limbs6At (out_ptr + 96#64) resZ ⋆ R_out
    have h05 := limbs6_to_owned48_5
      (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
      (x1 := H) (x2 := H2) (x3 := R_v) (x4 := R2) (x5 := H3)
      (R := Limbs6At (sp_b + 336#64) U1 ⋆ Limbs6At (sp_b + 384#64) U1H2 ⋆ Limbs6At (sp_b + 432#64) S1 ⋆
        Limbs6At (sp_b + 480#64) S1H3 ⋆ Limbs6At (sp_b + 528#64) X3 ⋆ Limbs6At (sp_b + 576#64) Y3 ⋆
        Limbs6At (sp_b + 624#64) Z3 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆ Limbs6At (sp_b + 720#64) raw1.Y ⋆
        Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆
        Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_rest)
      (by dsimp only [F_rest, resY]; exact sep_mp (by sep_ac) hm16)
    have h10 := limbs6_to_owned48_5
      (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
      (x1 := U1) (x2 := U1H2) (x3 := S1) (x4 := S1H3) (x5 := X3)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆
        Limbs6At (sp_b + 576#64) Y3 ⋆ Limbs6At (sp_b + 624#64) Z3 ⋆ Limbs6At (sp_b + 672#64) raw1.X ⋆
        Limbs6At (sp_b + 720#64) raw1.Y ⋆ Limbs6At (sp_b + 768#64) raw1.Z ⋆ Limbs6At (sp_b + 816#64) raw2.X ⋆
        Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_rest)
      (sep_mp (by sep_ac) h05)
    have h15 := limbs6_to_owned48_5
      (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
      (x1 := Y3) (x2 := Z3) (x3 := raw1.X) (x4 := raw1.Y) (x5 := raw1.Z)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
        Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
        Owned 48 (sp_b + 528#64) ⋆
        Limbs6At (sp_b + 816#64) raw2.X ⋆ Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_rest)
      (sep_mp (by sep_ac) h10)
    have h16 := limbs6_to_owned48 (a := sp_b + 816#64) (x := raw2.X)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
        Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
        Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
        Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
        Limbs6At (sp_b + 864#64) raw2.Y ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_rest)
      (sep_mp (by sep_ac) h15)
    have h17 := limbs6_to_owned48 (a := sp_b + 864#64) (x := raw2.Y)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
        Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
        Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
        Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
        Owned 48 (sp_b + 816#64) ⋆ Limbs6At (sp_b + 912#64) raw2.Z ⋆ F_rest)
      (sep_mp (by sep_ac) h16)
    have h18 := limbs6_to_owned48 (a := sp_b + 912#64) (x := raw2.Z)
      (R := Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
        Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
        Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
        Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
        Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
        Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ F_rest)
      (sep_mp (by sep_ac) h17)
    dsimp only [F_rest] at h18
    dsimp only [JacAt, res]
    exact sep_mp (by sep_ac) h18
  refine eventually_weaken _ _ _ _ ?_
    (point_add_done_core hk (t0 := t0) (lpoly := lpoly) (llone := llone) (ra := ra)
      hrsp_245 hs13_df_eq hm16_own)
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  exact ⟨hpc', res, hrep_res, hrsp', hdf', hsaved', hm'⟩

end P384.PointAddProceed
