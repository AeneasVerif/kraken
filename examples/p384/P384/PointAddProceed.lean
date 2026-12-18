import P384.PointAddAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.AvxRules
open P384.PointCommon
open P384.PointDouble
open P384.PointAddAffine

namespace P384.PointAddProceed

private theorem step_mul_mont_stack_in_b {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {v : FieldVariant} {lpoly llone : Int64}
    {oa ob : Int64} {oabv obbv : BitVec 64}
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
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
      Eventually (step1 prog.toExecutable L) post ⟨st, prog.toExecutable.addrOf (k + 5)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  rcases hv with ⟨hnsp, hnsi, hnbp, hndi⟩
  let sp := s.regs.rsp.toBitVec
  refine step_mov_rm h0 (val := b.l0) (by
    dsimp only [Reg64s.get64]; rw [hob]
    simp only [Limbs6At] at hmem
    ecancel using hmem) ?_
  step_next
  refine step_lea_disp h1 ?_; step_next
  refine step_lea_disp h2 ?_; step_next
  refine step_lea_disp h3 ?_; step_next
  set g := (((s.regs.set64 v.mulArgReg b.l0).set64 .rbp _).set64 .rsi _).set64 .rdi _
  have hsp1 : (s.regs.set64 v.mulArgReg b.l0).get64 .rsp = sp := by
    rw [get64_set64_ne _ hnsp]; rfl
  have hsp_eq : g.rsp = s.regs.rsp := by
    apply UInt64.eq_of_toBitVec_eq; show g.get64 .rsp = sp; dsimp only [g]; reg64_rw; exact hsp1
  have hsi_eq : g.rsi.toBitVec = sp + oabv := by
    show g.get64 .rsi = sp + oabv; dsimp only [g]; reg64_rw; rw [hsp1, hoa]
  have hbp_eq : g.rbp.toBitVec = sp + obbv := by
    show g.get64 .rbp = sp + obbv; dsimp only [g]; reg64_rw; rw [hsp1, hob]
  have hdi_eq : g.rdi.toBitVec = sp + obbv := by
    show g.get64 .rdi = sp + obbv; dsimp only [g]; reg64_rw; rw [hsp1, hob]
  refine ops.call_mul_mont h4 ha hb (old := b)
    (by dsimp only [g]
        rw [get64_set64_ne _ hndi.symm, get64_set64_ne _ hnsi.symm,
            get64_set64_ne _ hnbp.symm, get64_set64_self])
    (by dsimp only; rw [hsp_eq]; ecancel using hmem)
    (fun _ h => by ecancel using h)
    (fun _ h => by dsimp only; rw [hsi_eq]; ecancel using h)
    (fun _ h => by dsimp only; rw [hbp_eq]; ecancel using h)
    (fun _ h => by dsimp only; rw [hdi_eq]; ecancel using h) ?_
  intro res st hrc hrm hrl hrsp' _ _ hdf' hzmms' hm'
  step_next
  rw [hsp_eq, hdi_eq] at hm'
  exact hk res st hrc hrm hrl (hrsp'.trans hsp_eq) hdf' hzmms' (by ecancel using hm')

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
  have h48 {n : Nat} (a off : BitVec 64) (hn : 56 < n) (hb : n ≤ 2 ^ 64) :
      Owned n (a + off) = Owned 48 (a + off) ⋆ Owned (n - 48) (a + (off + 48#64)) := by
    have h := Owned.split 48 (n - 48) (a + off) (by omega)
    rw [Nat.add_sub_cancel' (by omega), show BitVec.ofNat 64 48 = 48#64 from rfl, BitVec.add_assoc] at h
    exact h
  rw [Reserve, show BitVec.ofNat 64 1024 = 1024#64 from rfl,
      show sp - 1024#64 = sp_b - 8#64 by rw [← hsp_b, BitVec.sub_sub]; rfl,
      show (1024 : Nat) = 8 + 1016 from rfl, Owned.split 8 1016 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.sub_add_cancel,
      show (1016 : Nat) = 48 + 968 from rfl, Owned.split 48 968 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl]
  simp (disch := omega) only [h48, Nat.reduceSub, BitVec.reduceAdd]
  rw [show (56 : Nat) = 8 + 48 from rfl, Owned.split 8 48 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.add_assoc,
      show sp_b + (960#64 + 8#64) = sp - 48#64 by rw [← hsp_b]; bv_omega]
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
  let call (l : Label) : Directive :=
    ⸨dir| call ❰.rel (.sub (.label l) .after_current_instruction)❱ ⸩
  let jmp (l : Label) : Directive :=
    ⸨dir| jmp ❰.rel (.sub (.label l) .after_current_instruction)❱ ⸩
  match i with
  | 0   => .label L.entry
  | 8   => .label L.body
  | 74  | 82  | 166 | 179 => call v.lblSqrMont
  | 87  | 92  | 97  | 102 | 118 | 123
  | 171 | 184 | 189 | 194 | 235 | 240 => call v.lblMulMont
  | 105 | 126 | 227 | 243 => call v.lblSubFrom
  | 224 | 230 => call v.lblSub
  | 83  | 180 => ⸨dir| movq 912(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 88  | 167 => ⸨dir| movq 768(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 93  => ⸨dir| movq 720(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 98  => ⸨dir| movq 864(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 114 => ⸨dir| movq 672(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 119 => ⸨dir| movq 816(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 136 => ⸨dir| jnz ❰L.proceed❱ ⸩
  | 138 => ⸨dir| jz ❰L.double❱ ⸩
  | 150 => jmp L.done
  | 152 => .label L.double
  | 156 => jmp L.dblShort
  | 158 => .label L.proceed
  | 185 => ⸨dir| movq 96(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 190 => ⸨dir| movq 336(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 231 => ⸨dir| movq 288(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
  | 236 => ⸨dir| movq 576(%rsp), %❰.low v.mulArgReg .W64❱ ⸩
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

theorem pointAddProg_get {prog : Program} {k : Nat} {v : FieldVariant} {lp : PointAddLabels}
    (hk : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (i : Nat) (hi : i < 355) :
    prog[k + i]? = some (pointAddDir v lp i (AsmE.point_add_nohw[i]'hi)) := by
  have h1 : ((prog.drop k).take (pointAddProg v lp).length)[i]? =
      (pointAddProg v lp)[i]? := congrArg (·[i]?) hk
  rw [List.getElem?_take_of_lt (by rw [pointAddProg_len]; exact hi), List.getElem?_drop] at h1
  rw [h1, List.getElem?_eq_getElem (by rw [pointAddProg_len]; exact hi)]
  simp only [pointAddProg, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]; rfl

theorem point_add_done_core {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {v : FieldVariant} {lp : PointAddLabels} {lpoly llone ra : Int64}
    (hk : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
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
    Eventually (step1 prog.toExecutable L)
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
  refine step_label (hstep 344 (by omega)) ?_; step_next
  refine step_lea_disp (hstep 345 (by omega)) ?_; step_next
  refine step_call_slice (sub := restore6AndRetProg lp.epilogue) (k := k + 346)
    (restore6_and_ret_spec (t0 := t0) (ra := ra))
    ⟨by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]
        rw [hrsp, show (1016 : Int64).toBitVec = 1016#64 from rfl, BitVec.sub_add_cancel],
     hdf, by ecancel using hmem⟩
    ?_
    (slice_of_slice hk (sub := restore6AndRetProg lp.epilogue) (off := 346) rfl
      (by rw [pointAddProg_len]; exact Nat.le_refl 355))
  rintro s' ⟨hrsp', hdf', hsaved', hm'⟩
  exact ⟨rfl, hrsp', hdf', hsaved', by rw [reserve1024_eq t0.regs.rsp.toBitVec]; ecancel using hm'⟩

theorem point_add_proceed_core {L : Labels} {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k : Nat}
    {v : FieldVariant} {lp : PointAddLabels} {lpoly llone ra : Int64}
    (hk : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (ops : AffineFieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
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
    Eventually (step1 prog.toExecutable L)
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
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  have hZ2c : raw2.Z.Canonical := hrep2.2.2.1
  have hstep (a b : Nat) (hi : a + b < 355 := by omega) :
      prog[k + a + b]? = some (pointAddDir v lp (a + b) (AsmE.point_add_nohw[a + b]'hi)) := by
    rw [Nat.add_assoc]; exact pointAddProg_get hk (a + b) hi
  refine step_label (pointAddProg_get hk 158 (by omega)) ?_; step_next
  refine step_load_sqr_stack_out (k := k + 159) ops (oa := 192) (od := 240) (oabv := 192#64) (odbv := 240#64) rfl rfl
    (hstep 159 0) (hstep 159 1) (hstep 159 2) (hstep 159 3)
    (hstep 159 4) (hstep 159 5) (hstep 159 6) (hstep 159 7) hRc
    (by rw [hrsp]; ecancel using hmem) ?_
  intro R2 s1 hR2c hR2m _ hs1_sp hs1_df hs1_z hm1
  step_rsp hs1_sp_bv hs1_sp hrsp hm1
  refine step_mul_mont_stack_out (k := k + 167) ops hv (oa := 96) (ob := 768) (od := 624)
    (oabv := 96#64) (obbv := 768#64) (odbv := 624#64) rfl rfl rfl
    (hstep 167 0) (hstep 167 1) (hstep 167 2) (hstep 167 3) (hstep 167 4) hHc hZ1c
    (by rw [hs1_sp_bv]; ecancel using hm1) ?_
  intro HZ1 s2 hHZ1c hHZ1m _ hs2_sp _ _ hs2_df hs2_z hm2
  step_rsp hs2_sp_bv hs2_sp hs1_sp_bv hm2
  refine step_load_sqr_stack_out (k := k + 172) ops (oa := 96) (od := 144) (oabv := 96#64) (odbv := 144#64) rfl rfl
    (hstep 172 0) (hstep 172 1) (hstep 172 2) (hstep 172 3)
    (hstep 172 4) (hstep 172 5) (hstep 172 6) (hstep 172 7) hHc
    (by rw [hs2_sp_bv]; ecancel using hm2) ?_
  intro H2 s3 hH2c hH2m _ hs3_sp hs3_df hs3_z hm3
  step_rsp hs3_sp_bv hs3_sp hs2_sp_bv hm3
  refine step_mul_mont_stack_in (k := k + 180) ops hv (oa := 624) (ob := 912) (oabv := 624#64) (obbv := 912#64) rfl rfl
    (hstep 180 0) (hstep 180 1) (hstep 180 2) (hstep 180 3) (hstep 180 4) hHZ1c hZ2c
    (by rw [hs3_sp_bv]; ecancel using hm3) ?_
  intro Z3 s4 hZ3c hZ3m _ hs4_sp _ _ hs4_df hs4_z hm4
  step_rsp hs4_sp_bv hs4_sp hs3_sp_bv hm4
  refine step_mul_mont_stack_out (k := k + 185) ops hv (oa := 144) (ob := 96) (od := 288)
    (oabv := 144#64) (obbv := 96#64) (odbv := 288#64) rfl rfl rfl
    (hstep 185 0) (hstep 185 1) (hstep 185 2) (hstep 185 3) (hstep 185 4) hH2c hHc
    (by rw [hs4_sp_bv]; ecancel using hm4) ?_
  intro H3 s5 hH3c hH3m _ hs5_sp _ _ hs5_df hs5_z hm5
  step_rsp hs5_sp_bv hs5_sp hs4_sp_bv hm5
  refine step_mul_mont_stack_out (k := k + 190) ops hv (oa := 144) (ob := 336) (od := 384)
    (oabv := 144#64) (obbv := 336#64) (odbv := 384#64) rfl rfl rfl
    (hstep 190 0) (hstep 190 1) (hstep 190 2) (hstep 190 3) (hstep 190 4) hH2c hU1c
    (by rw [hs5_sp_bv]; ecancel using hm5) ?_
  intro U1H2 s6 hU1H2c hU1H2m hU1H2_rl hs6_sp _ _ hs6_df hs6_z hm6
  step_rsp hs6_sp_bv hs6_sp hs5_sp_bv hm6
  refine step_fragment_slice (sub := inlineMulBy2Prog) (k := k + 195) (k' := k + 222)
    (inlineMulBy2_spec U1H2 lpoly _ ops.hlpoly)
    ⟨hU1H2c, hU1H2_rl, by ecancel using hm6⟩ ?_
    (by rw [show inlineMulBy2Prog.length = 27 from rfl])
    (slice_of_slice hk (sub := inlineMulBy2Prog) (off := 195) rfl (by rw [pointAddProg_len]; decide))
  rintro s7 ⟨twoU1H2, h2Uc, h2Um, h2U_rl, hs7_sp, _, _, hs7_df, hs7_z, hs7_m⟩
  have hs7_sp_bv : s7.regs.rsp.toBitVec = sp_b := (congrArg UInt64.toBitVec hs7_sp).trans hs6_sp_bv
  refine step_sub_stack_out (k := k + 222) ops (oa := 240) (od := 528) (oabv := 240#64) (odbv := 528#64) rfl rfl
    (hstep 222 0) (hstep 222 1) (hstep 222 2) hR2c h2Uc h2U_rl
    (by rw [hs7_sp_bv, hs7_m]; ecancel using hm6) ?_
  intro X3t s8 hX3tc hX3tm hX3t_rl hs8_sp hs8_df hs8_z hm8
  step_rsp hs8_sp_bv hs8_sp hs7_sp_bv hm8
  refine step_sub_from_stack_out (k := k + 225) ops (ob := 288) (od := 528) (obbv := 288#64) (odbv := 528#64) rfl rfl
    (hstep 225 0) (hstep 225 1) (hstep 225 2) hX3tc hH3c hX3t_rl
    (by rw [hs8_sp_bv]; ecancel using hm8) ?_
  intro X3 s9 hX3c hX3m hX3_rl hs9_sp hs9_df hs9_z hm9
  step_rsp hs9_sp_bv hs9_sp hs8_sp_bv hm9
  refine step_sub_stack_out (k := k + 228) ops (oa := 384) (od := 576) (oabv := 384#64) (odbv := 576#64) rfl rfl
    (hstep 228 0) (hstep 228 1) (hstep 228 2) hU1H2c hX3c hX3_rl
    (by rw [hs9_sp_bv]; ecancel using hm9) ?_
  intro UmX s10 hUmXc hUmXm _ hs10_sp hs10_df hs10_z hm10
  step_rsp hs10_sp_bv hs10_sp hs9_sp_bv hm10
  refine step_mul_mont_stack_out (k := k + 231) ops hv (oa := 432) (ob := 288) (od := 480)
    (oabv := 432#64) (obbv := 288#64) (odbv := 480#64) rfl rfl rfl
    (hstep 231 0) (hstep 231 1) (hstep 231 2) (hstep 231 3) (hstep 231 4) hS1c hH3c
    (by rw [hs10_sp_bv]; ecancel using hm10) ?_
  intro S1H3 s11 hS1H3c hS1H3m _ hs11_sp _ _ hs11_df hs11_z hm11
  step_rsp hs11_sp_bv hs11_sp hs10_sp_bv hm11
  refine step_mul_mont_stack_in_b (k := k + 236) ops hv (oa := 192) (ob := 576) (oabv := 192#64) (obbv := 576#64) rfl rfl
    (hstep 236 0) (hstep 236 1) (hstep 236 2) (hstep 236 3) (hstep 236 4) hRc hUmXc
    (by rw [hs11_sp_bv]; ecancel using hm11) ?_
  intro Rm s12 hRmc hRmm hRm_rl hs12_sp hs12_df hs12_z hm12
  step_rsp hs12_sp_bv hs12_sp hs11_sp_bv hm12
  refine step_sub_from_stack_out (k := k + 241) ops (ob := 480) (od := 576) (obbv := 480#64) (odbv := 576#64) rfl rfl
    (hstep 241 0) (hstep 241 1) (hstep 241 2) hRmc hS1H3c hRm_rl
    (by rw [hs12_sp_bv]; ecancel using hm12) ?_
  intro Y3 s13 hY3c hY3m _ hs13_sp hs13_df hs13_z hm13
  step_rsp hs13_sp_bv hs13_sp hs12_sp_bv hm13
  have hs13_z_eq : s13.zmms = s.zmms := by
    rw [hs13_z, hs12_z, hs11_z, hs10_z, hs9_z, hs8_z, hs7_z, hs6_z, hs5_z, hs4_z, hs3_z, hs2_z, hs1_z]
  have hs13_df_eq : s13.df = false := by
    rw [hs13_df, hs12_df, hs11_df, hs10_df, hs9_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
  refine step_movq_xmm_r64 (pointAddProg_get hk 244 (by omega)) ?_; step_next
  have hdi_245 : (s13.regs.set64 .rdi ((s13.zmms.get (.xmm .mm0)).take 64)).rdi.toBitVec = out_ptr := by
    dsimp only [Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [hs13_z_eq]; exact hz0
  have hrsp_245 : (s13.regs.set64 .rdi ((s13.zmms.get (.xmm .mm0)).take 64)).rsp.toBitVec = sp_b := hs13_sp_bv
  let c1 := decide (raw1.Z = .zero)
  let c2 := decide (raw2.Z = .zero)
  refine step_ct_select48_mem (k := k + 245) (d3 := 624) (d2 := 912) (d1 := 768) (dout := 96)
    (hstep 245 0) (hstep 245 1) (hstep 245 2) (hstep 245 3) (hstep 245 4) (hstep 245 5)
    (hstep 245 6) (hstep 245 7) (hstep 245 8) (hstep 245 9) (hstep 245 10) (hstep 245 11)
    (hstep 245 12) (hstep 245 13) (hstep 245 14) (hstep 245 15) (hstep 245 16) (hstep 245 17)
    (hstep 245 18) (hstep 245 19) (hstep 245 20) (hstep 245 21) (hstep 245 22) (hstep 245 23)
    (hstep 245 24) (hstep 245 25) (hstep 245 26) (hstep 245 27) (hstep 245 28) (hstep 245 29)
    (hstep 245 30) (hstep 245 31) (hstep 245 32)
    (c1 := c1) (c2 := c2) (x3 := Z3) (x2 := raw2.Z) (x1 := raw1.Z) (old := old.Z)
    (by rw [hs13_z_eq]; exact hz5) (by rw [hs13_z_eq]; exact hz4)
    (by rw [hrsp_245, show (624 : Int64).toBitVec = 624#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (912 : Int64).toBitVec = 912#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (768 : Int64).toBitVec = 768#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, hdi_245, show (624 : Int64).toBitVec = 624#64 from rfl,
            show (912 : Int64).toBitVec = 912#64 from rfl, show (768 : Int64).toBitVec = 768#64 from rfl,
            show (96 : Int64).toBitVec = 96#64 from rfl]
        dsimp only [JacAt] at hm13; ecancel using hm13) ?_
  intro _ m14 hz14_5 hz14_4 hm14
  step_next
  rw [hrsp_245, hdi_245, show (624 : Int64).toBitVec = 624#64 from rfl,
      show (912 : Int64).toBitVec = 912#64 from rfl, show (768 : Int64).toBitVec = 768#64 from rfl,
      show (96 : Int64).toBitVec = 96#64 from rfl] at hm14
  let resZ := if c2 then raw1.Z else if c1 then raw2.Z else Z3
  refine step_ct_select48_mem (k := k + 278) (d3 := 528) (d2 := 816) (d1 := 672) (dout := 0)
    (hstep 278 0) (hstep 278 1) (hstep 278 2) (hstep 278 3) (hstep 278 4) (hstep 278 5)
    (hstep 278 6) (hstep 278 7) (hstep 278 8) (hstep 278 9) (hstep 278 10) (hstep 278 11)
    (hstep 278 12) (hstep 278 13) (hstep 278 14) (hstep 278 15) (hstep 278 16) (hstep 278 17)
    (hstep 278 18) (hstep 278 19) (hstep 278 20) (hstep 278 21) (hstep 278 22) (hstep 278 23)
    (hstep 278 24) (hstep 278 25) (hstep 278 26) (hstep 278 27) (hstep 278 28) (hstep 278 29)
    (hstep 278 30) (hstep 278 31) (hstep 278 32)
    (c1 := c1) (c2 := c2) (x3 := X3) (x2 := raw2.X) (x1 := raw1.X) (old := old.X)
    hz14_5 hz14_4
    (by rw [hrsp_245, show (528 : Int64).toBitVec = 528#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (816 : Int64).toBitVec = 816#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (672 : Int64).toBitVec = 672#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, hdi_245, show (528 : Int64).toBitVec = 528#64 from rfl,
            show (816 : Int64).toBitVec = 816#64 from rfl, show (672 : Int64).toBitVec = 672#64 from rfl,
            show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        ecancel using hm14) ?_
  intro _ m15 hz15_5 hz15_4 hm15
  step_next
  rw [hrsp_245, hdi_245, show (528 : Int64).toBitVec = 528#64 from rfl,
      show (816 : Int64).toBitVec = 816#64 from rfl, show (672 : Int64).toBitVec = 672#64 from rfl,
      show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hm15
  let resX := if c2 then raw1.X else if c1 then raw2.X else X3
  refine step_ct_select48_mem (k := k + 311) (d3 := 576) (d2 := 864) (d1 := 720) (dout := 48)
    (hstep 311 0) (hstep 311 1) (hstep 311 2) (hstep 311 3) (hstep 311 4) (hstep 311 5)
    (hstep 311 6) (hstep 311 7) (hstep 311 8) (hstep 311 9) (hstep 311 10) (hstep 311 11)
    (hstep 311 12) (hstep 311 13) (hstep 311 14) (hstep 311 15) (hstep 311 16) (hstep 311 17)
    (hstep 311 18) (hstep 311 19) (hstep 311 20) (hstep 311 21) (hstep 311 22) (hstep 311 23)
    (hstep 311 24) (hstep 311 25) (hstep 311 26) (hstep 311 27) (hstep 311 28) (hstep 311 29)
    (hstep 311 30) (hstep 311 31) (hstep 311 32)
    (c1 := c1) (c2 := c2) (x3 := Y3) (x2 := raw2.Y) (x1 := raw1.Y) (old := old.Y)
    hz15_5 hz15_4
    (by rw [hrsp_245, show (576 : Int64).toBitVec = 576#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (864 : Int64).toBitVec = 864#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, show (720 : Int64).toBitVec = 720#64 from rfl]; exact aligned16_add halign (by decide))
    (by rw [hrsp_245, hdi_245, show (576 : Int64).toBitVec = 576#64 from rfl,
            show (864 : Int64).toBitVec = 864#64 from rfl, show (720 : Int64).toBitVec = 720#64 from rfl,
            show (48 : Int64).toBitVec = 48#64 from rfl]
        ecancel using hm15) ?_
  intro _ m16 _ _ hm16
  step_next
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
  have hm16_own : m16 =⋆ RetCell ra sp ⋆
      Saved6At sp t0.regs.rbp.toBitVec t0.regs.rbx.toBitVec t0.regs.r12.toBitVec
        t0.regs.r13.toBitVec t0.regs.r14.toBitVec t0.regs.r15.toBitVec ⋆
      Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
      Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
      Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) ⋆ Owned 48 (sp_b + 624#64) ⋆
      Owned 48 (sp_b + 672#64) ⋆ Owned 48 (sp_b + 720#64) ⋆ Owned 48 (sp_b + 768#64) ⋆
      Owned 48 (sp_b + 816#64) ⋆ Owned 48 (sp_b + 864#64) ⋆ Owned 48 (sp_b + 912#64) ⋆
      Owned 8 (sp_b + 960#64) ⋆
      LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ JacAt out_ptr res ⋆ R_out := by
    have h05 := limbs6_to_owned48_5
      (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
      (x1 := H) (x2 := H2) (x3 := R_v) (x4 := R2) (x5 := H3) (by ecancel using hm16)
    have h10 := limbs6_to_owned48_5
      (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
      (x1 := U1) (x2 := U1H2) (x3 := S1) (x4 := S1H3) (x5 := X3) (by ecancel using h05)
    have h15 := limbs6_to_owned48_5
      (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
      (x1 := Y3) (x2 := Z3) (x3 := raw1.X) (x4 := raw1.Y) (x5 := raw1.Z) (by ecancel using h10)
    have h16 := limbs6_to_owned48 (a := sp_b + 816#64) (x := raw2.X) (by ecancel using h15)
    have h17 := limbs6_to_owned48 (a := sp_b + 864#64) (x := raw2.Y) (by ecancel using h16)
    have h18 := limbs6_to_owned48 (a := sp_b + 912#64) (x := raw2.Z) (by ecancel using h17)
    dsimp only [JacAt, res, resX, resY, resZ]
    ecancel using h18
  refine eventually_weaken _ _ _ _ ?_
    (point_add_done_core hk (t0 := t0) (lpoly := lpoly) (llone := llone) (ra := ra)
      hrsp_245 hs13_df_eq hm16_own)
  rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
  exact ⟨hpc', res, hrep_res, hrsp', hdf', hsaved', hm'⟩

end P384.PointAddProceed
