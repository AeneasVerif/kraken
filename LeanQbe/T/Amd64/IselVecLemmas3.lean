module

public import LeanQbe.T.Amd64.IselVecLemmas2
public import LeanQbe.T.Amd64.IselVecAvx512Lemmas
import Kraken.X64.Parser

/-!
# SysV x64 Vector Target Verification — Part 3

* `x64EmitTernlog_wp`, `x64WideTernlogBin_wp`, `x64UniformShiftI32_wp`, `x64BinInPlace128_wp`.
* `mkpair`/`unpair` pack-unpack bridge soundness (`x64EmitMkpair_spec`, `x64EmitUnpair_spec`).
* `x64Vop_spec`, `x64Vop_noLab`, `x64VecSpec : VecTarget ...`, and kernel `rfl` `ParserChecks`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std Kraken.X64
open scoped LeanQbe.T.Amd64.IselStep LeanQbe.T.BvHom

section OpSpecs

private theorem opt_none_elim {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) : P :=
  by cases h
private theorem reg64_beq_self (r : Reg64) : (r == r) = true := by cases r <;> rfl
private theorem mem_x64VecScratch_14 : (RegMm.mm14 : RegMm) ∈ x64VecScratch := List.mem_cons_self
private theorem mem_x64VecScratch_15 : (RegMm.mm15 : RegMm) ∈ x64VecScratch :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem mem_vd_x64VecScratch_14 (vd : RegMm) :
    (RegMm.mm14 : RegMm) ∈ vd :: x64VecScratch := List.mem_cons_of_mem _ List.mem_cons_self
private theorem mem_vd_x64VecScratch_15 (vd : RegMm) :
    (RegMm.mm15 : RegMm) ∈ vd :: x64VecScratch :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
private theorem not_mem_vecScratch2 {v0 v1 vr : RegMm} (hvr : vr ∉ [v0, v1] ++ x64VecScratch) :
    vr ≠ v0 ∧ vr ≠ v1 ∧ vr ≠ .mm14 ∧ vr ≠ .mm15 :=
  ⟨fun h => hvr (h ▸ List.mem_cons_self),
   fun h => hvr (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)),
   fun h => hvr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))),
   fun h => hvr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
     (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))))⟩
private theorem not_mem_gprScratch2 {r0 r1 r : Reg64} (hr : r ∉ [r0, r1] ++ x64Scratch) :
    r ≠ r0 ∧ r ≠ r1 ∧ r ≠ .r10 ∧ r ≠ .r11 :=
  ⟨fun h => hr (h ▸ List.mem_cons_self),
   fun h => hr (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)),
   fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))),
   fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
     (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))))⟩

private theorem ternlog_1vec_finish {t : Ty} (ht : t.size ≤ 512)
    {x f0 f1 : BitVec 512} {rhs : BitVec t.size}
    (hbit : ∀ i, i < t.size → i < 512 →
      ((x.getLsbD i && (f1.getLsbD i ^^ f0.getLsbD i)) ^^ f0.getLsbD i) = rhs.getLsbD i) :
    ((x &&& (f1 ^^^ f0)) ^^^ f0).setWidth t.size = rhs := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  simp only [hi, decide_true, Bool.true_and]
  exact hbit i hi (Nat.lt_of_lt_of_le hi ht)

private theorem ternlog_1vec_wp [Host] (w : SlotWidth) {t : Ty} (ht : t.size = w.bits)
    {vd r : RegMm} {c : List Instr} {f0 f1 : BitVec 512}
    {xv rhs : BitVec t.size} {s : MachineData}
    (hc : x64EmitTernlog1VecIns w vd r f0 f1 = some c) (hvd : vd ∉ x64VecScratch)
    (hr : (s.zmms.get512 r).setWidth w.bits = xv.setWidth w.bits)
    (hbit : ∀ i, i < t.size → i < 512 →
      ((xv.getLsbD i && (f1.getLsbD i ^^ f0.getLsbD i)) ^^ f0.getLsbD i) = rhs.getLsbD i) :
    @Program.wp _ (emitClean c) (fun s' => VecStepFrame vd s s' ∧
      (s'.zmms.get512 vd).setWidth t.size = rhs) (fun _ _ => False) s := by
  refine Program.wp.mono (x64EmitTernlog1Vec_wp w (x := xv.setWidth 512) hc hvd
    (by rw [hr, BitVec.setWidth_setWidth_of_le _ w.bits_le_512])) fun s' h => ?_
  refine ⟨h.1, ?_⟩
  have hvd' := h.2; rw [← ht] at hvd'; rw [hvd']
  exact ternlog_1vec_finish (ht ▸ w.bits_le_512) fun i hi hi512 => by
    rw [BitVec.getLsbD_setWidth]; simp only [hi512, decide_true, Bool.true_and]
    exact hbit i hi hi512

private theorem ternlog_1vec_bit {n : Nat} {va vb vc x : BitVec n} {f0 f1 : BitVec 512}
    {imm : BitVec 8} {i : Nat} (hi : i < n) (hi512 : i < 512) {a0 b0 c0 a1 b1 c1 : BitVec 512}
    (hf0 : f0 = BitVec.ternaryLogic a0 b0 c0 imm) (hf1 : f1 = BitVec.ternaryLogic a1 b1 c1 imm)
    (h0 : x.getLsbD i = false →
      a0.getLsbD i = va.getLsbD i ∧ b0.getLsbD i = vb.getLsbD i ∧ c0.getLsbD i = vc.getLsbD i)
    (h1 : x.getLsbD i = true →
      a1.getLsbD i = va.getLsbD i ∧ b1.getLsbD i = vb.getLsbD i ∧ c1.getLsbD i = vc.getLsbD i) :
    ((x.getLsbD i && (f1.getLsbD i ^^ f0.getLsbD i)) ^^ f0.getLsbD i) =
      (BitVec.ternaryLogic va vb vc imm).getLsbD i := by
  subst hf0 hf1
  rw [getLsbD_ternaryLogic _ _ _ imm i hi512, getLsbD_ternaryLogic _ _ _ imm i hi512,
    getLsbD_ternaryLogic _ _ _ imm i hi]
  cases hx : x.getLsbD i
  · have h := h0 hx
    rw [h.1, h.2.1, h.2.2, Bool.false_and, Bool.false_xor]
  · have h := h1 hx
    rw [h.1, h.2.1, h.2.2, Bool.true_and, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem ternlog_1vec_setBit {n : Nat} (v : BitVec n) {i : Nat} (hi512 : i < 512) :
    (v.setWidth 512).getLsbD i = v.getLsbD i := by
  rw [BitVec.getLsbD_setWidth]; simp only [hi512, decide_true, Bool.true_and]

private theorem ternlog_2vec_imm14_wp [Host] (w : SlotWidth) {t : Ty} (ht : t.size = w.bits)
    {vd ra rx : RegMm} {imm : BitVec 8} {ci : BitVec t.size} {pimm : List Instr}
    {va vx : BitVec t.size} {s : MachineData} (swap : Bool)
    (hv : x64VmoviWithIns .mm15 w .mm14 (ci.setWidth 512) = some pimm)
    (hvd : vd ∉ x64VecScratch) (hra : ra ∉ x64VecScratch) (hrx : rx ∉ x64VecScratch)
    (ha : (s.zmms.get512 ra).setWidth w.bits = va.setWidth w.bits)
    (hx : (s.zmms.get512 rx).setWidth w.bits = vx.setWidth w.bits) :
    @Program.wp _ (emitClean (if ra == vd then pimm ++ [x64TernlogI w vd
          (if swap then .mm14 else rx) (if swap then rx else .mm14) imm]
        else if rx != vd then pimm ++ x64VmovIns w vd ra ++ [x64TernlogI w vd
          (if swap then .mm14 else rx) (if swap then rx else .mm14) imm]
        else pimm ++ x64VmovIns w .mm15 vd ++ x64VmovIns w vd ra ++ [x64TernlogI w vd
          (if swap then .mm14 else .mm15) (if swap then .mm15 else .mm14) imm]))
      (fun s' => VecStepFrame vd s s' ∧ (s'.zmms.get512 vd).setWidth t.size =
        if swap then BitVec.ternaryLogic va ci vx imm else BitVec.ternaryLogic va vx ci imm)
      (fun _ _ => False) s := by
  have h14d : (.mm14 : RegMm) ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
  have h145 : (.mm14 : RegMm) ≠ .mm15 := by decide
  have h154 : (.mm15 : RegMm) ≠ .mm14 := by decide
  rw [show emitClean _ = emitClean pimm ++ (if ra == vd then [x64TernlogD w vd
          (if swap then .mm14 else rx) (if swap then rx else .mm14) imm]
        else if (if swap then .mm14 else rx) != vd &&
            (if swap then rx else .mm14) != vd then
          x64Vmov w vd ra ++ [x64TernlogD w vd
            (if swap then .mm14 else rx) (if swap then rx else .mm14) imm]
        else x64Vmov w .mm15 vd ++ x64Vmov w vd ra ++ [x64TernlogD w vd
          (if (if swap then .mm14 else rx) == vd then .mm15 else (if swap then .mm14 else rx))
          (if (if swap then rx else .mm14) == vd then .mm15 else (if swap then rx else .mm14))
          imm]) from by
    cases swap <;>
      simp only [emitClean_ite, emitClean_append, emitClean_cons, emitClean_nil,
        bne, Bool.false_eq_true, ↓reduceIte, x64TernlogD, x64Vmov] <;>
      (by_cases h1 : ra = vd
       · simp only [regMm_beq_true h1, ↓reduceIte]
       · by_cases h2 : rx = vd
         · simp only [regMm_beq_false h1, regMm_beq_true h2, regMm_beq_false h14d,
             Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and,
             ↓reduceIte, List.append_assoc]
         · simp only [regMm_beq_false h1, regMm_beq_false h2, regMm_beq_false h14d,
             Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, List.append_assoc])]
  refine Program.wp.append (x64Vmovi_step .mm15 w .mm14 vd (mem_vd_x64VecScratch_14 vd)
    (mem_vd_x64VecScratch_15 vd) h154 _ hv s) fun s1 h1 => ?_
  have hrx1 : s1.zmms.get512 rx = s.zmms.get512 rx :=
    h1.2.1 rx (ne_of_not_mem_x64VecScratch hrx).1 (ne_of_not_mem_x64VecScratch hrx).2
  have hra1 : s1.zmms.get512 ra = s.zmms.get512 ra :=
    h1.2.1 ra (ne_of_not_mem_x64VecScratch hra).1 (ne_of_not_mem_x64VecScratch hra).2
  have h14' : (s1.zmms.get512 .mm14).setWidth w.bits = ci.setWidth w.bits := by
    rw [h1.2.2, BitVec.setWidth_setWidth_of_le _ w.bits_le_512]
  cases swap with
  | false =>
    refine Program.wp.mono (ternlog_3reg_wp w ht hvd hra (ne_of_not_mem_x64VecScratch hrx).2 h145
      (by rw [hra1]; exact ha)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrx1]; exact hx) h14')
      fun _ h2 => ⟨h1.1.trans h2.1, h2.2⟩
  | true =>
    refine Program.wp.mono (ternlog_3reg_wp w ht hvd hra h145 (ne_of_not_mem_x64VecScratch hrx).2
      (by rw [hra1]; exact ha) h14'
      (by simp only [↓reduceIte]; rw [hrx1]; exact hx))
      fun _ h2 => ⟨h1.1.trans h2.1, h2.2⟩

private theorem ternlog_imm_vec_vec_wp [Host] (w : SlotWidth) {t : Ty} (ht : t.size = w.bits)
    {vd rb rc : RegMm} {imm : BitVec 8} {ca vb vc : Val t} {p : List Instr} {s : MachineData}
    (hv : x64VmoviWithIns .mm14 w vd ((toBits t ca).setWidth 512) = some p)
    (hvd : vd ∉ x64VecScratch) (hrb : rb ∉ x64VecScratch) (hrc : rc ∉ x64VecScratch)
    (hb : (s.zmms.get512 rb).setWidth w.bits = (toBits t vb).setWidth w.bits)
    (hc' : (s.zmms.get512 rc).setWidth w.bits = (toBits t vc).setWidth w.bits) :
    @Program.wp _ (emitClean (if rb != vd && rc != vd then
          p ++ [x64TernlogI w vd rb rc imm]
        else x64VmovIns w .mm15 vd ++ p ++ [x64TernlogI w vd
          (if rb == vd then .mm15 else rb) (if rc == vd then .mm15 else rc) imm]))
      (fun s' => VecStepFrame vd s s' ∧ (s'.zmms.get512 vd).setWidth t.size =
        BitVec.ternaryLogic (toBits t ca) (toBits t vb) (toBits t vc) imm)
      (fun _ _ => False) s := by
  have h14d : (.mm14 : RegMm) ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
  have h15d : (.mm15 : RegMm) ≠ vd := (ne_of_not_mem_x64VecScratch hvd).2.symm
  have h145 : (.mm14 : RegMm) ≠ .mm15 := by decide
  simp only [emitClean_ite, emitClean_append, emitClean_cons, emitClean_nil]
  by_cases hbc : rb ≠ vd ∧ rc ≠ vd
  · simp only [bne, regMm_beq_false hbc.1, regMm_beq_false hbc.2,
      Bool.not_false, Bool.and_self, ↓reduceIte]
    refine Program.wp.append (x64Vmovi_step .mm14 w vd vd List.mem_cons_self
      (mem_vd_x64VecScratch_14 vd) h14d _ hv s) fun s1 h1 => ?_
    exact Program.wp.mono (x64TernlogD_step_ty w ht vd rb rc _ _ _ imm s1
      (by rw [h1.2.2, BitVec.setWidth_setWidth_of_le _ w.bits_le_512])
      (by rw [h1.2.1 rb hbc.1 (ne_of_not_mem_x64VecScratch hrb).1, hb])
      (by rw [h1.2.1 rc hbc.2 (ne_of_not_mem_x64VecScratch hrc).1, hc']))
      fun _ h2 => ⟨h1.1.trans h2.1, h2.2⟩
  · have hnot : (rb != vd && rc != vd) = false := by
      by_cases h1 : rb = vd
      · simp only [bne, regMm_beq_true h1, Bool.not_true, Bool.false_and]
      · by_cases h2 : rc = vd
        · simp only [bne, regMm_beq_true h2, Bool.not_true, Bool.and_false]
        · exact absurd ⟨h1, h2⟩ hbc
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    refine Program.wp.append (x64Vmov_step w .mm15 vd vd (mem_vd_x64VecScratch_15 vd) s)
      fun s1 h1 => ?_
    refine Program.wp.append (x64Vmovi_step .mm14 w vd vd List.mem_cons_self
      (mem_vd_x64VecScratch_14 vd) h14d _ hv s1) fun s2 h2 => ?_
    have hsrc : ∀ (r : RegMm) (v : Val t), r ∉ x64VecScratch →
        (s.zmms.get512 r).setWidth w.bits = (toBits t v).setWidth w.bits →
        (s2.zmms.get512 (if r == vd then .mm15 else r)).setWidth w.bits =
          (toBits t v).setWidth w.bits := fun r v hr hh => by
      by_cases hrd : r = vd
      · subst r; simp only [regMm_beq_true rfl, ↓reduceIte]
        rw [h2.2.1 .mm15 h15d h145.symm, h1.2.2, hh]
      · simp only [regMm_beq_false hrd, Bool.false_eq_true, ↓reduceIte]
        rw [h2.2.1 r hrd (ne_of_not_mem_x64VecScratch hr).1,
          h1.2.1 r (ne_of_not_mem_x64VecScratch hr).2, hh]
    exact Program.wp.mono (x64TernlogD_step_ty w ht vd _ _ _ _ _ imm s2
      (by rw [h2.2.2, BitVec.setWidth_setWidth_of_le _ w.bits_le_512])
      (hsrc rb vb hrb hb) (hsrc rc vc hrc hc'))
      fun _ h3 => ⟨(h1.1.trans h2.1).trans h3.1, h3.2⟩

private theorem swHold_of_parg {t : Ty} {w : SlotWidth} (ht : t.size = w.bits)
    {s : MachineData} {vr : RegMm} {v : Val t} (hh : x64Mach.PArgHolds s t (.vec vr) v) :
    (s.zmms.get512 vr).setWidth w.bits = (toBits t v).setWidth w.bits :=
  (setWidth_vecHolds ht _ _ hh).trans (setWidth_of_eq ht _).symm

private theorem x64EmitTernlog_wp [Host] (w : SlotWidth) {t : Ty} (ht : t.size = w.bits)
    {vd : RegMm} {imm : BitVec 8} {pa pb pc : PArg Reg64 RegMm CondCode t}
    {va vb vc : Val t} {c : List Instr} {s : MachineData}
    (hc : x64EmitTernlogIns w t vd imm pa pb pc = some c) (hvd : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hpbV : ∀ vr ∈ pargVecs pb, vr ∉ x64VecScratch)
    (hpcV : ∀ vr ∈ pargVecs pc, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s t pa va) (hhb : x64Mach.PArgHolds s t pb vb)
    (hhc : x64Mach.PArgHolds s t pc vc) :
    @Program.wp _ (emitClean c) (fun s' => VecStepFrame vd s s' ∧
      (s'.zmms.get512 vd).setWidth t.size =
        BitVec.ternaryLogic (toBits t va) (toBits t vb) (toBits t vc) imm)
      (fun _ _ => False) s := by
  cases pa <;> cases pb <;> cases pc <;> try (dsimp only [x64EmitTernlogIns] at hc; cases hc; done)
  · rename_i ra rb rc
    have hra := hpaV ra List.mem_cons_self
    have hrb := hpbV rb List.mem_cons_self
    have hrc := hpcV rc List.mem_cons_self
    dsimp only [x64EmitTernlogIns] at hc; cases hc
    simp only [emitClean_ite, emitClean_append, emitClean_cons, emitClean_nil]
    exact ternlog_3reg_wp w ht hvd hra (ne_of_not_mem_x64VecScratch hrb).2
      (ne_of_not_mem_x64VecScratch hrc).2
      (swHold_of_parg ht hha) (swHold_of_parg ht hhb) (swHold_of_parg ht hhc)
  · rename_i ra rb cc; rcases hhc with rfl
    have hra := hpaV ra List.mem_cons_self; have hrb := hpbV rb List.mem_cons_self
    dsimp only [x64EmitTernlogIns] at hc
    obtain ⟨pimm, hv, hc⟩ := Option.map_eq_some_iff.mp hc; cases hc
    have h2 := ternlog_2vec_imm14_wp w ht (imm := imm) false hv hvd hra hrb
      (swHold_of_parg ht hha) (swHold_of_parg ht hhb)
    simp only [Bool.false_eq_true, ↓reduceIte] at h2; exact h2
  · rename_i ra cb rc; rcases hhb with rfl
    have hra := hpaV ra List.mem_cons_self; have hrc := hpcV rc List.mem_cons_self
    dsimp only [x64EmitTernlogIns] at hc
    obtain ⟨pimm, hv, hc⟩ := Option.map_eq_some_iff.mp hc; cases hc
    have h2 := ternlog_2vec_imm14_wp w ht (imm := imm) true hv hvd hra hrc
      (swHold_of_parg ht hha) (swHold_of_parg ht hhc)
    simp only [↓reduceIte] at h2; exact h2
  · rename_i ra cb cc; rcases hhb with rfl; rcases hhc with rfl
    dsimp only [x64EmitTernlogIns] at hc
    refine ternlog_1vec_wp w ht hc hvd (swHold_of_parg ht hha) fun i hi hi512 => ?_
    rw [t_ternaryLogic_eq]
    exact ternlog_1vec_bit hi hi512 rfl rfl
      (fun hx => ⟨by rw [BitVec.getLsbD_zero, hx],
        ternlog_1vec_setBit _ hi512, ternlog_1vec_setBit _ hi512⟩)
      (fun hx => ⟨by rw [BitVec.getLsbD_allOnes, hx]; simp only [hi512, decide_true],
        ternlog_1vec_setBit _ hi512, ternlog_1vec_setBit _ hi512⟩)
  · rename_i ca rb rc; rcases hha with rfl
    have hrb := hpbV rb List.mem_cons_self; have hrc := hpcV rc List.mem_cons_self
    dsimp only [x64EmitTernlogIns] at hc
    obtain ⟨p, hv, hc⟩ := Option.map_eq_some_iff.mp hc; cases hc
    exact ternlog_imm_vec_vec_wp w ht hv hvd hrb hrc
      (swHold_of_parg ht hhb) (swHold_of_parg ht hhc)
  · rename_i ca rb cc; rcases hha with rfl; rcases hhc with rfl
    dsimp only [x64EmitTernlogIns] at hc
    refine ternlog_1vec_wp w ht hc hvd (swHold_of_parg ht hhb) fun i hi hi512 => ?_
    rw [t_ternaryLogic_eq]
    exact ternlog_1vec_bit hi hi512 rfl rfl
      (fun hx => ⟨ternlog_1vec_setBit _ hi512, by rw [BitVec.getLsbD_zero, hx],
        ternlog_1vec_setBit _ hi512⟩)
      (fun hx => ⟨ternlog_1vec_setBit _ hi512,
        by rw [BitVec.getLsbD_allOnes, hx]; simp only [hi512, decide_true],
        ternlog_1vec_setBit _ hi512⟩)
  · rename_i ca cb rc; rcases hha with rfl; rcases hhb with rfl
    dsimp only [x64EmitTernlogIns] at hc
    refine ternlog_1vec_wp w ht hc hvd (swHold_of_parg ht hhc) fun i hi hi512 => ?_
    rw [t_ternaryLogic_eq]
    exact ternlog_1vec_bit hi hi512 rfl rfl
      (fun hx => ⟨ternlog_1vec_setBit _ hi512, ternlog_1vec_setBit _ hi512,
        by rw [BitVec.getLsbD_zero, hx]⟩)
      (fun hx => ⟨ternlog_1vec_setBit _ hi512, ternlog_1vec_setBit _ hi512,
        by rw [BitVec.getLsbD_allOnes, hx]; simp only [hi512, decide_true]⟩)
  · rename_i ca cb cc; rcases hha with rfl; rcases hhb with rfl; rcases hhc with rfl
    dsimp only [x64EmitTernlogIns] at hc
    refine Program.wp.mono (x64Vmovi_step .mm14 w vd vd List.mem_cons_self
      (mem_vd_x64VecScratch_14 vd) (ne_of_not_mem_x64VecScratch hvd).1.symm _ hc s) fun s' h => ?_
    refine ⟨h.1, ?_⟩
    have hlt512 : t.size ≤ 512 := ht ▸ w.bits_le_512
    have hvd' := h.2.2; rw [← ht] at hvd'
    rw [hvd', BitVec.setWidth_setWidth_of_le _ hlt512, BitVec.setWidth_eq, t_ternaryLogic_eq]

private theorem withWide_elim {t : Ty} (dsts : Tup (PDst Reg64 RegMm CondCode) [t])
    {f : SlotWidth → RegMm → Option (List Instr)} {c : List Instr} {clob : FlagMask}
    (hc : (match x64VecSlotWidth t, dsts with
      | some w, (.vec vd, ()) => if w == .w64 then none else (f w vd).map (·, maskNone)
      | _, _ => none) = some (c, clob)) :
    ∃ (w : SlotWidth) (vd : RegMm) (c0 : List Instr),
      x64VecSlotWidth t = some w ∧ w ≠ .w64 ∧ dsts = (.vec vd, ()) ∧
      f w vd = some c0 ∧ c = c0 ∧ clob = maskNone := by
  rcases dsts with ⟨d, ⟨⟩⟩
  cases hw : x64VecSlotWidth t with
  | none => rw [hw] at hc; cases d <;> cases hc
  | some w =>
    rw [hw] at hc
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      by_cases hw64 : w = .w64
      · subst hw64; dsimp only at hc; cases hc
      · have hb : (w == .w64) = false := by cases w <;> first | exact absurd rfl hw64 | rfl
        dsimp only at hc; rw [hb] at hc
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hc
        obtain ⟨c0, hc0, rfl, rfl⟩ := hc
        exact ⟨w, vd, c0, rfl, hw64, rfl, hc0, rfl, rfl⟩

private theorem avx_fallsTo_frame {w : SlotWidth}
    {dd : RegMm} {ins : Instr} {v : BitVec (x64AwOf w).bits} {val512 : BitVec 512}
    {st : MachineData} (hv : v.setWidth 512 = val512)
    (h : Directive.FallsTo (.instr ins) st
      (fun st' => st' = { st with zmms := (st.zmms.set (x64AvxRegOf w dd) v) })) :
    Directive.FallsTo (.instr ins) st (fun st' =>
      st'.dmem = st.dmem ∧ st'.status = st.status ∧ st'.regs = st.regs ∧
      (∀ vr, vr ≠ dd → st'.zmms.get512 vr = st.zmms.get512 vr) ∧ st'.zmms.get512 dd = val512) :=
  fallsTo_mono h fun _ heq => by
    subst heq; exact ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_avx_of_ne _ w hvr.symm _,
      by rw [RegZmms.get512_set_avx_same, hv]⟩
private theorem xmm_fallsTo_frame {dd : RegMm} {ins : Instr} {v : BitVec 128} {st : MachineData}
    (h : Directive.FallsTo (.instr ins) st
      (fun st' => st' = { st with zmms := (st.zmms.setLegacy (.xmm dd) v) })) :
    Directive.FallsTo (.instr ins) st (fun st' =>
      st'.dmem = st.dmem ∧ st'.status = st.status ∧ st'.regs = st.regs ∧
      (∀ vr, vr ≠ dd → st'.zmms.get512 vr = st.zmms.get512 vr) ∧
      st'.zmms.get512 dd = (st.zmms.get512 dd).replaceLow v) :=
  fallsTo_mono h fun _ heq => by
    subst heq; exact ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_setLegacy_xmm_of_ne _ hvr.symm _,
      RegZmms.get512_setLegacy_xmm _ _ _⟩
private theorem mapLanes32_cast {w : AvxWidth} {p : Nat} (f : BitVec 32 → BitVec 32)
    (h : p = w.bits) (x : BitVec p) :
    ((x.cast h).mapLanes (simdW := w) .W32 f).cast h.symm =
      ((x.cast h).mapLanes (simdW := w) .W32 f).cast h.symm := rfl

private theorem x64BinInPlace128Ins_elim {t : Ty} {ok : Bool}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {emit : RegMm → RegMm → Instr} {c : List Instr} {clob : FlagMask}
    (hc : x64BinInPlace128Ins ok pas dsts emit = some (c, clob)) :
    ∃ pa pb vd, ok = true ∧ pas = (pa, pb, ()) ∧ dsts = (.vec vd, ()) ∧
      x64EmitBinInPlaceIns .w128 t vd pa pb emit = some c ∧ clob = maskNone := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  dsimp only [x64BinInPlace128Ins] at hc
  cases ok
  · cases hc
  · cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨c0, hc0, rfl, rfl⟩ := hc
      exact ⟨pa, pb, vd, rfl, rfl, rfl, hc0, rfl⟩

private theorem x64BinInPlace128_wp [Host] {t : Ty} {ok : Bool}
    (hok : ok = true → t.size = 128)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {emit : RegMm → RegMm → Instr} {f : BitVec 128 → BitVec 128 → BitVec 128}
    (hemit : ∀ d src st, Directive.FallsTo (.instr (emit d src)) st
      (fun st' => st' = { st with zmms := (st.zmms.setLegacy (.xmm d)
        (f ((st.zmms.get512 d).setWidth 128) ((st.zmms.get512 src).setWidth 128))) }))
    {c : List Instr} {clob : FlagMask} {va vb : Val t} {s : MachineData}
    (hc : x64BinInPlace128Ins ok pas dsts emit = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas (va, vb, ())) :
    ∃ (vd : RegMm) (ht : t.size = 128), ok = true ∧ dsts = (.vec vd, ()) ∧ clob = maskNone ∧
      @Program.wp _ (emitClean c) (fun s' => VecStepFrame vd s s' ∧
        (s'.zmms.get512 vd).setWidth t.size =
          (f ((toBits t va).cast ht) ((toBits t vb).cast ht)).cast ht.symm)
        (fun _ _ => False) s := by
  obtain ⟨pa, pb, vd, rfl, rfl, rfl, hc0, rfl⟩ := x64BinInPlace128Ins_elim hc
  have ht : t.size = 128 := hok rfl
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  refine ⟨vd, ht, rfl, rfl, rfl, x64EmitBinInPlace_wp .w128 ht
    (upd := fun old x y => old.replaceLow (f x y)) (res := fun x y => (f x y).cast ht.symm)
    (fun old x y => by
      rw [← BitVec.setWidth_setWidth_of_le (old.replaceLow (f x y)) (Nat.le_of_eq ht),
        setWidth_replaceLow (by decide), setWidth_of_eq ht.symm])
    (fun dd src st => xmm_fallsTo_frame (hemit dd src st))
    hc0 (hdV vd List.mem_cons_self)
    (fun vr h => hpaV vr (pargVecs_sub_2_1 pa pb vr h))
    (fun vr h => hpaV vr (pargVecs_sub_2_2 pa pb vr h)) hha hhb⟩

private theorem x64LoadI32ToGpr_wp [Host] (rd : Reg64) {pa : PArg Reg64 RegMm CondCode i32}
    {va : Val i32} {c : List Instr} {s : MachineData}
    (hc : x64LoadI32ToGprIns rd pa = some c) (hhold : x64Mach.PArgHolds s i32 pa va) :
    @Program.wp _ (emitClean c) (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      (∀ r, r ≠ rd → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.regs.get64 rd = va.setWidth 64) (fun _ _ => False) s := by
  cases pa with
  | vec _ => dsimp only [x64LoadI32ToGprIns] at hc; cases hc
  | gpr r =>
    dsimp only [x64LoadI32ToGprIns] at hc; cases hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (x64Mov32_fallsTo rd r s)) fun _ h => ?_
    subst h
    exact ⟨rfl, rfl, fun r' hr' => Reg64s.get64_set64_of_ne _ _ _ _ hr'.symm, by
      rw [Reg64s.get64_set64_same]; exact congrArg (BitVec.setWidth 64) hhold.2⟩
  | imm ca =>
    rcases hhold with rfl; dsimp only [x64LoadI32ToGprIns] at hc; cases hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_movi64 s rd (ca.setWidth 64)))
      fun _ h => ?_
    subst h
    exact ⟨rfl, rfl, fun r' hr' => Reg64s.get64_set64_of_ne _ _ _ _ hr'.symm,
      Reg64s.get64_set64_same _ _ _⟩

private theorem x64LoadSubVec64_wp [Host] {t : Ty} (ht : t.size = 64) (d vd : RegMm)
    (hd : d ∈ vd :: x64VecScratch) {pa : PArg Reg64 RegMm CondCode t} {va : Val t}
    {c : List Instr} {s : MachineData}
    (hc : x64LoadSubVec64Ins ht d pa = some c) (hhold : x64Mach.PArgHolds s t pa va) :
    @Program.wp _ (emitClean c) (fun s' => VecStepFrame vd s s' ∧
      (∀ vr, vr ≠ d → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
      (s'.zmms.get512 d).setWidth 128 = ((toBits t va).cast ht).setWidth 128)
      (fun _ _ => False) s := by
  cases pa with
  | gpr _ | flag _ => dsimp only [x64LoadSubVec64Ins] at hc; cases hc
  | vec r =>
    dsimp only [x64LoadSubVec64Ins] at hc; cases hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg d r s)) fun _ h => ?_
    subst h
    refine ⟨⟨rfl, rfl, fun _ _ => rfl, fun vr hvr =>
      RegZmms.get512_set_xmm_of_ne _ (fun e => hvr (by subst e; exact hd)) _⟩,
      fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
    rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512),
      BitVec.setWidth_eq, setWidth_vecHolds ht _ _ hhold]
  | imm ca =>
    rcases hhold with rfl; dsimp only [x64LoadSubVec64Ins] at hc; cases hc
    refine Program.wp.mono (x64Movi64_wp d _ s) fun s' h => ?_
    refine ⟨⟨h.1, h.2.1, h.2.2.1, fun vr hvr => h.2.2.2.1 vr (fun e => hvr (by subst e; exact hd))⟩,
      h.2.2.2.1, ?_⟩
    rw [h.2.2.2.2, BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq]

private theorem mkpair32_bits (a b : BitVec 32) :
    (a.setWidth 64 ||| (b.setWidth 64 <<< (32 : Nat))) =
      (b ++ a).cast (by decide : 32 + 32 = 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp only [h, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
  · have hge := Nat.le_of_not_lt h
    have hsub : i - 32 < 64 := Nat.lt_of_le_of_lt (Nat.sub_le i 32) hi
    simp only [h, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and, hsub, decide_true,
      BitVec.getLsbD_of_ge a i hge, Bool.false_or]
private theorem pair32_lo (x y : BitVec 32) : (toBits (.pair i32 i32) (x, y)).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [toBits, i32, Ty.size, BitVec.getLsbD_setWidth, BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and, ↓reduceIte]
private theorem pair32_hi (x y : BitVec 32) :
    ((toBits (.pair i32 i32) (x, y)).ushiftRight 32).setWidth 32 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hge : ¬(32 + i < 32) := Nat.not_lt.mpr (Nat.le_add_right 32 i)
  simp only [toBits, i32, Ty.size, BitVec.getLsbD_setWidth, BitVec.ushiftRight_eq,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, hge,
    Nat.add_sub_cancel_left, decide_true, Bool.true_and, ↓reduceIte]
private theorem toBits_pair64_eq {a b : Ty} (heq : a = b) (ha : a.size = 64)
    (va : Val a) (vb : Val b) :
    (toBits (.pair a b) (va, vb)).cast
        (by simp only [Ty.size, ← heq, ha] : (Ty.pair a b).size = 128) =
      ((toBits b vb).cast (heq ▸ ha : b.size = 64) ++ (toBits a va).cast ha).cast
        (by decide : 64 + 64 = 128) := by
  subst heq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append, ha]
private theorem setWidth_cast_eq {m n : Nat} (h : m = n) (x : BitVec m) :
    (x.cast h).setWidth m = x := by subst h; exact BitVec.setWidth_eq x
private theorem setWidth_pair64_lo {a : Ty} (ha : a.size = 64) (hi64 lo64 : BitVec 64) :
    (((hi64 ++ lo64).cast (by decide : 64 + 64 = 128)).setWidth a.size) = lo64.cast ha.symm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64' : i < 64 := ha ▸ hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    hi, hi64', ↓reduceIte, decide_true, Bool.true_and]

private theorem vunpckhpd128_pair64_hi (x y : BitVec 64) :
    (BitVec.unpack (w := .W128) .W64 (high := true)
      ((x ++ y).cast (by decide : 64 + 64 = 128))
      ((x ++ y).cast (by decide : 64 + 64 = 128))).setWidth 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi128 : i < 128 := Nat.lt_trans hi (by decide)
  have hge : ¬(64 + i < 64) := Nat.not_lt.mpr (Nat.le_add_right 64 i)
  have hd : i / 64 = 0 := Nat.div_eq_of_lt hi
  have hm : i % 64 = i := Nat.mod_eq_of_lt hi
  rw [BitVec.getLsbD_setWidth, BitVec.unpack,
    getLsbD_ofLanes (simdW := .W128) (laneW := .W64) _ (by decide) i hi128]
  simp only [hd, hm, hi, decide_true, Bool.true_and, LaneWidth.bits, BitVec.lane,
    BitVec.getLsbD_extractLsb']
  change (x ++ y).getLsbD (64 + i) = x.getLsbD i
  have hsub : 64 + i - 64 = i := by omega
  rw [BitVec.getLsbD_append, ite_eq_right (fun h => absurd h hge), hsub]

/-! ## 2. Pure Matcher Elimination Helpers (`mkpair`/`unpair`/`bitcast`) -/

private theorem mkpair_match7_fb {α : Type}
    (h1 : PArg Reg64 RegMm CondCode f64 → PArg Reg64 RegMm CondCode f64 → RegMm → α)
    (h2 : PArg Reg64 RegMm CondCode (Ty.vec 1 f64) →
      PArg Reg64 RegMm CondCode (Ty.vec 1 f64) → RegMm → α)
    (h3 : PArg Reg64 RegMm CondCode (Ty.vec 2 f64) →
      PArg Reg64 RegMm CondCode (Ty.vec 2 f64) → RegMm → α)
    (hfb : ∀ b a, Option (F64VecShape a) → Option (F64VecShape b) →
      Tup (PArg Reg64 RegMm CondCode) [a, b] → Tup (PDst Reg64 RegMm CondCode) [a.pair b] → α)
    {a b : Ty} (sa : Option (F64VecShape a)) (sb : Option (F64VecShape b))
    (pas : Tup (PArg Reg64 RegMm CondCode) [a, b])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [a.pair b])
    (hcond : ¬(((a = .float .d ∧ b = .float .d) ∨
      (a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64) ∨ (a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64)) ∧
      ∃ vd, dsts = (.vec vd, ()))) :
    x64EmitMkpairIns.match_7 (fun _ _ _ _ _ _ => α) b a sa sb pas dsts h1 h2 h3 hfb =
      hfb b a sa sb pas dsts := by
  rcases dsts with ⟨d, ⟨⟩⟩
  rcases sa with _ | (_ | _ | _ | _)
  · rfl
  · rcases sb with _ | (_ | _ | _ | _) <;> try rfl
    cases d with | vec vd => exact absurd ⟨Or.inl ⟨rfl, rfl⟩, vd, rfl⟩ hcond | gpr _ => rfl
  · rcases sb with _ | (_ | _ | _ | _) <;> try rfl
    cases d with | vec vd => exact absurd ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), vd, rfl⟩ hcond | gpr _ => rfl
  · rcases sb with _ | (_ | _ | _ | _) <;> try rfl
    cases d with | vec vd => exact absurd ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), vd, rfl⟩ hcond | gpr _ => rfl
  · rfl

private def pdstVecOr {α : Type} {t : Ty} (fv : RegMm → α) (f0 : α) :
    PDst Reg64 RegMm CondCode t → α | .vec v => fv v | _ => f0
private def pdstVec2Or {α : Type} {a b : Ty} (fv : RegMm → RegMm → α) (f0 : α) :
    PDst Reg64 RegMm CondCode a → PDst Reg64 RegMm CondCode b → α
  | .vec v0, .vec v1 => fv v0 v1 | _, _ => f0

private theorem mkpairFb_match1_eq {α : Type}
    (h1 : PArg Reg64 RegMm CondCode i32 → PArg Reg64 RegMm CondCode i32 → RegMm → α)
    (h2 : ∀ a b, PArg Reg64 RegMm CondCode a → PArg Reg64 RegMm CondCode b → RegMm → α)
    (h3 : α) {a b : Ty} (pa : PArg Reg64 RegMm CondCode a) (pb : PArg Reg64 RegMm CondCode b)
    (d : PDst Reg64 RegMm CondCode (.pair a b))
    (h32 : a = .bits 32 → b = .bits 32 → ∀ vd, d = .vec vd → False) :
    x64EmitMkpairFallbackIns.match_1 (fun _ _ _ _ => α) a b (pa, pb, ()) (d, ())
      h1 h2 (fun _ _ _ _ => h3) = pdstVecOr (h2 a b pa pb) h3 d := by
  cases a with
  | bits na =>
    by_cases hna : na = 32
    · subst hna; cases b with
      | bits nb =>
        by_cases hnb : nb = 32
        · subst hnb; cases d with | gpr _ => rfl | vec vd => exact absurd rfl (h32 rfl rfl vd)
        · clear h32; delta x64EmitMkpairFallbackIns.match_1 x64SupportsVecOp._sparseCasesOn_4
          dsimp only
          exact Eq.trans (dite_eq_left rfl) (Eq.trans (dite_eq_right hnb) (by cases d <;> rfl))
      | _ => clear h32; cases d <;> rfl
    · clear h32; delta x64EmitMkpairFallbackIns.match_1 x64SupportsVecOp._sparseCasesOn_4
      dsimp only; exact Eq.trans (dite_eq_right hna) (by cases d <;> rfl)
  | _ => clear h32; cases d <;> rfl

private theorem x64EmitMkpair_dstVec {a b : Ty} {pas : Tup (PArg Reg64 RegMm CondCode) [a, b]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [.pair a b]} {c : List Instr} {clob : FlagMask}
    (hc : x64EmitMkpairIns pas dsts = some (c, clob)) : ∃ vd, dsts = (.vec vd, ()) := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  cases d with
  | vec vd => exact ⟨vd, rfl⟩
  | gpr r =>
    exfalso
    have h1 : x64EmitMkpairIns (pa, pb, ()) (.gpr r, ()) =
        x64EmitMkpairFallbackIns (pa, pb, ()) (.gpr r, ()) :=
      mkpair_match7_fb _ _ _ _ _ _ _ _ fun h => by rcases h with ⟨_, _, h⟩; cases h
    have h2 : x64EmitMkpairFallbackIns (pa, pb, ()) (.gpr r, ()) = none :=
      mkpairFb_match1_eq _ _ none pa pb (.gpr r) fun _ _ _ h => by cases h
    rw [h1, h2] at hc; cases hc

private theorem x64EmitMkpair_subvec_aux {a b : Ty}
    (h32 : ¬(a = .bits 32 ∧ b = .bits 32))
    (hf0 : ¬(a = .float .d ∧ b = .float .d))
    (hf1 : ¬(a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64))
    (hf2 : ¬(a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64))
    {pa : PArg Reg64 RegMm CondCode a} {pb : PArg Reg64 RegMm CondCode b} {vd : RegMm}
    {c : List Instr} {clob : FlagMask}
    (hc : x64EmitMkpairIns (pa, pb, ()) (.vec vd, ()) = some (c, clob)) :
    ∃ (h : a = b ∧ x64IsBridgeSubVec a ∧ a.size = 64),
      ((x64LoadSubVec64Ins h.2.2 .mm14 pa).bind fun la =>
        (x64LoadSubVec64Ins (h.1 ▸ h.2.2 : b.size = 64) vd pb).bind fun lb =>
          some (la ++ lb ++ [x64Avx128I (.pshufd (.avx (.xmm vd)) (.avx (.xmm vd)) (.int64 0x4e)),
            x64TernlogI .w128 vd .mm14 .mm14 0xFE], maskNone)) = some (c, clob) := by
  have h1 : x64EmitMkpairIns (pa, pb, ()) (.vec vd, ()) =
      x64EmitMkpairFallbackIns (pa, pb, ()) (.vec vd, ()) :=
    mkpair_match7_fb _ _ _ _ _ _ _ _ (by
      rintro ⟨h | h | h, _⟩; exact hf0 h; exact hf1 h; exact hf2 h)
  have h2 : x64EmitMkpairFallbackIns (pa, pb, ()) (.vec vd, ()) =
      if h : a = b ∧ x64IsBridgeSubVec a ∧ a.size = 64 then
        ((x64LoadSubVec64Ins h.2.2 .mm14 pa).bind fun la =>
          (x64LoadSubVec64Ins (h.1 ▸ h.2.2 : b.size = 64) vd pb).bind fun lb =>
            some (la ++ lb ++ [x64Avx128I (.pshufd (.avx (.xmm vd)) (.avx (.xmm vd)) (.int64 0x4e)),
              x64TernlogI .w128 vd .mm14 .mm14 0xFE], maskNone))
      else none :=
    mkpairFb_match1_eq _ _ none pa pb (.vec vd) fun ha hb _ _ => h32 ⟨ha, hb⟩
  rw [h1, h2] at hc
  by_cases h : a = b ∧ x64IsBridgeSubVec a ∧ a.size = 64
  · rw [dite_eq_left h] at hc; exact ⟨h, hc⟩
  · rw [dite_eq_right h] at hc; cases hc

private theorem unpair_match7_fb {α : Type}
    (h1 : PArg Reg64 RegMm CondCode (Ty.vec 1 f64) → RegMm → RegMm → α)
    (h2 : PArg Reg64 RegMm CondCode (Ty.vec 2 f64) → RegMm → RegMm → α)
    (h3 : PArg Reg64 RegMm CondCode (Ty.vec 3 f64) → RegMm → RegMm → α)
    (hfb : ∀ b a, Option (F64VecShape a) → Option (F64VecShape b) →
      Tup (PArg Reg64 RegMm CondCode) [a.pair b] → Tup (PDst Reg64 RegMm CondCode) [a, b] → α)
    {a b : Ty} (sa : Option (F64VecShape a)) (sb : Option (F64VecShape b))
    (pas : Tup (PArg Reg64 RegMm CondCode) [a.pair b])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [a, b])
    (hcond : ¬(((a = .float .d ∧ b = .float .d) ∨
      (a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64) ∨ (a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64)) ∧
      ∃ v0 v1, dsts = (.vec v0, .vec v1, ()))) :
    x64EmitUnpairIns.match_7 (fun _ _ _ _ _ _ => α) b a sa sb pas dsts h1 h2 h3 hfb =
      hfb b a sa sb pas dsts := by
  rcases dsts with ⟨d0, d1, ⟨⟩⟩
  rcases sa with _ | (_ | _ | _ | _)
  · rfl
  · rcases sb with _ | (_ | _ | _ | _) <;> try rfl
    cases d0 with | gpr _ => rfl | vec v0 =>
      cases d1 with | gpr _ => rfl | vec v1 => exact absurd ⟨Or.inl ⟨rfl, rfl⟩, v0, v1, rfl⟩ hcond
  · rcases sb with _ | (_ | _ | _ | _) <;> try rfl
    cases d0 with | gpr _ => rfl | vec v0 =>
      cases d1 with | gpr _ => rfl | vec v1 =>
        exact absurd ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), v0, v1, rfl⟩ hcond
  · rcases sb with _ | (_ | _ | _ | _) <;> try rfl
    cases d0 with | gpr _ => rfl | vec v0 =>
      cases d1 with | gpr _ => rfl | vec v1 =>
        exact absurd ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), v0, v1, rfl⟩ hcond
  · rfl

private theorem unpairFb_match3_eq {α : Type}
    (h1 : PArg Reg64 RegMm CondCode (.pair i32 i32) → Reg64 → Reg64 → α)
    (h2 : ∀ a b, PArg Reg64 RegMm CondCode (.pair a b) → RegMm → RegMm → α) (h3 : α)
    {a b : Ty} (pa : PArg Reg64 RegMm CondCode (.pair a b))
    (d0 : PDst Reg64 RegMm CondCode a) (d1 : PDst Reg64 RegMm CondCode b)
    (hgpr : a = .bits 32 → b = .bits 32 → ∀ r0 r1, d0 = .gpr r0 → d1 = .gpr r1 → False) :
    x64EmitUnpairFallbackIns.match_3 (fun _ _ _ _ => α) a b (pa, ()) (d0, d1, ())
      h1 h2 (fun _ _ _ _ => h3) = pdstVec2Or (h2 a b pa) h3 d0 d1 := by
  cases a with
  | bits na =>
    by_cases hna : na = 32
    · subst hna; cases b with
      | bits nb =>
        by_cases hnb : nb = 32
        · subst hnb; cases d0 with
          | gpr r0 => cases d1 with
            | gpr r1 => exact absurd rfl (hgpr rfl rfl r0 r1 rfl)
            | vec _ => rfl
          | vec _ => clear hgpr; cases d1 <;> rfl
        · clear hgpr; delta x64EmitUnpairFallbackIns.match_3 x64SupportsVecOp._sparseCasesOn_4
          dsimp only
          exact Eq.trans (dite_eq_left rfl)
            (Eq.trans (dite_eq_right hnb) (by cases d0 <;> cases d1 <;> rfl))
      | _ => clear hgpr; cases d0 <;> cases d1 <;> rfl
    · clear hgpr; delta x64EmitUnpairFallbackIns.match_3 x64SupportsVecOp._sparseCasesOn_4
      dsimp only; exact Eq.trans (dite_eq_right hna) (by cases d0 <;> cases d1 <;> rfl)
  | _ => clear hgpr; cases d0 <;> cases d1 <;> rfl

private def x64UnpairSubVecBody {a b : Ty} (h : a = b ∧ x64IsBridgeSubVec a ∧ a.size = 64)
    (v0 v1 : RegMm) : PArg Reg64 RegMm CondCode (.pair a b) → Option (List Instr × FlagMask)
  | .vec vs => some ([x64Avx128I (.vunpckhpd (.xmm .mm14) (.xmm vs) (.avx (.xmm vs))),
      x64Avx128I (.vmovq (.xmm v0) (.xmm vs)),
      x64Avx128I (.vmovq (.xmm v1) (.xmm .mm14))], maskNone)
  | .imm c => some (x64Movi64Ins v0 (BitVec.cast h.2.2 (toBits a c.1)) ++
      x64Movi64Ins v1 (BitVec.cast (h.1 ▸ h.2.2) (toBits b c.2)), maskNone)
  | _ => none

private theorem x64EmitUnpair_none_of_dst {a b : Ty}
    (pa : PArg Reg64 RegMm CondCode (.pair a b))
    (d0 : PDst Reg64 RegMm CondCode a) (d1 : PDst Reg64 RegMm CondCode b)
    (hgpr : ¬(a = .bits 32 ∧ b = .bits 32 ∧ ∃ r0 r1, d0 = .gpr r0 ∧ d1 = .gpr r1))
    (hvec : ¬(∃ v0 v1, d0 = .vec v0 ∧ d1 = .vec v1)) :
    x64EmitUnpairIns (pa, ()) (d0, d1, ()) = none := by
  have h1 : x64EmitUnpairIns (pa, ()) (d0, d1, ()) =
      x64EmitUnpairFallbackIns (pa, ()) (d0, d1, ()) :=
    unpair_match7_fb _ _ _ _ _ _ _ _ fun h => by
      rcases h with ⟨_, v0, v1, h⟩
      exact hvec ⟨v0, v1, (Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
  rw [h1]
  have hg : a = .bits 32 → b = .bits 32 → ∀ r0 r1, d0 = .gpr r0 → d1 = .gpr r1 → False :=
    fun ha hb r0 r1 h0 h1' => hgpr ⟨ha, hb, r0, r1, h0, h1'⟩
  cases d0 with
  | vec v0 =>
    cases d1 with
    | vec v1 => exact absurd ⟨v0, v1, rfl, rfl⟩ hvec
    | gpr _ | flag _ =>
      exact unpairFb_match3_eq _ _ none pa (.vec v0) _ fun _ _ _ _ h _ => by cases h
  | gpr _ => exact unpairFb_match3_eq _ _ none pa _ d1 hg
  | flag _ => rfl

private theorem x64EmitUnpair_vec_eq {a b : Ty}
    (hf0 : ¬(a = .float .d ∧ b = .float .d))
    (hf1 : ¬(a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64))
    (hf2 : ¬(a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64))
    (pa : PArg Reg64 RegMm CondCode (.pair a b)) (v0 v1 : RegMm) :
    x64EmitUnpairIns (pa, ()) (.vec v0, .vec v1, ()) =
      if v0 == v1 then none
      else if h : a = b ∧ x64IsBridgeSubVec a ∧ a.size = 64 then
        x64UnpairSubVecBody h v0 v1 pa
      else none := by
  have h1 : x64EmitUnpairIns (pa, ()) (.vec v0, .vec v1, ()) =
      x64EmitUnpairFallbackIns (pa, ()) (.vec v0, .vec v1, ()) :=
    unpair_match7_fb _ _ _ _ _ _ _ _ (by
      rintro ⟨h | h | h, _⟩; exact hf0 h; exact hf1 h; exact hf2 h)
  rw [h1]
  exact unpairFb_match3_eq _ _ none pa (.vec v0) (.vec v1) fun _ _ _ _ h _ => by cases h

private theorem x64EmitUnpairIns_i32_eq (pa : PArg Reg64 RegMm CondCode (.pair i32 i32))
    (r0 r1 : Reg64) :
    x64EmitUnpairIns (pa, ()) (.gpr r0, .gpr r1, ()) =
      if r0 == r1 then none
      else (match pa with
        | .vec vs => some [x64Avx128I (.vmovOut .W64 (.reg (q .r10)) (.xmm vs))]
        | .imm c => some [x64MoviI .r10 (toBits (.pair i32 i32) c)]
        | _ => none).map fun lp =>
          (lp ++ [ins32I (.mov (.reg (d r0)) (.reg (d .r10))),
            insI (.shr (.reg (q .r10)) (.imm8 (.int64 32))),
            ins32I (.mov (.reg (d r1)) (.reg (d .r10)))], maskAll) := by
  cases pa <;> rfl

private theorem x64EmitF64Bitcast_none_of_ne {t u : Ty}
    (pa : PArg Reg64 RegMm CondCode t) (d : PDst Reg64 RegMm CondCode u)
    (hf : ¬(t = .float .d ∧ u = .bits 64)) (hb : ¬(t = .bits 64 ∧ u = .float .d)) :
    x64EmitF64BitcastIns t u (pa, ()) (d, ()) = none := by
  change x64EmitF64BitcastIns.match_1 (fun _ _ _ _ => Option (List Instr × FlagMask))
    t u (pa, ()) (d, ()) _ _ _ (fun _ _ _ _ => none) = none
  cases t with
  | float ft =>
    cases ft with
    | d =>
      cases u with
      | bits nu =>
        by_cases hnu : nu = 64
        · subst hnu; exact absurd ⟨rfl, rfl⟩ hf
        · delta x64EmitF64BitcastIns.match_1 x64SupportsVecOp._sparseCasesOn_3
            x64IsF64Vec._sparseCasesOn_1 x64SupportsVecOp._sparseCasesOn_4
          dsimp only; rw [dite_eq_right hnu]
      | _ => rfl
    | _ => rfl
  | bits nt =>
    by_cases hnt : nt = 64
    · subst hnt; cases u with
      | float fu => cases fu with | d => exact absurd ⟨rfl, rfl⟩ hb | _ => rfl
      | _ => rfl
    · delta x64EmitF64BitcastIns.match_1 x64SupportsVecOp._sparseCasesOn_3
      dsimp only; rw [dite_eq_right hnt]
  | _ => rfl

/-! ## 3. `mkpair` & `unpair` Bridge Soundness -/

private theorem x64EmitMkpair_i32_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode i32} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 32} {P : Tup Val [.pair i32 i32] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitMkpairIns (a := i32) (b := i32) (pa, pb, ()) (.vec vd, ()) = some (c, clob))
    (hpaG : ∀ r ∈ tupArgGprs (ts := [i32, i32]) (pa, pb, ()), r ∉ x64Scratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [i32, i32]) (pa, pb, ()) (va, vb, ()))
    (hwp : P ((va, vb), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [.pair i32 i32])
        (.vec vd, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  change (x64LoadI32ToGprIns .r10 pa).bind (fun la =>
    (x64LoadI32ToGprIns .r11 pb).bind (fun lb =>
      some (la ++ lb ++ [insI (.shl (↑(q .r11)) (.imm8 (.int64 32))),
        insI (.or (↑(q .r10)) (.reg (q .r11))),
        x64Avx128I (.vmovIn .W64 (.xmm vd) ↑(q .r10))], maskAll))) = some (c, clob) at hc
  obtain ⟨la, hla, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨lb, hlb, hc⟩ := Option.bind_eq_some_iff.mp hc; cases hc
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append (x64LoadI32ToGpr_wp .r10 hla hha) fun s1 h1 => ?_
  have hhb1 : x64Mach.PArgHolds s1 i32 pb vb := by
    cases pb with
    | imm _ => exact hhb
    | vec _ => dsimp only [x64LoadI32ToGprIns] at hlb; cases hlb
    | gpr r =>
      have hr : r ∈ tupArgGprs (ts := [i32, i32]) (pa, .gpr r, ()) := by
        dsimp only [tupArgGprs, tupFlatMap, PArg.gprs]
        exact List.mem_append_right _ List.mem_cons_self
      have hr10 : r ≠ .r10 := (ne_of_not_mem_x64Scratch (hpaG r hr)).1
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [h1.2.2.1 r hr10]; exact hhb.2⟩
  refine Program.wp.append (x64LoadI32ToGpr_wp .r11 hlb hhb1) fun s2 h2 => ?_
  refine Program.wp.cons (Directive.FallsTo.wp (x64Shl32Imm_fallsTo .r11 s2)) fun s3 h3 => ?_
  refine Program.wp.cons (Directive.FallsTo.wp (x64Or64_fallsTo .r10 .r11 s3)) fun s4 h4 => ?_
  refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovIn64_reg vd .r10 s4))
    fun _ h5 => ?_
  subst h5
  have h10_4 : s4.regs.get64 .r10 = (vb ++ va).cast (by decide : 32 + 32 = 64) := by
    rw [h4.2.2, Reg64s.get64_set64_same, h3.2.2, Reg64s.get64_set64_of_ne _ _ _ _ (by decide),
      h2.2.2.1 .r10 (by decide), h1.2.2.2, Reg64s.get64_set64_same, h2.2.2.2, mkpair32_bits]
  refine ⟨⟨⟨((va, vb), ()), hwp, TRel.cons ⟨by decide, ?_⟩ .nil⟩,
      h4.1.trans (h3.1.trans (h2.1.trans h1.1))⟩,
    vecFrame_upd (fun r hr => by
        have hne := ne_of_not_mem_x64Scratch hr
        rw [h4.2.2, Reg64s.get64_set64_of_ne _ _ _ _ hne.1.symm,
          h3.2.2, Reg64s.get64_set64_of_ne _ _ _ _ hne.2.symm,
          h2.2.2.1 r hne.2, h1.2.2.1 r hne.1])
      (fun vr hvr => by
        have hv : vr ≠ vd := fun e => hvr (e ▸ List.mem_cons_self)
        dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ hv.symm, h4.2.1, h3.2.1, h2.2.1, h1.2.1])
      (Or.inl rfl)⟩
  dsimp only [x64Mach, toBits, Ty.size]
  rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq, h10_4]

private theorem x64EmitMkpair_spec {h : Host} {k : Nat} {a b : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [a, b]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [.pair a b]}
    {c : List Instr} {clob : FlagMask} {va : Val a} {vb : Val b} {P : Tup Val [.pair a b] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hf0 : ¬(a = .float .d ∧ b = .float .d))
    (hf1 : ¬(a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64))
    (hf2 : ¬(a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64))
    (hc : x64EmitMkpairIns pas dsts = some (c, clob))
    (hpaG : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas (va, vb, ()))
    (hwp : P ((va, vb), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) (tupDstGprs dsts ++ x64Scratch)
      (tupDstVecs dsts ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  obtain ⟨vd, hdv⟩ := x64EmitMkpair_dstVec hc
  rcases pas with ⟨pa, pb, ⟨⟩⟩; subst hdv
  by_cases h32 : a = .bits 32 ∧ b = .bits 32
  · rcases h32 with ⟨rfl, rfl⟩
    exact x64EmitMkpair_i32_spec hc hpaG hhold hwp
  · have hvd : vd ∉ x64VecScratch := hdV vd List.mem_cons_self
    have h14d : (.mm14 : RegMm) ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
    rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
    obtain ⟨hcond, hc'⟩ := x64EmitMkpair_subvec_aux h32 hf0 hf1 hf2 hc
    have hb64 : b.size = 64 := hcond.1 ▸ hcond.2.2
    obtain ⟨la, hla, hc'⟩ := Option.bind_eq_some_iff.mp hc'
    obtain ⟨lb, hlb, hc'⟩ := Option.bind_eq_some_iff.mp hc'; cases hc'
    have hsz128 : (Ty.pair a b).size = 128 := by simp only [Ty.size, ← hcond.1, hcond.2.2]
    refine vecOpFallsTo_P (hsz128 ▸ by decide : (Ty.pair a b).size ≤ 512) hwp ?_
    simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
    refine Program.wp.append
      (x64LoadSubVec64_wp hcond.2.2 .mm14 vd (mem_vd_x64VecScratch_14 vd) hla hha) fun s1 h1 => ?_
    have hpb1 : x64Mach.PArgHolds s1 b pb vb := by
      cases pb with
      | gpr _ | flag _ => dsimp only [x64LoadSubVec64Ins] at hlb; cases hlb
      | imm _ => exact hhb
      | vec rb =>
        have hrb : rb ∈ tupArgVecs (ts := [a, b]) (pa, .vec rb, ()) :=
          pargVecs_sub_2_2 pa (.vec rb) rb List.mem_cons_self
        have hrb14 : rb ≠ .mm14 := (ne_of_not_mem_x64VecScratch (hpaV rb hrb)).1
        exact ⟨hhb.1, by dsimp only [x64Mach]; rw [h1.2.1 rb hrb14]; exact hhb.2⟩
    refine Program.wp.append (x64LoadSubVec64_wp hb64 vd vd List.mem_cons_self hlb hpb1)
      fun s2 h2 => ?_
    refine Program.wp.cons (Directive.FallsTo.wp (x64Pshufd_fallsTo vd vd 0x4e#8 s2))
      fun _ h3 => ?_
    subst h3
    refine Program.wp.mono (x64TernlogD_step .w128 vd vd .mm14 .mm14 List.mem_cons_self 0xFE#8 _)
      fun s' h4 => ?_
    have hf3 : VecStepFrame vd s2 { s2 with zmms := (s2.zmms.setLegacy (.xmm vd)
        (((s2.zmms.get512 vd).setWidth 128).shuffleDwords 0x4e#8)) } :=
      ⟨rfl, rfl, fun _ _ => rfl, fun _ hvr =>
        RegZmms.get512_setLegacy_xmm_of_ne _
          (fun e => hvr (by subst e; exact List.mem_cons_self)) _⟩
    refine ⟨((h1.1.trans h2.1).trans hf3).trans h4.1, ?_⟩
    have hvd' : (s'.zmms.get512 vd).setWidth 128 = _ := h4.2
    rw [← BitVec.setWidth_setWidth_of_le (s'.zmms.get512 vd) (Nat.le_of_eq hsz128),
      hvd', RegZmms.get512_setLegacy_xmm_of_ne _ h14d.symm, RegZmms.get512_setLegacy_xmm,
      setWidth_replaceLow (by decide), h2.2.1 .mm14 h14d, h2.2.2, h1.2.2, ternaryLogic_or,
      shufd_0x4e_combine128, ← toBits_pair64_eq hcond.1 hcond.2.2 va vb, setWidth_cast_eq]

private theorem pDstHolds_gpr32 {s : MachineData} {r : Reg64} {v : BitVec 32}
    (h : (s.regs.get64 r).setWidth 32 = v) : x64Mach.PDstHolds s i32 (.gpr r) v := ⟨by decide, h⟩
private theorem zmms_set_xmm64_width {zm : RegZmms} {v : RegMm} {x : BitVec 512}
    {sz : Nat} (hsz : sz ≤ 64) :
    ((zm.set (.xmm v) ((x.setWidth 64).setWidth 128)).get512 v).setWidth sz = x.setWidth sz := by
  rw [RegZmms.get512_set_xmm_same,
    BitVec.setWidth_setWidth_of_le _ (Nat.le_trans hsz (by decide : 64 ≤ 512)),
    BitVec.setWidth_setWidth_of_le _ (Nat.le_trans hsz (by decide : 64 ≤ 128)),
    BitVec.setWidth_setWidth_of_le _ hsz]
private theorem pDstHolds_vec64 {s : MachineData} {t : Ty} (ht : t.size = 64)
    {v : RegMm} (c : Val t)
    (h : s.zmms.get512 v = (((toBits t c).cast ht).setWidth 128).setWidth 512) :
    x64Mach.PDstHolds s t (.vec v) c := by
  refine ⟨ht ▸ by decide, ?_⟩; change (s.zmms.get512 v).setWidth t.size = toBits t c
  rw [h, BitVec.setWidth_setWidth_of_le _ (ht ▸ by decide : t.size ≤ 512),
    BitVec.setWidth_setWidth_of_le _ (ht ▸ by decide : t.size ≤ 128), setWidth_of_eq ht.symm]; rfl

private theorem x64EmitUnpair_i32_spec {h : Host} {k : Nat} {r0 r1 : Reg64}
    {pa : PArg Reg64 RegMm CondCode (.pair i32 i32)} {c : List Instr} {clob : FlagMask}
    {v : Val (.pair i32 i32)} {P : Tup Val [i32, i32] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitUnpairIns (a := i32) (b := i32) (pa, ()) (.gpr r0, .gpr r1, ()) = some (c, clob))
    (hdG : ∀ r ∈ tupDstGprs (V := RegMm) (C := CondCode) (ts := [i32, i32]) (.gpr r0, .gpr r1, ()),
      r ∉ x64Scratch)
    (hhv : x64Mach.PArgHolds s (.pair i32 i32) pa v) (hwp : P (v.1, v.2, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([r0, r1] ++ x64Scratch) ([] ++ x64VecScratch)
      clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [i32, i32])
        (.gpr r0, .gpr r1, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  rw [x64EmitUnpairIns_i32_eq] at hc
  cases heq : (r0 == r1)
  · have h01 : r0 ≠ r1 := fun e => Bool.false_ne_true (by
      rw [← heq]; subst e; exact reg64_beq_self r0)
    rw [heq, ite_eq_right Bool.false_ne_true] at hc
    obtain ⟨lp, hlp_eq, hc'⟩ := Option.map_eq_some_iff.mp hc; cases hc'
    have hr0_10 : r0 ≠ .r10 := (ne_of_not_mem_x64Scratch (hdG r0 List.mem_cons_self)).1
    have hlp : @Program.wp h (emitClean lp) (fun s1 => s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧
        (∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) ∧
        s1.regs.get64 .r10 = toBits (.pair i32 i32) v) (fun _ _ => False) s := by
      cases pa with
      | gpr _ => cases hlp_eq
      | vec vs =>
        cases hlp_eq; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (x64VmovOut64_reg_fallsTo .r10 vs s))
          fun _ h1 => ?_
        subst h1
        exact ⟨rfl, rfl, fun r hr => Reg64s.get64_set64_of_ne _ _ _ _ hr.symm, by
          rw [Reg64s.get64_set64_same]; exact hhv.2⟩
      | imm cc =>
        cases hlp_eq; rcases hhv with rfl; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp
          (IselStep.fallsTo_movi64 s .r10 (toBits (.pair i32 i32) cc))) fun _ h1 => ?_
        subst h1
        exact ⟨rfl, rfl, fun r hr => Reg64s.get64_set64_of_ne _ _ _ _ hr.symm,
          by rw [Reg64s.get64_set64_same]⟩
    apply vecFallsTo_of_wp
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine Program.wp.append hlp fun s1 h1 => ?_
    refine Program.wp.cons (Directive.FallsTo.wp (x64Mov32_fallsTo r0 .r10 s1)) fun _ h2 => ?_
    subst h2
    refine Program.wp.cons (Directive.FallsTo.wp (x64Shr32Imm_fallsTo .r10 _)) fun s3 h3 => ?_
    refine Program.wp.mono (Directive.FallsTo.wp (x64Mov32_fallsTo r1 .r10 s3)) fun _ h4 => ?_
    subst h4
    have hg_r0 : s3.regs.get64 r0 = (v.1).setWidth 64 := by
      rw [h3.2.2]; dsimp only
      rw [Reg64s.get64_set64_of_ne _ _ _ _ hr0_10.symm, Reg64s.get64_set64_same,
        h1.2.2.2, pair32_lo]
    have hg_r1 : (s3.regs.get64 .r10).setWidth 32 = v.2 := by
      rw [h3.2.2]; dsimp only
      rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ _ _ _ hr0_10, h1.2.2.2, pair32_hi]
    refine ⟨⟨⟨(v.1, v.2, ()), hwp,
        TRel.cons (pDstHolds_gpr32 (by
          dsimp only [x64Mach]; rw [Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm h01), hg_r0,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]))
        (TRel.cons (pDstHolds_gpr32 (by
          dsimp only [x64Mach]; rw [Reg64s.get64_set64_same,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, hg_r1]))
          .nil)⟩, h3.1.trans h1.1⟩,
      vecFrame_upd (fun r hr => by
          have h := not_mem_gprScratch2 hr
          rw [Reg64s.get64_set64_of_ne _ _ _ _ h.2.1.symm, h3.2.2,
            Reg64s.get64_set64_of_ne _ _ _ _ h.2.2.1.symm,
            Reg64s.get64_set64_of_ne _ _ _ _ h.1.symm, h1.2.2.1 r h.2.2.1])
        (fun vr _ => by rw [h3.2.1, h1.2.1]) (Or.inl rfl)⟩
  · rw [heq, ite_eq_left rfl] at hc; cases hc

private theorem vunpckhpd128_fallsTo_local (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vunpckhpd (.xmm vd) (.xmm vs) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (BitVec.unpack (w := .W128) .W64 (high := true)
          (s.zmms.get (.xmm vs)) (s.zmms.get (.xmm vs)))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl

private theorem x64EmitUnpair_subvec_spec {h : Host} {k : Nat} {a b : Ty} {v0 v1 : RegMm}
    {pa : PArg Reg64 RegMm CondCode (.pair a b)} {c : List Instr} {clob : FlagMask}
    {v : Val (.pair a b)} {P : Tup Val [a, b] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hf0 : ¬(a = .float .d ∧ b = .float .d))
    (hf1 : ¬(a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64))
    (hf2 : ¬(a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64))
    (hc : x64EmitUnpairIns (pa, ()) (.vec v0, .vec v1, ()) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [.pair a b]) (pa, ()), vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs (R := Reg64) (C := CondCode) (ts := [a, b]) (.vec v0, .vec v1, ()),
      vr ∉ x64VecScratch)
    (hhv : x64Mach.PArgHolds s (.pair a b) pa v) (hwp : P (v.1, v.2, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([v0, v1] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [a, b])
        (.vec v0, .vec v1, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  rw [x64EmitUnpair_vec_eq hf0 hf1 hf2] at hc
  by_cases heq : (v0 == v1) = true
  · rw [ite_eq_left heq] at hc; cases hc
  have hv01 : v0 ≠ v1 := fun e => heq (e ▸ regMm_beq_true rfl)
  have hv0 : v0 ∉ x64VecScratch := hdV v0 List.mem_cons_self
  have h14_v0 : (.mm14 : RegMm) ≠ v0 := (ne_of_not_mem_x64VecScratch hv0).1.symm
  rw [ite_eq_right heq] at hc
  by_cases hcond : a = b ∧ x64IsBridgeSubVec a ∧ a.size = 64
  · rw [dite_eq_left hcond] at hc
    have hb64 : b.size = 64 := hcond.1 ▸ hcond.2.2
    have hle128 : (Ty.pair a b).size = 128 := by simp only [Ty.size, ← hcond.1, hcond.2.2]
    cases pa with
    | gpr _ => delta x64UnpairSubVecBody at hc; cases hc
    | vec vs =>
      delta x64UnpairSubVecBody at hc; cases hc
      have hvs : vs ∉ x64VecScratch := hpaV vs List.mem_cons_self
      have h14_vs : (.mm14 : RegMm) ≠ vs := (ne_of_not_mem_x64VecScratch hvs).1.symm
      apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (vunpckhpd128_fallsTo_local .mm14 vs s))
        fun _ h1 => ?_; subst h1
      refine Program.wp.cons (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg v0 vs _))
        fun _ h2 => ?_; subst h2
      refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg v1 .mm14 _))
        fun _ h3 => ?_; subst h3
      have hvs_eq : (s.zmms.get512 vs).setWidth 128 =
          (((toBits b v.2).cast hb64 ++ (toBits a v.1).cast hcond.2.2).cast
            (by decide : 64 + 64 = 128)) := by
        rw [← BitVec.setWidth_setWidth_of_le (s.zmms.get512 vs) (Nat.le_of_eq hle128.symm),
          hhv.2, setWidth_of_eq hle128, toBits_pair64_eq hcond.1 hcond.2.2 v.1 v.2]
      refine ⟨⟨⟨(v.1, v.2, ()), hwp, TRel.cons ⟨hcond.2.2 ▸ by decide, ?_⟩
          (TRel.cons ⟨hb64 ▸ by decide, ?_⟩ .nil)⟩, rfl⟩,
        vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
          have hv := not_mem_vecScratch2 hvr; dsimp only
          rw [RegZmms.get512_set_xmm_of_ne _ hv.2.1.symm,
            RegZmms.get512_set_xmm_of_ne _ hv.1.symm,
            RegZmms.get512_set_xmm_of_ne _ hv.2.2.1.symm]) (Or.inr rfl)⟩
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_xmm_of_ne _ hv01.symm,
          zmms_set_xmm64_width (Nat.le_of_eq hcond.2.2),
          RegZmms.get512_set_xmm_of_ne _ h14_vs,
          ← BitVec.setWidth_setWidth_of_le (s.zmms.get512 vs)
            (hcond.2.2 ▸ by decide : a.size ≤ 128),
          hvs_eq, setWidth_pair64_lo hcond.2.2, BitVec.cast_cast, BitVec.cast_eq]
      · dsimp only [x64Mach]
        rw [zmms_set_xmm64_width (Nat.le_of_eq hb64),
          RegZmms.get512_set_xmm_of_ne _ h14_v0.symm, RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (hb64 ▸ by decide : b.size ≤ 512),
          RegZmms.get_eq_setWidth, show AvxReg.base (.xmm vs) = vs from rfl, hvs_eq,
          ← BitVec.setWidth_setWidth_of_le _ (Nat.le_of_eq hb64),
          vunpckhpd128_pair64_hi, setWidth_cast_eq]
    | imm cc =>
      rcases hhv with rfl; delta x64UnpairSubVecBody at hc; cases hc
      apply vecFallsTo_of_wp; rw [emitClean_append]
      refine Program.wp.append (x64Movi64_wp v0 _ s) fun s1 h1 => ?_
      refine Program.wp.mono (x64Movi64_wp v1 _ s1) fun s2 h2 => ?_
      exact ⟨⟨⟨(cc.1, cc.2, ()), hwp,
          TRel.cons (pDstHolds_vec64 hcond.2.2 cc.1 (by rw [h2.2.2.2.1 v0 hv01, h1.2.2.2.2]))
          (TRel.cons (pDstHolds_vec64 hb64 cc.2 h2.2.2.2.2) .nil)⟩, h2.1.trans h1.1⟩,
        vecFrame_upd (fun r hr => (h2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1).trans
            (h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1))
          (fun vr hvr => by
            have hv := not_mem_vecScratch2 hvr
            exact (h2.2.2.2.1 vr hv.2.1).trans (h1.2.2.2.1 vr hv.1))
          (Or.inr (h2.2.1.trans h1.2.1))⟩
  · rw [dite_eq_right hcond] at hc; cases hc

private theorem x64EmitUnpair_dst_cases {a b : Ty}
    {pa : PArg Reg64 RegMm CondCode (.pair a b)}
    {d0 : PDst Reg64 RegMm CondCode a} {d1 : PDst Reg64 RegMm CondCode b}
    {c : List Instr} {clob : FlagMask}
    (hc : x64EmitUnpairIns (pa, ()) (d0, d1, ()) = some (c, clob)) :
    (a = .bits 32 ∧ b = .bits 32 ∧ ∃ r0 r1, d0 = .gpr r0 ∧ d1 = .gpr r1) ∨
    (∃ v0 v1, d0 = .vec v0 ∧ d1 = .vec v1) := by
  by_cases hgpr : a = .bits 32 ∧ b = .bits 32 ∧ ∃ r0 r1, d0 = .gpr r0 ∧ d1 = .gpr r1
  · exact Or.inl hgpr
  by_cases hvec : ∃ v0 v1, d0 = .vec v0 ∧ d1 = .vec v1
  · exact Or.inr hvec
  rw [x64EmitUnpair_none_of_dst pa d0 d1 hgpr hvec] at hc; cases hc

private theorem x64EmitUnpair_spec {h : Host} {k : Nat} {a b : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [.pair a b]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [a, b]}
    {c : List Instr} {clob : FlagMask} {v : Val (.pair a b)} {P : Tup Val [a, b] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hf0 : ¬(a = .float .d ∧ b = .float .d))
    (hf1 : ¬(a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64))
    (hf2 : ¬(a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64))
    (hc : x64EmitUnpairIns pas dsts = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdG : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas (v, ())) (hwp : P (v.1, v.2, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) (tupDstGprs dsts ++ x64Scratch)
      (tupDstVecs dsts ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d0, d1, ⟨⟩⟩; rcases hhold with _ | ⟨hhv, _⟩
  rcases x64EmitUnpair_dst_cases hc with ⟨rfl, rfl, r0, r1, rfl, rfl⟩ | ⟨v0, v1, rfl, rfl⟩
  · exact x64EmitUnpair_i32_spec hc hdG hhv hwp
  · exact x64EmitUnpair_subvec_spec hf0 hf1 hf2 hc hpaV hdV hhv hwp

/-! ## 4. Per-Opcode `x64Vop` Helpers & Master Dispatcher -/

private def VopGoal (h : Host) (k : Nat) {rs : List Ty}
    (dsts : Tup (PDst Reg64 RegMm CondCode) rs) (ci : List Instr) (clob : FlagMask)
    (P : Tup Val rs → Prop) (s : MachineData) (post : MachineState → Prop) : Prop :=
  x64Mach.FallsTo x64CondReads h k (emitClean ci) (tupDstGprs dsts ++ x64Scratch)
    (tupDstVecs dsts ++ x64VecScratch) clob s
    (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
      x64Mach.mem s' = x64Mach.mem s) post

private theorem shuffleDwords_cast {p : Nat} (h : p = 128) (x : BitVec p) (imm : BitVec 8) :
    (x.cast h).shuffleDwords (w := .W128) imm = (LeanQbe.T.shuffleDwords x imm).cast h := by
  subst h; exact (shuffleDwords_eq (w := .W128) x imm).symm
private theorem shuffleBytes_cast {p : Nat} (h : p = 128) (a m : BitVec p) :
    (a.cast h).shuffleBytes (w := .W128) (m.cast h) = (LeanQbe.T.shuffleBytes a m).cast h := by
  subst h; exact (shuffleBytes_eq (w := .W128) a m).symm
private theorem alignBytes_cast {p : Nat} (h : p = 128) (a b : BitVec p) (imm : BitVec 8) :
    BitVec.alignBytes (w := .W128) (a.cast h) (b.cast h) imm =
      (LeanQbe.T.alignBytes a b imm).cast h := by
  subst h; exact (alignBytes_eq (w := .W128) a b imm).symm
private theorem blendWords_cast {p : Nat} (h : p = 128) (a b : BitVec p) (imm : BitVec 8) :
    (a.cast h).blendWords (w := .W128) (b.cast h) imm = (LeanQbe.T.blendWords a b imm).cast h := by
  subst h; exact (blendWords_eq (w := .W128) a b imm).symm

private theorem x64FloatBin128_wp {h : Host} {k : Nat} {t : Ty}
    (op : Float32 → Float32 → Float32)
    (mop : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (hlane : ∀ x y k, floatResultWp .s (mop .binary32 (unpackFloat .s x) (unpackFloat .s y)) k →
      k (sseBinOp op x y))
    {emit : RegMm → RegMm → Instr}
    (hemit : ∀ d src st, Directive.FallsTo (.instr (emit d src)) st
      (fun st' => st' = { st with zmms := (st.zmms.setLegacy (.xmm d)
        (BitVec.packedBinOp (simdW := .W128) .W32 (sseBinOp op)
          ((st.zmms.get512 d).setWidth 128) ((st.zmms.get512 src).setWidth 128))) }))
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {c : List Instr} {clob : FlagMask} {va vb : Val t} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64BinInPlace128Ins (x64IsF32Vec t && t.size == 128) pas dsts emit = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas (va, vb, ()))
    (hwp : liftFloatRel2 mop t va vb (fun r => P (r, ()))) :
    VopGoal h k dsts c clob P s post := by
  obtain ⟨vd, _, hok, rfl, rfl, hwp0⟩ := x64BinInPlace128_wp (ok := x64IsF32Vec t && t.size == 128)
    (f := BitVec.packedBinOp (simdW := .W128) .W32 (sseBinOp op))
    (fun hh => beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).2) hemit hc hpaV hdV hhold
  obtain ⟨hf32, hsz⟩ := Bool.and_eq_true_iff.mp hok
  have ht_eq := x64IsF32Vec_128_eq hf32 (beq_iff_eq.mp hsz); subst ht_eq
  have hp := sseBinOp_v4f32_spec op mop hlane va vb (fun r => P (r, ())) hwp
  refine vecOpFallsTo_P (by decide) hp (Program.wp.mono hwp0 fun s' hr =>
    ⟨hr.1, by rw [hr.2]; exact (toBits_ofBits v4f32 _).symm⟩)

private theorem x64WideTernlogBinIns_elim {t : Ty} {imm : BitVec 8}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {c : List Instr} {clob : FlagMask}
    (hc : x64WideTernlogBinIns imm pas dsts = some (c, clob)) :
    ∃ (w : SlotWidth) (pa pb : PArg Reg64 RegMm CondCode t) (vd : RegMm),
      x64VecSlotWidth t = some w ∧ w ≠ .w64 ∧ pas = (pa, pb, ()) ∧ dsts = (.vec vd, ()) ∧
      x64EmitBinInPlaceIns w t vd pa pb (fun d s => x64TernlogI w d s s imm) = some c ∧
      clob = maskNone := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  delta x64WideTernlogBinIns at hc
  cases hw : x64VecSlotWidth t with
  | none => rw [hw] at hc; cases d <;> cases hc
  | some w =>
    rw [hw] at hc
    cases d with
    | gpr _ | flag _ => cases hc
    | vec vd =>
      by_cases hw64 : w = .w64
      · subst hw64; dsimp only at hc; cases hc
      have hb : (w == .w64) = false := by cases w <;> first | exact absurd rfl hw64 | rfl
      dsimp only at hc; rw [hb, ite_eq_right Bool.false_ne_true] at hc
      obtain ⟨c0, hc0, hmk⟩ := Option.map_eq_some_iff.mp hc; cases hmk
      exact ⟨w, pa, pb, vd, rfl, hw64, rfl, rfl, hc0, rfl⟩

private theorem x64Vop_wideBitwise_wp {h : Host} {k : Nat} {t : Ty} {imm : BitVec 8}
    {fv : ∀ {m : Nat}, BitVec m → BitVec m → BitVec m} {gb : Bool → Bool → Bool}
    (htern : ∀ {m : Nat} (x y : BitVec m), BitVec.ternaryLogic x y y imm = fv x y)
    (hbit : ∀ {n} (x y : BitVec n) i, i < n → (fv x y).getLsbD i = gb (x.getLsbD i) (y.getLsbD i))
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {c : List Instr} {clob : FlagMask} {va vb : Val t} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hnf : x64IsF64Vec t = false)
    (hc : x64WideTernlogBinIns imm pas dsts = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas (va, vb, ()))
    (hwp : P (lift2 fv gb t va vb, ())) : VopGoal h k dsts c clob P s post := by
  obtain ⟨w, pa, pb, vd, hw, hw64, rfl, rfl, hc0, rfl⟩ := x64WideTernlogBinIns_elim hc
  have ht : t.size = w.bits := (x64VecSlotWidth_bits_eq hw).symm
  have haw : (x64AwOf w).bits = w.bits := x64AwOf_bits_of_ne_w64 hw64
  have hvb := x64IsVecBits_of_slot_ne_w64 hw hw64 hnf
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  refine vecOpFallsTo_P (x64VecSlotWidth_le_512 hw) hwp ?_
  refine Program.wp.mono (x64EmitBinInPlace_wp w ht (upd := fun _ x y =>
      (BitVec.ternaryLogic (x.setWidth (x64AwOf w).bits) (y.setWidth (x64AwOf w).bits)
        (y.setWidth (x64AwOf w).bits) imm).setWidth 512)
      (res := fun x y => fv (x.cast ht.symm) (y.cast ht.symm))
      (fun _ x y => by
        rw [BitVec.setWidth_setWidth_of_le _ (ht ▸ w.bits_le_512),
          setWidth_ternaryLogic (ht ▸ x64W_bits_le_awBits w),
          BitVec.setWidth_setWidth_of_le _ (ht ▸ x64W_bits_le_awBits w),
          BitVec.setWidth_setWidth_of_le _ (ht ▸ x64W_bits_le_awBits w),
          htern, setWidth_of_eq ht.symm, setWidth_of_eq ht.symm])
      (fun dd src st => avx_fallsTo_frame
        (by rw [haw, BitVec.setWidth_eq, BitVec.setWidth_eq])
        (x64Vpternlogd_fallsTo w dd src src imm st))
      hc0 (hdV vd List.mem_cons_self) (fun vr h => hpaV vr (pargVecs_sub_2_1 pa pb vr h))
      (fun vr h => hpaV vr (pargVecs_sub_2_2 pa pb vr h)) hha hhb) fun s' hr => ?_
  have hval := hr.2; simp only [BitVec.cast_cast, BitVec.cast_eq] at hval
  exact ⟨hr.1, by rw [hval, toBits_lift2_bitwise fv gb hbit hvb]⟩

private theorem x64UniformShiftI32Ins_elim {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {mk : SlotWidth → Nat → RegMm → RegMm → Instr} {c : List Instr} {clob : FlagMask}
    (hc : x64UniformShiftI32Ins pas dsts mk = some (c, clob)) :
    ∃ pa cb vd w cnt, x64IsI32Vec t = true ∧ x64VecSlotWidth t = some w ∧ w ≠ .w64 ∧
      pas = (pa, .imm cb, ()) ∧ dsts = (.vec vd, ()) ∧ x64UniformI32Splat? t cb = some cnt ∧
      x64EmitUnaryIns w t vd pa (mk w cnt) = some c ∧ clob = maskNone := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  dsimp only [x64UniformShiftI32Ins] at hc
  cases hi32 : x64IsI32Vec t
  · rw [hi32] at hc; cases hc
  rw [hi32, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  cases hw : x64VecSlotWidth t with
  | none => rw [hw] at hc; dsimp only at hc; cases hc
  | some w =>
    rw [hw] at hc
    cases pb with
    | gpr _ | vec _ | flag _ => dsimp only at hc; cases hc
    | imm cb =>
      cases d with
      | gpr _ | flag _ => dsimp only at hc; cases hc
      | vec vd =>
        by_cases hw64 : w = .w64
        · subst hw64; dsimp only at hc; cases hc
        have hb : (w == .w64) = false := by cases w <;> first | exact absurd rfl hw64 | rfl
        dsimp only at hc; rw [hb, ite_eq_right Bool.false_ne_true] at hc
        cases hsp : x64UniformI32Splat? t cb with
        | none => rw [hsp] at hc; cases hc
        | some cnt =>
          rw [hsp] at hc
          obtain ⟨c0, hc0, hmk⟩ := Option.map_eq_some_iff.mp hc; cases hmk
          exact ⟨pa, cb, vd, w, cnt, rfl, rfl, hw64, rfl, rfl, hsp, hc0, rfl⟩

private theorem x64Vop_uniformShift_wp {h : Host} {k : Nat} {t : Ty}
    {mk : SlotWidth → Nat → RegMm → RegMm → Instr}
    {op : ∀ {m : Nat}, BitVec m → BitVec m → BitVec m} {gb : Bool → Bool → Bool}
    {f : Nat → BitVec 32 → BitVec 32}
    (hmop : ∀ (w : SlotWidth) (cnt : Nat) (d src : RegMm) (st : MachineData), w ≠ .w64 → cnt < 32 →
      Directive.FallsTo (.instr (mk w cnt d src)) st
        (fun st' => st' = { st with zmms := (st.zmms.set (x64AvxRegOf w d)
          (((st.zmms.get512 src).setWidth (x64AwOf w).bits).mapLanes (simdW := x64AwOf w) .W32
            (f cnt))) }))
    (hstep : ∀ {cnt : Nat} (x y : BitVec 32), y.toNat % 32 = cnt → op x y = f cnt x)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {c : List Instr} {clob : FlagMask} {va vb : Val t} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64UniformShiftI32Ins pas dsts mk = some (c, clob))
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas (va, vb, ()))
    (hwp : t.hasFloat = false → P (lift2 op gb t va vb, ())) :
    VopGoal h k dsts c clob P s post := by
  obtain ⟨pa, cb, vd, w, cnt, hi32, hw, hw64, rfl, rfl, hsp, hc0, rfl⟩ :=
    x64UniformShiftI32Ins_elim hc
  have ht : t.size = w.bits := (x64VecSlotWidth_bits_eq hw).symm
  have haw : (x64AwOf w).bits = w.bits := x64AwOf_bits_of_ne_w64 hw64
  have htaw : t.size = (x64AwOf w).bits := ht.trans haw.symm
  have hcnt : cnt < 32 := x64UniformI32Splat?_lt32 hi32 hsp
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have hcb : cb = vb := hhb; subst hcb
  refine vecOpFallsTo_P (x64VecSlotWidth_le_512 hw) (hwp (x64IsI32Vec_not_hasFloat hi32)) ?_
  refine Program.wp.mono (x64EmitUnary_wp w ht (upd := fun _ x =>
      ((x.setWidth (x64AwOf w).bits).mapLanes (simdW := x64AwOf w) .W32 (f cnt)).setWidth 512)
      (res := fun x =>
        ((x.cast haw.symm).mapLanes (simdW := x64AwOf w) .W32 (f cnt)).cast htaw.symm)
      (fun _ x => by
        have hsw : x.setWidth (x64AwOf w).bits = x.cast haw.symm := setWidth_of_eq haw.symm x
        rw [BitVec.setWidth_setWidth_of_le _ (ht ▸ w.bits_le_512),
          setWidth_of_eq htaw.symm, hsw])
      (fun dd src st => avx_fallsTo_frame
        (by rw [BitVec.setWidth_setWidth_of_le _ (Nat.le_of_eq haw)])
        (hmop w cnt dd src st hw64 hcnt))
      hc0 (hdV vd List.mem_cons_self) hha) fun s' hr => ?_
  have hval := hr.2
  refine ⟨hr.1, ?_⟩
  rw [hval, BitVec.cast_cast, ← toBits_lift2_splat32 op f cnt hstep hi32 htaw gb va cb hsp,
    BitVec.cast_cast, BitVec.cast_eq]

private theorem x64Vop_bin128_wp {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {emit : RegMm → RegMm → Instr} {f : BitVec 128 → BitVec 128 → BitVec 128}
    {fN : ∀ {n : Nat}, BitVec n → BitVec n → BitVec n}
    (hemit : ∀ d src st, Directive.FallsTo (.instr (emit d src)) st
      (fun st' => st' = { st with zmms := (st.zmms.setLegacy (.xmm d)
        (f ((st.zmms.get512 d).setWidth 128) ((st.zmms.get512 src).setWidth 128))) }))
    (hcast : ∀ {p : Nat} (heq : p = 128) (a b : BitVec p),
      f (a.cast heq) (b.cast heq) = (fN a b).cast heq)
    {c : List Instr} {clob : FlagMask} {va vb : Val t} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64BinInPlace128Ins (x64Is128Vec t) pas dsts emit = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas (va, vb, ()))
    (hwp : P (if simd128Ok t then ofBits t (fN (toBits t va) (toBits t vb)) else va, ())) :
    VopGoal h k dsts c clob P s post := by
  obtain ⟨vd, ht, _, rfl, rfl, hwp0⟩ := x64BinInPlace128_wp (ok := x64Is128Vec t)
    (fun h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2) hemit hc hpaV hdV hhold
  have hok128 : simd128Ok t = true := by dsimp only [simd128Ok]; rw [ht]; rfl
  rw [ite_eq_left hok128] at hwp
  refine vecOpFallsTo_P (ht ▸ by decide : t.size ≤ 512) hwp (Program.wp.mono hwp0 fun s' hr =>
    ⟨hr.1, by rw [hr.2, hcast ht, BitVec.cast_cast, BitVec.cast_eq]
              exact (toBits_ofBits t _).symm⟩)

private theorem liftFloatRel2_v4f64 {mop : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat}
    {sem : BitVec 64 → BitVec 64 → BitVec 64}
    (hlane : ∀ x y k, floatResultWp .d (mop .binary64 (unpackFloat .d x) (unpackFloat .d y)) k →
      k (sem x y))
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) {P : Tup Val [Ty.vec 2 f64] → Prop}
    (hwp : liftFloatRel2 mop (Ty.vec 2 f64)
      ((a0, a1), (a2, a3)) ((b0, b1), (b2, b3)) (fun r => P (r, ()))) :
    P (((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)), ()) := by
  dsimp only [liftFloatRel2] at hwp
  exact hlane a3 b3 _ (hlane a2 b2 _ (hlane a1 b1 _ (hlane a0 b0 _ hwp)))
private theorem liftFloatRel2_v8f64 {mop : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat}
    {sem : BitVec 64 → BitVec 64 → BitVec 64}
    (hlane : ∀ x y k, floatResultWp .d (mop .binary64 (unpackFloat .d x) (unpackFloat .d y)) k →
      k (sem x y))
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64)
    {P : Tup Val [Ty.vec 3 f64] → Prop}
    (hwp : liftFloatRel2 mop (Ty.vec 3 f64)
      (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7)))
      (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7))) (fun r => P (r, ()))) :
    P ((((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)),
        ((sem a4 b4, sem a5 b5), (sem a6 b6, sem a7 b7))), ()) := by
  dsimp only [liftFloatRel2] at hwp
  exact hlane a7 b7 _ (hlane a6 b6 _ (hlane a5 b5 _ (hlane a4 b4 _
    (hlane a3 b3 _ (hlane a2 b2 _ (hlane a1 b1 _ (hlane a0 b0 _ hwp)))))))

private theorem x64Vop_v4f64_arith_spec {h : Host} {k : Nat}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {vd : RegMm}
    {ci : List Instr} {clob : FlagMask} {va vb : Val (Ty.vec 2 f64)}
    {P : Tup Val [Ty.vec 2 f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (emit : RegMm → RegMm → RegMm → Instr) (f64op : Float → Float → Float)
    (mop : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (hlane : ∀ x y k, floatResultWp .d (mop .binary64 (unpackFloat .d x) (unpackFloat .d y)) k →
      k (sseBinOp64 f64op x y))
    (hstep : ∀ (d s1 s2 : RegMm) (st : MachineData),
      Directive.FallsTo (.instr (emit d s1 s2)) st
        (fun st' => st' = { st with zmms := (st.zmms.set (.ymm d)
          (BitVec.packedBinOp (simdW := .W256) .W64 (sseBinOp64 f64op)
            ((st.zmms.get512 s1).setWidth 256) ((st.zmms.get512 s2).setWidth 256))) }))
    (hc : x64EmitV4F64BinIns vd pa pb emit = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64, Ty.vec 2 f64])
      (pa, pb, ()) (va, vb, ()))
    (hwp : liftFloatRel2 mop (Ty.vec 2 f64) va vb (fun r => P (r, ()))) :
    VopGoal h k (.vec vd, ()) ci clob P s post := by
  rcases va with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; rcases vb with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  exact x64EmitV4F64Bin_spec emit (sseBinOp64 f64op) hstep
    (liftFloatRel2_v4f64 hlane a0 a1 a2 a3 b0 b1 b2 b3 hwp) hc hpaV hhold

private theorem x64Vop_v8f64_arith_spec {h : Host} {k : Nat}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {vd : RegMm}
    {ci : List Instr} {clob : FlagMask} {va vb : Val (Ty.vec 3 f64)}
    {P : Tup Val [Ty.vec 3 f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (emit : RegMm → RegMm → RegMm → Instr) (f64op : Float → Float → Float)
    (mop : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (hlane : ∀ x y k, floatResultWp .d (mop .binary64 (unpackFloat .d x) (unpackFloat .d y)) k →
      k (sseBinOp64 f64op x y))
    (hstep : ∀ (d s1 s2 : RegMm) (st : MachineData),
      Directive.FallsTo (.instr (emit d s1 s2)) st
        (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
          (BitVec.packedBinOp (simdW := .W512) .W64 (sseBinOp64 f64op)
            (st.zmms.get512 s1) (st.zmms.get512 s2))) }))
    (hc : x64EmitV8F64BinIns vd pa pb emit = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64, Ty.vec 3 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64, Ty.vec 3 f64])
      (pa, pb, ()) (va, vb, ()))
    (hwp : liftFloatRel2 mop (Ty.vec 3 f64) va vb (fun r => P (r, ()))) :
    VopGoal h k (.vec vd, ()) ci clob P s post := by
  rcases va with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases vb with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  exact x64EmitV8F64Bin_spec emit (sseBinOp64 f64op) hstep
    (liftFloatRel2_v8f64 hlane a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 hwp) hc hpaV hhold

private theorem x64Vop_fbin_dispatch {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {va vb : Val t} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (emitS : RegMm → RegMm → RegMm → Instr)
    (emitV4 emitV8 : RegMm → RegMm → RegMm → Instr)
    (fallback : Ty → Option (List Instr × FlagMask))
    (f64op : Float → Float → Float)
    (mop : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (hlane : ∀ x y k, floatResultWp .d (mop .binary64 (unpackFloat .d x) (unpackFloat .d y)) k →
      k (sseBinOp64 f64op x y))
    (hfb : fallback t = some (ci, clob) → VopGoal h k dsts ci clob P s post)
    (hsSpec : ∀ {pa pb : PArg Reg64 RegMm CondCode f64} {vd : RegMm}
      {va' vb' : BitVec 64} {P' : Tup Val [f64] → Prop},
      x64EmitF64BinIns vd pa pb emitS = some (ci, clob) →
      (∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch) →
      vd ∉ x64VecScratch →
      TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va', vb', ()) →
      liftFloatRel2 mop f64 va' vb' (fun r => P' (r, ())) →
      VopGoal h k (.vec vd, ()) ci clob P' s post)
    (hv4Step : ∀ d s1 s2 st, Directive.FallsTo (.instr (emitV4 d s1 s2)) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.ymm d)
        (BitVec.packedBinOp (simdW := .W256) .W64 (sseBinOp64 f64op)
          ((st.zmms.get512 s1).setWidth 256) ((st.zmms.get512 s2).setWidth 256))) }))
    (hv8Step : ∀ d s1 s2 st, Directive.FallsTo (.instr (emitV8 d s1 s2)) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
        (BitVec.packedBinOp (simdW := .W512) .W64 (sseBinOp64 f64op)
          (st.zmms.get512 s1) (st.zmms.get512 s2))) }))
    (hc : (match t, f64VecShape? t, pas, dsts with
      | _, some .scalar, (pa, pb, ()), (.vec vd, ()) => x64EmitF64BinIns vd pa pb emitS
      | _, some .v4, (pa, pb, ()), (.vec vd, ()) => x64EmitV4F64BinIns vd pa pb emitV4
      | _, some .v8, (pa, pb, ()), (.vec vd, ()) => x64EmitV8F64BinIns vd pa pb emitV8
      | t', _, _, _ => fallback t') = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas (va, vb, ()))
    (hwp : liftFloatRel2 mop t va vb (fun r => P (r, ()))) :
    VopGoal h k dsts ci clob P s post := by
  cases hsh : f64VecShape? t with
  | none => rw [hsh] at hc; exact hfb hc
  | some sh =>
    rw [hsh] at hc
    cases sh with
    | v2 => exact hfb hc
    | scalar =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | vec vd => exact hsSpec hc hpaV (hdV vd List.mem_cons_self) hhold hwp
      | gpr _ => exact hfb hc
    | v4 =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | vec vd => exact x64Vop_v4f64_arith_spec emitV4 f64op mop hlane hv4Step hc hpaV hhold hwp
      | gpr _ => exact hfb hc
    | v8 =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | vec vd => exact x64Vop_v8f64_arith_spec emitV8 f64op mop hlane hv8Step hc hpaV hhold hwp
      | gpr _ => exact hfb hc

private theorem x64Vop_fadd_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.fadd t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.fadd t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩; delta x64VopIns at hc; dsimp only at hc
  refine x64Vop_fbin_dispatch
    (fun d s1 s2 => x64Avx128I (.vaddsd (.xmm d) (.xmm s1) (.avx (.xmm s2))))
    (fun d s1 s2 => x64AvxI .w256 (.vaddpd (.ymm d) (.ymm s1) (.avx (.ymm s2))))
    (fun d s1 s2 => x64AvxI .w512 (.vaddpd (.zmm d) (.zmm s1) (.avx (.zmm s2))))
    (fun t' => x64BinInPlace128Ins (x64IsF32Vec t' && t'.size == 128) pas dsts
      fun dd s => x64Avx128I (.addps (.avx (.xmm dd)) (.avx (.xmm s))))
    (· + ·) Float.Model.UnpackedFloat.add sseBinOp64_add_wp
    (fun hfb => x64FloatBin128_wp (· + ·) Float.Model.UnpackedFloat.add sseBinOp_add_wp
      x64Addps_fallsTo hfb hpaV hdV hhold hwp)
    (fun hc' hpaV' hvd' hh' hw' => x64EmitF64Add_spec hc' hpaV' hvd' hh' hw')
    (fun _ _ _ _ _ _ _ _ _ hk => by
      simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]; exact hk _ rfl)
    (fun _ _ _ _ _ _ _ _ _ hk => by
      simp only [t_step_simp]; dsimp only [AvxOperation.interp, AvxRegOrMem.interp,
        MachineData.setAvxReg]; rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
      dsimp only [AvxReg.base, AvxWidth.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact hk _ rfl) hc hpaV hdV hhold hwp
private theorem x64Vop_fsub_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.fsub t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.fsub t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩; delta x64VopIns at hc; dsimp only at hc
  refine x64Vop_fbin_dispatch
    (fun d s1 s2 => x64Avx128I (.vsubsd (.xmm d) (.xmm s1) (.avx (.xmm s2))))
    (fun d s1 s2 => x64AvxI .w256 (.vsubpd (.ymm d) (.ymm s1) (.avx (.ymm s2))))
    (fun d s1 s2 => x64AvxI .w512 (.vsubpd (.zmm d) (.zmm s1) (.avx (.zmm s2))))
    (fun t' => x64BinInPlace128Ins (x64IsF32Vec t' && t'.size == 128) pas dsts
      fun dd s => x64Avx128I (.subps (.avx (.xmm dd)) (.avx (.xmm s))))
    (· - ·) Float.Model.UnpackedFloat.sub sseBinOp64_sub_wp
    (fun hfb => x64FloatBin128_wp (· - ·) Float.Model.UnpackedFloat.sub sseBinOp_sub_wp
      x64Subps_fallsTo hfb hpaV hdV hhold hwp)
    (fun hc' hpaV' hvd' hh' hw' => x64EmitF64Sub_spec hc' hpaV' hvd' hh' hw')
    (fun _ _ _ _ _ _ _ _ _ hk => by
      simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]; exact hk _ rfl)
    (fun _ _ _ _ _ _ _ _ _ hk => by
      simp only [t_step_simp]; dsimp only [AvxOperation.interp, AvxRegOrMem.interp,
        MachineData.setAvxReg]; rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
      dsimp only [AvxReg.base, AvxWidth.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact hk _ rfl) hc hpaV hdV hhold hwp
private theorem x64Vop_fmul_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.fmul t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.fmul t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩; delta x64VopIns at hc; dsimp only at hc
  refine x64Vop_fbin_dispatch
    (fun d s1 s2 => x64Avx128I (.vmulsd (.xmm d) (.xmm s1) (.avx (.xmm s2))))
    (fun d s1 s2 => x64AvxI .w256 (.vmulpd (.ymm d) (.ymm s1) (.avx (.ymm s2))))
    (fun d s1 s2 => x64AvxI .w512 (.vmulpd (.zmm d) (.zmm s1) (.avx (.zmm s2))))
    (fun _ => none) (· * ·) Float.Model.UnpackedFloat.mul sseBinOp64_mul_wp
    (fun hfb => opt_none_elim hfb)
    (fun hc' hpaV' hvd' hh' hw' => x64EmitF64Mul_spec hc' hpaV' hvd' hh' hw')
    (fun _ _ _ _ _ _ _ _ _ hk => by
      simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]; exact hk _ rfl)
    (fun _ _ _ _ _ _ _ _ _ hk => by
      simp only [t_step_simp]; dsimp only [AvxOperation.interp, AvxRegOrMem.interp,
        MachineData.setAvxReg]; rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
      dsimp only [AvxReg.base, AvxWidth.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact hk _ rfl) hc hpaV hdV hhold hwp

private theorem x64Vop_mkpair_spec {h : Host} {k : Nat} {a b : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [a, b]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [.pair a b]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [a, b]} {P : Tup Val [.pair a b] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.mkpair a b) pas dsts = some (ci, clob))
    (hpaG : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.mkpair a b).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩; obtain ⟨vd, rfl⟩ := x64EmitMkpair_dstVec hc
  by_cases hf0 : a = .float .d ∧ b = .float .d
  · rcases hf0 with ⟨rfl, rfl⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩
    exact x64EmitMkpairF64_spec hc hpaV hhold hwp
  · by_cases hf1 : a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64
    · rcases hf1 with ⟨rfl, rfl⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩
      rcases va with ⟨a0, a1⟩; rcases vb with ⟨b0, b1⟩
      exact x64EmitMkpairV2F64_spec hc (hdV vd List.mem_cons_self) hpaV hhold hwp
    · by_cases hf2 : a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64
      · rcases hf2 with ⟨rfl, rfl⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩
        exact x64EmitMkpairV4F64_spec hc hpaV hhold hwp
      · exact x64EmitMkpair_spec hf0 hf1 hf2 hc hpaG hpaV hdV hhold hwp
private theorem unpair_dst_vec_of_ne32 {a b : Ty} (ha : a ≠ .bits 32)
    {pa : PArg Reg64 RegMm CondCode (.pair a b)}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [a, b]} {ci : List Instr} {clob : FlagMask}
    (hc : x64EmitUnpairIns (pa, ()) dsts = some (ci, clob)) :
    ∃ v0 v1, dsts = (.vec v0, .vec v1, ()) := by
  rcases dsts with ⟨d0, d1, ⟨⟩⟩
  rcases x64EmitUnpair_dst_cases hc with ⟨h, _⟩ | ⟨v0, v1, rfl, rfl⟩
  · exact absurd h ha
  · exact ⟨v0, v1, rfl⟩
private theorem x64Vop_unpair_spec {h : Host} {k : Nat} {a b : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [.pair a b]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [a, b]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [.pair a b]} {P : Tup Val [a, b] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.unpair a b) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdG : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.unpair a b).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨v, ⟨⟩⟩; delta x64VopIns at hc; dsimp only at hc
  by_cases hf0 : a = .float .d ∧ b = .float .d
  · rcases hf0 with ⟨rfl, rfl⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases v with ⟨a0, a1⟩
    obtain ⟨v0, v1, rfl⟩ := unpair_dst_vec_of_ne32 (by decide) hc
    exact x64EmitUnpairF64_spec hc hdV hpaV hhold hwp
  · by_cases hf1 : a = Ty.vec 1 f64 ∧ b = Ty.vec 1 f64
    · rcases hf1 with ⟨rfl, rfl⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases v with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
      obtain ⟨v0, v1, rfl⟩ := unpair_dst_vec_of_ne32 (by decide) hc
      exact x64EmitUnpairV2F64_spec hc hdV hpaV hhold hwp
    · by_cases hf2 : a = Ty.vec 2 f64 ∧ b = Ty.vec 2 f64
      · rcases hf2 with ⟨rfl, rfl⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases v with ⟨va0, va1⟩
        obtain ⟨v0, v1, rfl⟩ := unpair_dst_vec_of_ne32 (by decide) hc
        exact x64EmitUnpairV4F64_spec hc hdV hpaV hhold hwp
      · exact x64EmitUnpair_spec hf0 hf1 hf2 hc hpaV hdG hdV hhold hwp
private def x64EmitFnegAbsIns {t : Ty} (isAbs : Bool)
    (pas : Tup (PArg Reg64 RegMm CondCode) [t])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [t]) : Option (List Instr × FlagMask) :=
  match f64VecShape? t, pas, dsts with
  | some .scalar, (pa, ()), (.vec vd, ()) => x64EmitF64BitUnaryIns vd pa isAbs
  | some .v4, (pa, ()), (.vec vd, ()) => x64EmitV4F64BitUnaryIns vd pa isAbs
  | some .v8, (pa, ()), (.vec vd, ()) => x64EmitV8F64BitUnaryIns vd pa isAbs
  | _, _, _ => none

private theorem x64Vop_fnegAbs_spec {h : Host} {k : Nat} {t : Ty} (isAbs : Bool)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitFnegAbsIns isAbs pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (if isAbs then OpCode.fabs t else OpCode.fneg t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, ⟨⟩⟩; delta x64EmitFnegAbsIns at hc
  cases hsh : f64VecShape? t with
  | none => rw [hsh] at hc; cases hc
  | some sh =>
    rw [hsh] at hc
    cases sh with
    | v2 => cases hc
    | scalar =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | gpr _ => cases hc
      | vec vd =>
        exact x64EmitF64BitUnary_spec (isAbs := isAbs) hc hpaV hhold
          (by cases isAbs <;> exact hwp)
    | v4 =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | gpr _ => cases hc
      | vec vd =>
        exact x64EmitV4F64BitUnary_spec (isAbs := isAbs) hc hpaV hhold
          (by cases isAbs <;> exact hwp)
    | v8 =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | gpr _ => cases hc
      | vec vd =>
        exact x64EmitV8F64BitUnary_spec (isAbs := isAbs) hc hpaV hhold
          (by cases isAbs <;> exact hwp)

private theorem x64Vop_bitcast_spec {h : Host} {k : Nat} {t u : Ty} (hsz : t.size = u.size)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [u]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t]} {P : Tup Val [u] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BitcastIns t u pas dsts = some (ci, clob))
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.bitcast t u hsz).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
  by_cases hf : t = .float .d ∧ u = .bits 64
  · rcases hf with ⟨rfl, rfl⟩
    cases d with
    | vec _ => cases hc
    | gpr rd =>
      change (x64LoadF64ToGprIns rd pa).map (·, maskNone) = some (ci, clob) at hc
      obtain ⟨la, hla, hmk⟩ := Option.map_eq_some_iff.mp hc; cases hmk
      exact x64EmitF64BitcastToI64_spec hla hhold hwp
  · by_cases hb : t = .bits 64 ∧ u = .float .d
    · rcases hb with ⟨rfl, rfl⟩
      cases d with
      | gpr _ => cases pa <;> cases hc
      | vec vd => cases pa with
        | gpr rs => exact x64EmitI64BitcastToF64_spec (pa := .gpr rs) hc hhold hwp
        | imm c0 => exact x64EmitI64BitcastToF64_spec (pa := .imm c0) hc hhold hwp
        | vec _ => cases hc
    · rw [x64EmitF64Bitcast_none_of_ne pa d hf hb] at hc; cases hc
private theorem x64Vop_copy_elim {t : Ty} {pa : PArg Reg64 RegMm CondCode t}
    {d : PDst Reg64 RegMm CondCode t} {ci : List Instr} {clob : FlagMask}
    (hc : x64VopIns (.copy t) (pa, ()) (d, ()) = some (ci, clob)) :
    ∃ w vd, x64VecSlotWidth t = some w ∧ d = .vec vd ∧ clob = maskNone ∧
      ((∃ vs, pa = .vec vs ∧ ci = x64VmovIns w vd vs) ∨
       (∃ ca, pa = .imm ca ∧ x64VmoviIns w vd ((toBits t ca).setWidth 512) = some ci)) := by
  delta x64VopIns at hc; dsimp only at hc
  cases hw : x64VecSlotWidth t with
  | none => rw [hw] at hc; dsimp only at hc; cases hc
  | some w =>
    rw [hw] at hc
    cases d with
    | gpr _ | flag _ => dsimp only at hc; cases hc
    | vec vd => cases pa with
      | gpr _ | flag _ => cases hc
      | vec vs => cases hc; exact ⟨w, vd, rfl, rfl, rfl, Or.inl ⟨vs, rfl, rfl⟩⟩
      | imm ca =>
        obtain ⟨p, hv, hmk⟩ := Option.map_eq_some_iff.mp hc; cases hmk
        exact ⟨w, vd, rfl, rfl, rfl, Or.inr ⟨ca, rfl, hv⟩⟩
private theorem x64Vop_copy_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.copy t) pas dsts = some (ci, clob))
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : P vs) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, ⟨⟩⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  obtain ⟨w, vd, hw, rfl, rfl, hcase⟩ := x64Vop_copy_elim hc
  have ht := x64VecSlotWidth_bits_eq hw
  have hle := x64VecSlotWidth_le_512 hw
  have hvd : vd ∉ x64VecScratch := hdV vd List.mem_cons_self
  have h14d : (.mm14 : RegMm) ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
  rcases hhold with _ | ⟨hha, _⟩
  rcases hcase with ⟨vs, rfl, rfl⟩ | ⟨ca, rfl, hv⟩
  · refine vecOpFallsTo_P hle hwp
      (Program.wp.mono (x64Vmov_step w vd vs vd List.mem_cons_self s) fun s' hr => ?_)
    have h1 := congrArg (BitVec.setWidth t.size) hr.2.2
    rw [BitVec.setWidth_setWidth_of_le _ (ht ▸ Nat.le_refl _),
      BitVec.setWidth_setWidth_of_le _ (ht ▸ Nat.le_refl _)] at h1
    exact ⟨hr.1, h1.trans hha.2⟩
  · rcases hha with rfl
    refine vecOpFallsTo_P hle hwp (Program.wp.mono (x64Vmovi_step .mm14 w vd vd List.mem_cons_self
      (mem_vd_x64VecScratch_14 vd) h14d _ hv s) fun s' hr => ?_)
    have h1 := congrArg (BitVec.setWidth t.size) hr.2.2
    rw [BitVec.setWidth_setWidth_of_le (s'.zmms.get512 vd) (ht ▸ Nat.le_refl _),
      BitVec.setWidth_setWidth_of_le (BitVec.setWidth 512 (toBits t ca)) (ht ▸ Nat.le_refl _),
      BitVec.setWidth_setWidth_of_le _ hle, BitVec.setWidth_eq] at h1
    exact ⟨hr.1, h1⟩

private theorem x64Vop_add_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.add t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.add t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩
  delta x64VopIns at hc; dsimp only at hc
  cases hi32 : x64IsI32Vec t
  · rw [hi32] at hc; cases hc
  rw [hi32, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  obtain ⟨w, vd, c0, hw, hw64, rfl, hc0, rfl, rfl⟩ := withWide_elim dsts hc
  have ht : t.size = w.bits := (x64VecSlotWidth_bits_eq hw).symm
  rw [OpCode.wp_add] at hwp; rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  refine vecOpFallsTo_P (x64VecSlotWidth_le_512 hw) hwp ?_
  refine Program.wp.mono (x64EmitVpaddd_wp w hw64 ht hc0 (hdV vd List.mem_cons_self)
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr))
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hha hhb) fun s' hr =>
    ⟨hr.1, by
      have htaw : t.size = (x64AwOf w).bits := ht.trans (x64AwOf_bits_of_ne_w64 hw64).symm
      rw [hr.2, ← toBits_lift2_add hi32 htaw, BitVec.cast_cast, BitVec.cast_eq]⟩

private theorem x64Vop_not_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.not t) pas dsts = some (ci, clob))
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.not t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, ⟨⟩⟩; rcases pas with ⟨pa, ⟨⟩⟩
  delta x64VopIns at hc; dsimp only at hc
  cases hnf : x64IsF64Vec t
  · rw [hnf, ite_eq_right Bool.false_ne_true] at hc
    obtain ⟨w, vd, c0, hw, hw64, rfl, hc0, rfl, rfl⟩ := withWide_elim dsts hc
    have ht : t.size = w.bits := (x64VecSlotWidth_bits_eq hw).symm
    have haw : (x64AwOf w).bits = w.bits := x64AwOf_bits_of_ne_w64 hw64
    have hvb := x64IsVecBits_of_slot_ne_w64 hw hw64 hnf
    rcases hhold with _ | ⟨hha, _⟩
    refine vecOpFallsTo_P (x64VecSlotWidth_le_512 hw) hwp ?_
    refine Program.wp.mono (x64EmitUnary_wp w ht (upd := fun old x =>
        (BitVec.ternaryLogic (old.setWidth (x64AwOf w).bits) (x.setWidth (x64AwOf w).bits)
          (x.setWidth (x64AwOf w).bits) 0x33#8).setWidth 512)
        (res := fun x => ~~~(x.cast ht.symm))
        (fun old x => by
          rw [BitVec.setWidth_setWidth_of_le _ (ht ▸ w.bits_le_512), haw,
            setWidth_ternaryLogic (ht ▸ Nat.le_refl _),
            BitVec.setWidth_setWidth_of_le _ (ht ▸ Nat.le_refl _),
            BitVec.setWidth_setWidth_of_le _ (ht ▸ Nat.le_refl _),
            ternaryLogic_0x33, setWidth_of_eq ht.symm])
        (fun dd src st => avx_fallsTo_frame (by rw [haw, BitVec.setWidth_eq])
          (x64Vpternlogd_fallsTo w dd src src 0x33#8 st))
        hc0 (hdV vd List.mem_cons_self) hha) fun s' hr =>
      ⟨hr.1, by rw [hr.2, BitVec.cast_cast, BitVec.cast_eq, toBits_lift1_not hvb]⟩
  · rw [hnf, ite_eq_left rfl] at hc; cases hc

private theorem x64Vop_ternlog_spec {h : Host} {k : Nat} {t : Ty} {imm : BitVec 8}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.ternlog t imm) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.ternlog t imm).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, vb, vc, ⟨⟩⟩; rcases pas with ⟨pa, pb, pc, ⟨⟩⟩
  delta x64VopIns at hc; dsimp only at hc
  cases hnf : x64IsF64Vec t
  · rw [hnf, ite_eq_right Bool.false_ne_true] at hc
    obtain ⟨w, vd, c0, hw, hw64, rfl, hc0, rfl, rfl⟩ := withWide_elim dsts hc
    have ht : t.size = w.bits := (x64VecSlotWidth_bits_eq hw).symm
    have hvb := x64IsVecBits_of_slot_ne_w64 hw hw64 hnf
    rcases hhold with _ | ⟨hha, _ | ⟨hhb, _ | ⟨hhc, _⟩⟩⟩
    refine vecOpFallsTo_P (x64VecSlotWidth_le_512 hw) hwp ?_
    refine Program.wp.mono (x64EmitTernlog_wp w ht hc0 (hdV vd List.mem_cons_self)
      (fun vr hr => hpaV vr (pargVecs_sub_3_1 pa pb pc vr hr))
      (fun vr hr => hpaV vr (pargVecs_sub_3_2 pa pb pc vr hr))
      (fun vr hr => hpaV vr (pargVecs_sub_3_3 pa pb pc vr hr)) hha hhb hhc) fun s' hr =>
      ⟨hr.1, by rw [hr.2, toBits_lift3_ternlog hvb]⟩
  · rw [hnf, ite_eq_left rfl] at hc; cases hc

private theorem x64Vop_shufd_spec {h : Host} {k : Nat} {t : Ty} {imm : BitVec 8}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.shufd t imm) pas dsts = some (ci, clob))
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.shufd t imm).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  rcases vs with ⟨va, ⟨⟩⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
  delta x64VopIns at hc; dsimp only at hc
  cases h128 : x64Is128Vec t
  · rw [h128] at hc; cases hc
  rw [h128, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
  cases d with
  | gpr _ | flag _ => cases hc
  | vec vd =>
    obtain ⟨c0, hc0, hmk⟩ := Option.map_eq_some_iff.mp hc; cases hmk
    have ht : t.size = 128 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h128).2
    have hok128 : simd128Ok t = true := by dsimp only [simd128Ok]; rw [ht]; rfl
    dsimp only [OpCode.wp] at hwp; rw [ite_eq_left hok128] at hwp
    rcases hhold with _ | ⟨hha, _⟩
    refine vecOpFallsTo_P (ht ▸ by decide : t.size ≤ 512) hwp ?_
    refine Program.wp.mono (x64EmitUnary_wp .w128 ht
      (upd := fun old x => old.replaceLow (x.shuffleDwords imm))
      (res := fun x => (x.shuffleDwords imm).cast ht.symm)
      (fun old x => by
        rw [← BitVec.setWidth_setWidth_of_le (old.replaceLow (x.shuffleDwords imm))
            (Nat.le_of_eq ht), setWidth_replaceLow (by decide), setWidth_of_eq ht.symm])
      (fun dd src st => xmm_fallsTo_frame (x64Pshufd_fallsTo dd src imm st))
      hc0 (hdV vd List.mem_cons_self) hha) fun s' hr =>
      ⟨hr.1, by rw [hr.2, shuffleDwords_cast, BitVec.cast_cast, BitVec.cast_eq]
                exact (toBits_ofBits t _).symm⟩

private theorem x64Vop_ffma_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.ffma t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.ffma t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  delta x64VopIns at hc; dsimp only at hc
  cases hsh : f64VecShape? t with
  | none => rw [hsh] at hc; cases hc
  | some sh =>
    rw [hsh] at hc
    cases sh with
    | v2 => cases hc
    | scalar =>
      rcases vs with ⟨va, vb, vc, ⟨⟩⟩; rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | vec vd => exact x64EmitF64Fma_spec hc hpaV (hdV vd List.mem_cons_self) hhold hwp
      | gpr _ => cases hc
    | v4 =>
      rcases vs with ⟨va, vb, vc, ⟨⟩⟩; rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | vec vd => exact x64EmitV4F64Fma_spec hc (hdV vd List.mem_cons_self) hpaV hhold hwp
      | gpr _ => cases hc
    | v8 =>
      rcases vs with ⟨va, vb, vc, ⟨⟩⟩; rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      cases d with
      | vec vd => exact x64EmitV8F64Fma_spec hc (hdV vd List.mem_cons_self) hpaV hhold hwp
      | gpr _ => cases hc

private theorem x64Vop_bitBin_spec {h : Host} {k : Nat} {t : Ty} (isAnd : Bool)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (if x64IsF64Vec t then x64EmitF64VecBitBinIns isAnd pas dsts
      else x64WideTernlogBinIns (if isAnd then 0xC0#8 else 0x3C#8) pas dsts) = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : if isAnd then (OpCode.and t).wp vs P else (OpCode.xor t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  cases hnf : x64IsF64Vec t
  · rw [hnf, ite_eq_right Bool.false_ne_true] at hc
    rcases vs with ⟨va, vb, ⟨⟩⟩
    cases isAnd
    · exact x64Vop_wideBitwise_wp ternaryLogic_0x3C (fun _ _ _ _ => BitVec.getLsbD_xor)
        hnf hc hpaV hdV hhold hwp
    · exact x64Vop_wideBitwise_wp ternaryLogic_0xC0 (fun _ _ _ _ => BitVec.getLsbD_and)
        hnf hc hpaV hdV hhold hwp
  · rw [hnf, ite_eq_left rfl] at hc
    exact x64EmitF64VecBitBin512_spec isAnd hc hdV hpaV hhold hwp

private theorem x64Vop_or_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.or t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.or t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  delta x64VopIns at hc; dsimp only at hc
  cases hnf : x64IsF64Vec t
  · rw [hnf, ite_eq_right Bool.false_ne_true] at hc; rcases vs with ⟨va, vb, ⟨⟩⟩
    exact x64Vop_wideBitwise_wp ternaryLogic_0xFC (fun _ _ _ _ => BitVec.getLsbD_or)
      hnf hc hpaV hdV hhold hwp
  · rw [hnf, ite_eq_left rfl] at hc; cases hc
private theorem x64Vop_fdiv_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.fdiv t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.fdiv t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  cases t with
  | float f => cases f with
    | d => rcases vs with ⟨va, vb, ⟨⟩⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
           cases d with
           | vec vd => exact x64EmitF64Div_spec hc hpaV (hdV vd List.mem_cons_self) hhold hwp
           | gpr _ => cases hc
    | _ => cases hc
  | _ => cases hc
private theorem x64Vop_fsqrt_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.fsqrt t) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.fsqrt t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  cases t with
  | float f => cases f with
    | d => rcases vs with ⟨va, ⟨⟩⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
           cases d with
           | vec vd =>
             delta x64VopIns at hc; dsimp only at hc
             obtain ⟨⟨la, ra⟩, hla, hc⟩ := Option.bind_eq_some_iff.mp hc; cases hc
             exact x64EmitF64Sqrt_spec hla hpaV hhold hwp
           | gpr _ => cases hc
    | _ => cases hc
  | _ => cases hc
private theorem x64Vop_fcmp_spec {h : Host} {k : Nat} {o : FCmpOp} {t m : Ty} {hm : m = t.mask}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [m]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [t, t]} {P : Tup Val [m] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.fcmp o t m hm) pas dsts = some (ci, clob))
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.fcmp o t m hm).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  cases t with
  | float f => cases f with
    | d => subst hm; rcases vs with ⟨va, vb, ⟨⟩⟩; rcases pas with ⟨pa, pb, ⟨⟩⟩
           rcases dsts with ⟨pd, ⟨⟩⟩; exact x64EmitF64Cmp_spec o hc hpaV hhold hwp
    | _ => cases hc
  | _ => cases hc
private theorem x64Vop_select_spec {h : Host} {k : Nat} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [.bool, t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [.bool, t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns (.select t) pas dsts = some (ci, clob))
    (hpaG : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.select t).wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  cases t with
  | float f => cases f with
    | d => rcases vs with ⟨vc, va, vb, ⟨⟩⟩; rcases pas with ⟨pc, pa, pb, ⟨⟩⟩
           rcases dsts with ⟨d, ⟨⟩⟩
           cases d with
           | vec vd => exact x64EmitF64Select_spec hc hpaG hhold hwp
           | gpr _ => cases hc
    | _ => cases hc
  | _ => cases hc

private theorem x64Vop_fconv_spec {h : Host} {k : Nat} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64VopIns code pas dsts = some (ci, clob))
    (hpaG : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdG : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    VopGoal h k dsts ci clob P s post := by
  cases code with
  | copy _ => exact x64Vop_copy_spec hc hdV hhold hwp
  | declassify _ => exact x64Vop_copy_spec hc hdV hhold hwp
  | add _ => exact x64Vop_add_spec hc hpaV hdV hhold hwp
  | «and» _ => exact x64Vop_bitBin_spec true hc hpaV hdV hhold hwp
  | «or» _ => exact x64Vop_or_spec hc hpaV hdV hhold hwp
  | xor _ => exact x64Vop_bitBin_spec false hc hpaV hdV hhold hwp
  | not _ => exact x64Vop_not_spec hc hdV hhold hwp
  | ternlog _ _ => exact x64Vop_ternlog_spec hc hpaV hdV hhold hwp
  | rotr _ =>
    rcases vs with ⟨va, vb, ⟨⟩⟩
    exact x64Vop_uniformShift_wp (op := fun {n} x y => x.rotateRight (y.toNat % n))
      (fun w cnt d src st _ hcnt => x64Vprord_fallsTo w d src cnt hcnt st)
      (fun _ _ hy => by rw [hy]) hc hdV hhold (fun _ => by rw [OpCode.wp_rotr] at hwp; exact hwp)
  | lshr _ =>
    rcases vs with ⟨va, vb, ⟨⟩⟩
    exact x64Vop_uniformShift_wp (op := fun {n} x y => x >>> (y.toNat % n))
      (fun w cnt d src st _ hcnt => x64Vpsrld_fallsTo w d src cnt hcnt st)
      (fun _ _ hy => by rw [hy]) hc hdV hhold (fun _ => by rw [OpCode.wp_lshr] at hwp; exact hwp)
  | shufd _ _ => exact x64Vop_shufd_spec hc hdV hhold hwp
  | shufb _ =>
    rcases vs with ⟨va, vb, ⟨⟩⟩; dsimp only [OpCode.wp] at hwp
    exact x64Vop_bin128_wp (fN := fun {n} a b => LeanQbe.T.shuffleBytes a b)
      x64Pshufb_fallsTo shuffleBytes_cast hc hpaV hdV hhold hwp
  | alignr _ imm =>
    rcases vs with ⟨va, vb, ⟨⟩⟩; dsimp only [OpCode.wp] at hwp
    exact x64Vop_bin128_wp (f := fun a b => BitVec.alignBytes (w := .W128) a b imm)
      (fN := fun {n} a b => LeanQbe.T.alignBytes a b imm)
      (fun d s st => x64Palignr_fallsTo d s imm st)
      (fun h a b => alignBytes_cast h a b imm) hc hpaV hdV hhold hwp
  | blendw _ imm =>
    rcases vs with ⟨va, vb, ⟨⟩⟩; dsimp only [OpCode.wp] at hwp
    exact x64Vop_bin128_wp (f := fun a b => a.blendWords (w := .W128) b imm)
      (fN := fun {n} a b => LeanQbe.T.blendWords a b imm)
      (fun d s st => x64Pblendw_fallsTo d s imm st)
      (fun h a b => blendWords_cast h a b imm) hc hpaV hdV hhold hwp
  | fadd _ => exact x64Vop_fadd_spec hc hpaV hdV hhold hwp
  | fsub _ => exact x64Vop_fsub_spec hc hpaV hdV hhold hwp
  | fmul _ => exact x64Vop_fmul_spec hc hpaV hdV hhold hwp
  | fdiv _ => exact x64Vop_fdiv_spec hc hpaV hdV hhold hwp
  | ffma _ => exact x64Vop_ffma_spec hc hpaV hdV hhold hwp
  | fsqrt _ => exact x64Vop_fsqrt_spec hc hpaV hhold hwp
  | fneg _ => exact x64Vop_fnegAbs_spec false hc hpaV hhold hwp
  | fabs _ => exact x64Vop_fnegAbs_spec true hc hpaV hhold hwp
  | fcmp _ _ _ _ => exact x64Vop_fcmp_spec hc hpaV hhold hwp
  | select _ => exact x64Vop_select_spec hc hpaG hhold hwp
  | bitcast _ _ hsz => exact x64Vop_bitcast_spec hsz hc hhold hwp
  | sitofp _ f => cases f with
    | d => rcases vs with ⟨va, ⟨⟩⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
           cases d with | vec vd => exact x64EmitSitofp64_spec hc hhold hwp | gpr _ => cases hc
    | _ => cases hc
  | uitofp _ f => cases f with
    | d => rcases vs with ⟨va, ⟨⟩⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
           cases d with
           | vec vd => exact x64EmitUitofp64_spec hc hpaG (hdV vd List.mem_cons_self) hhold hwp
           | gpr _ => cases hc
    | _ => cases hc
  | fptosi f _ => cases f with
    | d => rcases vs with ⟨va, ⟨⟩⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
           cases d with | gpr rd => exact x64EmitFptosi64_spec hc hpaV hhold hwp | vec _ => cases hc
    | _ => cases hc
  | fptoui f _ => cases f with
    | d => rcases vs with ⟨va, ⟨⟩⟩; rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
           cases d with
           | gpr rd => exact x64EmitFptoui64_spec hc hpaV (hdG rd List.mem_cons_self) hhold hwp
           | vec _ => cases hc
    | _ => cases hc
  | mkpair _ _ => exact x64Vop_mkpair_spec hc hpaG hpaV hdV hhold hwp
  | unpair _ _ => exact x64Vop_unpair_spec hc hpaV hdG hdV hhold hwp
  | vfcvt _ _ => exact x64EmitVfcvt_spec hc hhold hwp
  | _ => exact opt_none_elim hc

public theorem x64Vop_spec {h : Host} {k : Nat} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {vs : Tup Val sig}
    {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc_in : x64Vop code pas dsts vh = some (c, clob))
    (_hpaG : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hdG : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64CondReads h k c (tupDstGprs dsts ++ x64Scratch)
      (tupDstVecs dsts ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Vop] at hc_in
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  exact x64Vop_fconv_spec hc _hpaG hpaV hdG hdV hhold hwp

end OpSpecs

/-! ## 5. `NoLab` theorems and `x64VecSpec : VecTarget` -/

section NoLab

public theorem x64Vop_noLab {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    (h : x64Vop code pas dsts vh = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto
public theorem x64EmitFmaMem_noLab {t : Ty} {vd : RegMm} {pa : PArg Reg64 RegMm CondCode t}
    {addrB : AddrArg Reg64} {pc : PArg Reg64 RegMm CondCode t} {c : List Directive}
    {clob : FlagMask} (h : x64EmitFmaMem t vd pa addrB pc = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto
public theorem x64EmitVfcvtMem_noLab {s d : Ty} {vd : RegMm}
    {addr : AddrArg Reg64} {c : List Directive}
    {clob : FlagMask} (h : x64EmitVfcvtMem s d vd addr = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto
public theorem x64EmitF64CmpJcc_noLab {o : FCmpOp} {f : Fmt}
    {pa pb : PArg Reg64 RegMm CondCode (.float f)} {inv : Bool} {tgt : Sym}
    {c : List Directive} {clob : FlagMask}
    (h : x64EmitF64CmpJcc o f pa pb inv tgt = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

end NoLab

/-- Certified `VecTarget` instance for SysV x64 (`x64Vec`). -/
public theorem x64VecSpec :
    VecTarget x64Mach x64Vec x64CondReads x64Frame.sp x64Scratch x64FrameSpec.spOk where
  vecScratch_disj := x64Vec_disj
  vecArgRegs_nodup := x64VecArgRegs_nodup
  vecRetRegs_nodup := x64VecRetRegs_nodup
  abiVec_slot := x64AbiVec_slot
  vmov_spec := x64Vmov_spec
  vmovi_spec := x64Vmovi_spec
  vslotSt_spec := x64VslotSt_spec
  vslotLd_spec := x64VslotLd_spec
  vop_spec := fun {_ _ _ _ _ _ _ vh _ _ _ _ _ _} hc => x64Vop_spec (vh := vh) hc
  vload_spec := x64Vload_spec
  vstore_spec := x64Vstore_spec
  vffmaMem_spec :=
    fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hfn hc haR _ hvd hpaV hha hload hhc hwp => by
    cases hfn; exact x64EmitFmaMem_spec hc haR hvd hpaV hha hload hhc hwp
  vfcvtMem_spec :=
    fun {_ _ _ _ _ _ _ _ _ _ _ _ _} hfn hc haR _ hload hwp => by
    cases hfn; exact x64EmitVfcvtMem_spec hc haR hload hwp
  fcmpJcc_spec := fun hfn hc hinf hlab _ hpaV hha hhb hk => by
    cases hfn; exact x64EmitF64CmpJcc_spec hc hinf hlab hpaV hha hhb hk

/-! ## 6. Kernel `rfl` `ParserChecks` (`Kraken.X64.Parser`) -/

section ParserChecks

open Kraken.X64.Parser

private theorem parser_evex_rfl :
    ⸨prog| vmovups %xmm1, %xmm0 ⸩ = x64Vec.vmov .w128 .mm0 .mm1 ∧
    ⸨prog| vmovups %ymm1, %ymm0 ⸩ = x64Vec.vmov .w256 .mm0 .mm1 ∧
    ⸨prog| vmovdqu32 %zmm1, %zmm0 ⸩ = x64Vec.vmov .w512 .mm0 .mm1 ∧
    some (⸨prog| vpaddd %ymm2, %ymm1, %ymm0 ⸩, maskNone) =
      x64Vec.vop (.add v8i32) (.vec .mm1, .vec .mm2, ()) (.vec .mm0, ()) .default ∧
    some (⸨prog| vprord $7, %xmm1, %xmm0 ⸩, maskNone) =
      x64Vec.vop (.rotr v4i32) (.vec .mm1, .imm ((7#32, 7#32), (7#32, 7#32)), ())
        (.vec .mm0, ()) .default ∧
    some (⸨prog| vpternlogd $0xca, %xmm2, %xmm1, %xmm0 ⸩, maskNone) =
      x64Vec.vop (.ternlog v4i32 0xca#8) (.vec .mm0, .vec .mm1, .vec .mm2, ())
        (.vec .mm0, ()) .default ∧
    some [x64Avx .w256 (.vpxor (.avx (.ymm .mm0)) (.avx (.ymm .mm0)) (.avx (.ymm .mm0)))] =
      x64Vec.vmovi .w256 .mm0 (BitVec.zero 512) ∧
    some [x64Avx .w256 (.vpcmpeq .W32 (.avx (.ymm .mm0)) (.avx (.ymm .mm0)) (.avx (.ymm .mm0)))] =
      x64Vec.vmovi .w256 .mm0 ((BitVec.allOnes 256).setWidth 512) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem parser_sse_mem_bridge_rfl :
    some (⸨prog| pshufd $0x4e, %xmm1, %xmm0 ⸩, maskNone) =
      x64Vec.vop (.shufd v4i32 0x4e#8) (.vec .mm1, ()) (.vec .mm0, ()) .default ∧
    some (⸨prog| pshufb %xmm1, %xmm0 ⸩, maskNone) =
      x64Vec.vop (.shufb v4i32) (.vec .mm0, .vec .mm1, ()) (.vec .mm0, ()) .default ∧
    some (⸨prog| palignr $8, %xmm1, %xmm0 ⸩, maskNone) =
      x64Vec.vop (OpCode.alignr v4i32 8#8) (.vec .mm0, .vec .mm1, ()) (.vec .mm0, ()) .default ∧
    some (⸨prog| pblendw $0xf0, %xmm1, %xmm0 ⸩, maskNone) =
      x64Vec.vop (.blendw v4i32 0xf0#8) (.vec .mm0, .vec .mm1, ()) (.vec .mm0, ()) .default ∧
    some (⸨prog| addps %xmm1, %xmm0 ⸩, maskNone) =
      x64Vec.vop (.fadd v4f32) (.vec .mm0, .vec .mm1, ()) (.vec .mm0, ()) .default ∧
    some (⸨prog| subps %xmm1, %xmm0 ⸩, maskNone) =
      x64Vec.vop (.fsub v4f32) (.vec .mm0, .vec .mm1, ()) (.vec .mm0, ()) .default ∧
    ⸨prog| vmovups %xmm0, (%rsp) ⸩ = x64Vec.vslotSt .w128 0 .mm0 ∧
    ⸨prog| vmovups 16(%rsp), %xmm0 ⸩ = x64Vec.vslotLd .w128 .mm0 2 ∧
    ⸨prog| vmovq %xmm0, (%rsp); vmovq (%rsp), %xmm1 ⸩ =
      x64Vec.vslotSt .w64 0 .mm0 ++ x64Vec.vslotLd .w64 .mm1 0 ∧
    ⸨prog| movabs $4294967296, %r10; vmovups (%rsp, %r10, 1), %ymm0 ⸩ =
      x64Vec.vslotLd .w256 .mm0 (2 ^ 29) ∧
    some (⸨prog| movabs $2147483648, %r10; leaq (%rbx, %r10, 1), %r10; vmovups (%r10), %xmm0 ⸩,
      maskNone) =
      x64Vec.vload v4i32 .mm0 (.baseDisp .rbx 2147483648) ∧
    some (
    ⸨prog| movl %edi, %r10d; movl %esi, %r11d; shlq $32, %r11; orq %r11, %r10; vmovq %r10, %xmm0 ⸩,
      maskAll) =
      x64Vec.vop (.mkpair i32 i32) (.gpr .rdi, .gpr .rsi, ()) (.vec .mm0, ()) .default ∧
    some ([x64Avx128 (.vunpckhpd (.xmm .mm14) (.xmm .mm0) (.avx (.xmm .mm0)))] ++
          ⸨prog| vmovq %xmm0, %xmm1; vmovq %xmm14, %xmm2 ⸩, maskNone) =
      x64Vec.vop (.unpair (Ty.vec 1 i32) (Ty.vec 1 i32)) (.vec .mm0, ())
        (.vec .mm1, .vec .mm2, ()) .default ∧
    some (⸨prog| vmovq %xmm0, %r10; movl %r10d, %eax; shrq $32, %r10; movl %r10d, %edx ⸩, maskAll) =
      x64Vec.vop (.unpair i32 i32) (.vec .mm0, ()) (.gpr .rax, .gpr .rdx, ()) .default := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ParserChecks

end LeanQbe.T.Amd64
