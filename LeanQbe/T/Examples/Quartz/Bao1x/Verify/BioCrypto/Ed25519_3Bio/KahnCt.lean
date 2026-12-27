/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SafeGcdDataflow

/-!
# Full-Trace Constant-Time & Halt-Position Properties (`Ed25519_3Bio.KahnCt`)

Proves all 5 trace-level constant-time and structural properties of `ed3CoreTrace rs c` across
arbitrary 8-word secret scalars `rs₁, rs₂`:
1. `ed3CoreTrace_comm_indep`: identical secret-erased communication channel trace (`traceCommKind`)
   on every active core `c ∈ {0, 1, 2}`.
2. `ed3CoreTrace_core2_pcs_indep`: identical full retired PC trace on Core 2.
3. `ed3CoreTrace_filtered_pcs_indep`: identical retired PC trace outside `isAddSubCtPc c` on every
   active core `c ∈ {0, 1, 2}`.
4. `ed3CoreTrace_cycles_indep`: identical PicoRV32 hardware cycle count (`ed3PicoCycles c`) on
   every active core `c ∈ {0, 1, 2}` (using `467 == 467` balance on `c0_addsub_ct`/`c1_addsub_ct`).
5. `ed3CoreTrace_len_le` & `ed3CoreTrace_halt_last`: uniform schedule upper bound and unique
   trailing `.halt` on Core 0.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

/-! ## 1. Auxiliary Length, Filtered-PC, and Jump-Class Certificates -/

private theorem c0_0658_is_jal : (classifyRv32imcAt (imgOfCore 0) 0x0658#32).2 = .jal := by
  decide +kernel
private theorem c0_0674_is_jal : (classifyRv32imcAt (imgOfCore 0) 0x0674#32).2 = .jal := by
  decide +kernel
private theorem c1_0632_is_jal : (classifyRv32imcAt (imgOfCore 1) 0x0632#32).2 = .jal := by
  decide +kernel
private theorem c1_064e_is_jal : (classifyRv32imcAt (imgOfCore 1) 0x064e#32).2 = .jal := by
  decide +kernel

private theorem feAddFifoTr_pcs_indep (pf qf : FifoId) (a₁ b₁ a₂ b₂ : List (BitVec 32))
    (ha1 : a₁.length = 8) (hb1 : b₁.length = 8) (ha2 : a₂.length = 8) (hb2 : b₂.length = 8) :
    (feAddFifoTr pf qf a₁ b₁).map Prod.fst = (feAddFifoTr pf qf a₂ b₂).map Prod.fst := by
  rw [feAddFifoTr_pcs pf qf a₁ b₁ ha1 hb1, feAddFifoTr_pcs pf qf a₂ b₂ ha2 hb2]

private theorem feSubBaFifoTr_pcs_indep (pf qf : FifoId) (a₁ b₁ a₂ b₂ : List (BitVec 32))
    (ha1 : a₁.length = 8) (hb1 : b₁.length = 8) (ha2 : a₂.length = 8) (hb2 : b₂.length = 8) :
    (feSubBaFifoTr pf qf a₁ b₁).map Prod.fst = (feSubBaFifoTr pf qf a₂ b₂).map Prod.fst := by
  rw [feSubBaFifoTr_pcs pf qf a₁ b₁ ha1 hb1, feSubBaFifoTr_pcs pf qf a₂ b₂ ha2 hb2]

private theorem feSubSFifoTr_pcs_indep (s₁ s₂ : List (BitVec 32))
    (h1 : s₁.length = 8) (h2 : s₂.length = 8) :
    (feSubSFifoTr s₁).map Prod.fst = (feSubSFifoTr s₂).map Prod.fst := by
  match s₁, h1, s₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem c0AddSubCtPcs_len_le (n₁ n₂ : Bool) :
    (c0AddSubCtPcs n₁).length ≤ (c0AddSubCtPcs n₂).length + 2 := by
  cases n₁ <;> cases n₂ <;> decide

private theorem c1AddSubCtPcs_len_eq (n₁ n₂ : Bool) :
    (c1AddSubCtPcs n₁).length = (c1AddSubCtPcs n₂).length := by
  cases n₁ <;> cases n₂ <;> decide

private theorem c0MaddCoreTr_len_le (c₁ c₂ : BitVec 32) (x₁ y₁ m₁ x₂ y₂ m₂ : List (BitVec 32))
    (hc1 : isC2TblCmd c₁) (hc2 : isC2TblCmd c₂)
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hm1 : m₁.length = 8)
    (hx2 : x₂.length = 8) (hy2 : y₂.length = 8) (hm2 : m₂.length = 8) :
    (c0MaddCoreTr c₁ x₁ y₁ m₁).length ≤ (c0MaddCoreTr c₂ x₂ y₂ m₂).length + 4 := by
  have h1 := congrArg List.length (c0MaddCoreTr_pcs_split c₁ x₁ y₁ m₁ hc1 hx1 hy1 hm1)
  have h2 := congrArg List.length (c0MaddCoreTr_pcs_split c₂ x₂ y₂ m₂ hc2 hx2 hy2 hm2)
  simp only [List.length_map, List.length_append] at h1 h2
  have hle := c0AddSubCtPcs_len_le c₁.msb c₂.msb
  omega

private theorem c1MaddCoreTr_len_eq (c₁ c₂ : BitVec 32) (y₁ x₁ m₁ y₂ x₂ m₂ : List (BitVec 32))
    (hc1 : isC2TblCmd c₁) (hc2 : isC2TblCmd c₂)
    (hy1 : y₁.length = 8) (hx1 : x₁.length = 8) (hm1 : m₁.length = 8)
    (hy2 : y₂.length = 8) (hx2 : x₂.length = 8) (hm2 : m₂.length = 8) :
    (c1MaddCoreTr c₁ y₁ x₁ m₁).length = (c1MaddCoreTr c₂ y₂ x₂ m₂).length := by
  have h1 := congrArg List.length (c1MaddCoreTr_pcs_split c₁ y₁ x₁ m₁ hc1 hy1 hx1 hm1)
  have h2 := congrArg List.length (c1MaddCoreTr_pcs_split c₂ y₂ x₂ m₂ hc2 hy2 hx2 hm2)
  simp only [List.length_map, List.length_append] at h1 h2
  have heq := c1AddSubCtPcs_len_eq c₁.msb c₂.msb
  omega

private theorem len_eq_of_pcs_eq {a b : List (BitVec 32 × BioIoOp)}
    (h : a.map Prod.fst = b.map Prod.fst) : a.length = b.length := by
  have := congrArg List.length h
  simpa using this

private theorem filter_eq_of_pcs_eq {c : Fin 3} {a b : List (BitVec 32 × BioIoOp)}
    (h : a.map Prod.fst = b.map Prod.fst) :
    (a.map Prod.fst).filter (!isAddSubCtPc c ·) = (b.map Prod.fst).filter (!isAddSubCtPc c ·) :=
  congrArg (List.filter (!isAddSubCtPc c ·)) h

private theorem getLast?_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).getLast? = some x := by simp

private theorem getLast?_append_map_singleton (pre : List (BitVec 32))
    (l : List (BitVec 32 × BioIoOp)) (pc : BitVec 32) (op : BioIoOp) :
    (pre ++ (l ++ [(pc, op)]).map Prod.fst).getLast? = some pc := by
  rw [List.map_append, ← List.append_assoc]; exact getLast?_append_singleton _ _

private theorem getLast?_map_append_pair (l : List (BitVec 32 × BioIoOp))
    (p1 p2 : BitVec 32) (o1 o2 : BioIoOp) :
    ((l ++ [(p1, o1), (p2, o2)]).map Prod.fst).getLast? = some p2 := by
  rw [List.map_append, show [(p1, o1), (p2, o2)].map Prod.fst = [p1] ++ [p2] from rfl,
    ← List.append_assoc]
  exact getLast?_append_singleton _ _

private theorem ed3PicoCycles_c0MaddCore_congr
    (a₁ a₂ b₁ b₂ : List (BitVec 32)) (c₁ c₂ : BitVec 32)
    (x₁ y₁ m₁ x₂ y₂ m₂ : List (BitVec 32))
    (hc1 : isC2TblCmd c₁) (hc2 : isC2TblCmd c₂)
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hm1 : m₁.length = 8)
    (hx2 : x₂.length = 8) (hy2 : y₂.length = 8) (hm2 : m₂.length = 8)
    (pcLast : BitVec 32) (hL1 : a₁.getLast? = some pcLast) (hL2 : a₂.getLast? = some pcLast)
    (hJmp : (classifyRv32imcAt (imgOfCore 0) pcLast).2 = .jal ∨
            (classifyRv32imcAt (imgOfCore 0) pcLast).2 = .jalr)
    (ha : a₁ = a₂) (hb : ed3PicoCycles 0 b₁ = ed3PicoCycles 0 b₂) :
    ed3PicoCycles 0 (a₁ ++ (c0MaddCoreTr c₁ x₁ y₁ m₁).map Prod.fst ++ b₁) =
    ed3PicoCycles 0 (a₂ ++ (c0MaddCoreTr c₂ x₂ y₂ m₂).map Prod.fst ++ b₂) := by
  rw [ed3PicoCycles_c0MaddCore_splice a₁ b₁ c₁ x₁ y₁ m₁ hc1 hx1 hy1 hm1 pcLast hL1 hJmp,
      ed3PicoCycles_c0MaddCore_splice a₂ b₂ c₂ x₂ y₂ m₂ hc2 hx2 hy2 hm2 pcLast hL2 hJmp,
      ha, hb]

private theorem ed3PicoCycles_c1MaddCore_congr
    (a₁ a₂ b₁ b₂ : List (BitVec 32)) (c₁ c₂ : BitVec 32)
    (y₁ x₁ m₁ y₂ x₂ m₂ : List (BitVec 32))
    (hc1 : isC2TblCmd c₁) (hc2 : isC2TblCmd c₂)
    (hy1 : y₁.length = 8) (hx1 : x₁.length = 8) (hm1 : m₁.length = 8)
    (hy2 : y₂.length = 8) (hx2 : x₂.length = 8) (hm2 : m₂.length = 8)
    (pcLast : BitVec 32) (hL1 : a₁.getLast? = some pcLast) (hL2 : a₂.getLast? = some pcLast)
    (hJmp : (classifyRv32imcAt (imgOfCore 1) pcLast).2 = .jal ∨
            (classifyRv32imcAt (imgOfCore 1) pcLast).2 = .jalr)
    (ha : a₁ = a₂) (hb : ed3PicoCycles 1 b₁ = ed3PicoCycles 1 b₂) :
    ed3PicoCycles 1 (a₁ ++ (c1MaddCoreTr c₁ y₁ x₁ m₁).map Prod.fst ++ b₁) =
    ed3PicoCycles 1 (a₂ ++ (c1MaddCoreTr c₂ y₂ x₂ m₂).map Prod.fst ++ b₂) := by
  rw [ed3PicoCycles_c1MaddCore_splice a₁ b₁ c₁ y₁ x₁ m₁ hc1 hy1 hx1 hm1 pcLast hL1 hJmp,
      ed3PicoCycles_c1MaddCore_splice a₂ b₂ c₂ y₂ x₂ m₂ hc2 hy2 hx2 hm2 pcLast hL2 hJmp,
      ha, hb]

/-! ## 2. Core 0 Full-Trace CT (`comm`, `filtered_pcs`, `cycles`, `len_le`) -/

private theorem c0SgLoopRun_ct (d₁ e₁ d₂ e₂ : List (BitVec 32))
    (m₁ m₂ : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32))
    (hm : m₁.length = m₂.length) :
    traceCommKind (c0SgLoopRun d₁ e₁ m₁).1 = traceCommKind (c0SgLoopRun d₂ e₂ m₂).1 ∧
    (c0SgLoopRun d₁ e₁ m₁).1.map Prod.fst = (c0SgLoopRun d₂ e₂ m₂).1.map Prod.fst := by
  induction m₁ generalizing d₁ e₁ d₂ e₂ m₂ with
  | nil =>
    cases m₂ with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hm
  | cons a₁ r₁ ih =>
    cases m₂ with
    | nil => simp at hm
    | cons a₂ r₂ =>
      rcases a₁ with ⟨u1, v1, q1, r1'⟩
      rcases a₂ with ⟨u2, v2, q2, r2'⟩
      cases r₁ with
      | nil =>
        cases r₂ with
        | nil =>
          simp only [c0SgLoopRun, c0SgRoundTrace, traceCommKind_append, List.map_append,
            List.map_cons, List.map_nil]
          exact ⟨by simp [traceCommKind, bioIoCommKind], trivial⟩
        | cons _ _ => simp at hm
      | cons b₁ t₁ =>
        cases r₂ with
        | nil => simp at hm
        | cons b₂ t₂ =>
          have hRec := ih (sgUpdateDeBv u1 v1 d₁ e₁) (sgUpdateDeBv q1 r1' d₁ e₁)
            (sgUpdateDeBv u2 v2 d₂ e₂) (sgUpdateDeBv q2 r2' d₂ e₂) (b₂ :: t₂) (by simpa using hm)
          dsimp only [c0SgLoopRun]
          have hRnd : traceCommKind (c0SgRoundTrace u1 v1 q1 r1' false) =
              traceCommKind (c0SgRoundTrace u2 v2 q2 r2' false) ∧
              (c0SgRoundTrace u1 v1 q1 r1' false).map Prod.fst =
              (c0SgRoundTrace u2 v2 q2 r2' false).map Prod.fst := by
            simp only [c0SgRoundTrace, traceCommKind_append, List.map_append,
              List.map_cons, List.map_nil]
            exact ⟨by simp [traceCommKind, bioIoCommKind], trivial⟩
          exact ⟨by rw [traceCommKind_append, traceCommKind_append, hRnd.1, hRec.1],
            by rw [List.map_append, List.map_append, hRnd.2, hRec.2]⟩

private theorem c0Phase5Trace_ct (x₁ d₁ y₁ x₂ d₂ y₂ : List (BitVec 32)) (f₁ f₂ : BitVec 32)
    (hx1 : x₁.length = 8) (hd1 : d₁.length = 8) (hy1 : y₁.length = 8)
    (hx2 : x₂.length = 8) (hd2 : d₂.length = 8) (hy2 : y₂.length = 8) :
    traceCommKind (c0Phase5Trace x₁ d₁ f₁ y₁) = traceCommKind (c0Phase5Trace x₂ d₂ f₂ y₂) ∧
    (c0Phase5Trace x₁ d₁ f₁ y₁).map Prod.fst = (c0Phase5Trace x₂ d₂ f₂ y₂).map Prod.fst := by
  have hz1 : (c0CnegWords f₁ (feFreeze8 d₁)).length = 8 :=
    (c0CnegWords_spec f₁ _ (feFreeze8_exact hd1).1
      (by rw [(feFreeze8_exact hd1).2]; exact Nat.mod_lt _ (by decide))).1
  have hz2 : (c0CnegWords f₂ (feFreeze8 d₂)).length = 8 :=
    (c0CnegWords_spec f₂ _ (feFreeze8_exact hd2).1
      (by rw [(feFreeze8_exact hd2).2]; exact Nat.mod_lt _ (by decide))).1
  have ho1 : (c0Phase5OutWords x₁ d₁ f₁ y₁).length = 8 := by
    dsimp only [c0Phase5OutWords]
    exact (c0PackWords_spec _ _ (feFreeze8_exact (feMulWords_spec _ _ hx1 hz1).1).1
      (feFreeze8_exact hy1).1
      (by
        rw [(feFreeze8_exact hy1).2]
        exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).1
  have ho2 : (c0Phase5OutWords x₂ d₂ f₂ y₂).length = 8 := by
    dsimp only [c0Phase5OutWords]
    exact (c0PackWords_spec _ _ (feFreeze8_exact (feMulWords_spec _ _ hx2 hz2).1).1
      (feFreeze8_exact hy2).1
      (by
        rw [(feFreeze8_exact hy2).2]
        exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).1
  dsimp only [c0Phase5Trace]
  constructor
  · simp only [traceCommKind_append]
    rw [traceCommKind_c0Cneg f₁ f₂, traceCommKind_c0Phase5Mid _ _ hz1 hz2,
      traceCommKind_c0Phase5PopY y₁ y₂ hy1 hy2, traceCommKind_c0PackOutHalt _ _ ho1 ho2]
  · simp only [List.map_append]
    rw [c0CnegTrace_pcs_indep f₁ f₂, c0Phase5MidTrace_pcs_indep _ _ hz1 hz2,
      c0Phase5PopYTrace_pcs_indep y₁ y₂ hy1 hy2, c0PackOutHaltTrace_pcs_indep _ _ ho1 ho2]

private theorem c0LoopIterTrace_ct (x₁ x₂ : List (BitVec 32)) (i₁ i₂ : C0IterInputs)
    (hx1 : x₁.length = 8) (hx2 : x₂.length = 8) (hv1 : i₁.Valid) (hv2 : i₂.Valid) :
    (c0IterNextX x₁ i₁).length = 8 ∧ (c0IterNextX x₂ i₂).length = 8 ∧
    traceCommKind (c0LoopIterTrace x₁ i₁) = traceCommKind (c0LoopIterTrace x₂ i₂) ∧
    ((c0LoopIterTrace x₁ i₁).map Prod.fst).filter (!isAddSubCtPc 0 ·) =
      ((c0LoopIterTrace x₂ i₂).map Prod.fst).filter (!isAddSubCtPc 0 ·) ∧
    (c0LoopIterTrace x₁ i₁).length ≤ (c0LoopIterTrace x₂ i₂).length + 8 ∧
    (∀ pre b₁ b₂,
      ed3PicoCycles 0 ((c0MaddLoTailTrace i₁.fL).map Prod.fst ++ b₁) =
        ed3PicoCycles 0 ((c0MaddLoTailTrace i₂.fL).map Prod.fst ++ b₂) →
      ed3PicoCycles 0 (pre ++ (c0LoopIterTrace x₁ i₁).map Prod.fst ++ b₁) =
        ed3PicoCycles 0 (pre ++ (c0LoopIterTrace x₂ i₂).map Prod.fst ++ b₂)) := by
  rcases hv1 with ⟨hb1, hs1, hf'1, hch1, hcl1, hy1_1, hm1h1, hfH1, hy2_1, hm1l1, hfL1⟩
  rcases hv2 with ⟨hb2, hs2, hf'2, hch2, hcl2, hy1_2, hm1h2, hfH2, hy2_2, hm1l2, hfL2⟩
  have ha1 := (feMulWords_spec x₁ x₁ hx1 hx1).1
  have ha2 := (feMulWords_spec x₂ x₂ hx2 hx2).1
  have hh1 := (pfAdd8_mod ha1 hb1).1
  have hh2 := (pfAdd8_mod ha2 hb2).1
  have he'1 := (pfSub8_mod hh1 hs1).1
  have he'2 := (pfSub8_mod hh2 hs2).1
  have ht1_1 := (feMulWords_spec _ _ he'1 hh1).1
  have ht1_2 := (feMulWords_spec _ _ he'2 hh2).1
  have hx1_1 := (feMulWords_spec _ _ he'1 hf'1).1
  have hx1_2 := (feMulWords_spec _ _ he'2 hf'2).1
  have hm0h1 := (feMulWords_spec _ _ (c0AddSubCtOut_length i₁.cmdHi.msb _ _ hx1_1 hy1_1)
    (c0TblWords_length _ hch1)).1
  have hm0h2 := (feMulWords_spec _ _ (c0AddSubCtOut_length i₂.cmdHi.msb _ _ hx1_2 hy1_2)
    (c0TblWords_length _ hch2)).1
  have heH1 : (c0MaddCoreOut i₁.cmdHi _ i₁.y1 i₁.m1H).2.length = 8 :=
    c0AddSubCtOut_length i₁.cmdHi.msb _ _ hm0h1 hm1h1
  have heH2 : (c0MaddCoreOut i₂.cmdHi _ i₂.y1 i₂.m1H).2.length = 8 :=
    c0AddSubCtOut_length i₂.cmdHi.msb _ _ hm0h2 hm1h2
  have hx2_1 := (feMulWords_spec _ _ heH1 hfH1).1
  have hx2_2 := (feMulWords_spec _ _ heH2 hfH2).1
  have hm0l1 := (feMulWords_spec _ _ (c0AddSubCtOut_length i₁.cmdLo.msb _ _ hx2_1 hy2_1)
    (c0TblWords_length _ hcl1)).1
  have hm0l2 := (feMulWords_spec _ _ (c0AddSubCtOut_length i₂.cmdLo.msb _ _ hx2_2 hy2_2)
    (c0TblWords_length _ hcl2)).1
  have heL1 : (c0MaddCoreOut i₁.cmdLo _ i₁.y2 i₁.m1L).2.length = 8 :=
    c0AddSubCtOut_length i₁.cmdLo.msb _ _ hm0l1 hm1l1
  have heL2 : (c0MaddCoreOut i₂.cmdLo _ i₂.y2 i₂.m1L).2.length = 8 :=
    c0AddSubCtOut_length i₂.cmdLo.msb _ _ hm0l2 hm1l2
  let h'1 := pfAdd8 (feMulWords x₁ x₁) i₁.bB
  let h'2 := pfAdd8 (feMulWords x₂ x₂) i₂.bB
  let e'1 := pfSub8 h'1 i₁.sC2
  let e'2 := pfSub8 h'2 i₂.sC2
  let t1_1 := feMulWords e'1 h'1
  let t1_2 := feMulWords e'2 h'2
  let x1_1 := feMulWords e'1 i₁.f'
  let x1_2 := feMulWords e'2 i₂.f'
  let eH1 := (c0MaddCoreOut i₁.cmdHi x1_1 i₁.y1 i₁.m1H).2
  let eH2 := (c0MaddCoreOut i₂.cmdHi x1_2 i₂.y1 i₂.m1H).2
  let x2_1 := feMulWords eH1 i₁.fH
  let x2_2 := feMulWords eH2 i₂.fH
  have hPrePcs :
      (c0LoopW0Trace x₁ ++ [(0x0630#32, BioIoOp.pure)] ++
        feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (feMulWords x₁ x₁) i₁.bB ++
        [(0x0632#32, BioIoOp.pure), (0x0634#32, BioIoOp.pure)] ++ waitEvTrace 0x05be false 1#32 ++
        [(0x0636#32, BioIoOp.pure), (0x0638#32, BioIoOp.pure), (0x063a#32, BioIoOp.pure)] ++
        feSubSFifoTr i₁.sC2 ++ c0LoopW1W2Trace h'1 t1_1 i₁.f' i₁.cmdHi i₁.cmdLo ++
        [(0x0658#32, BioIoOp.pure)]).map Prod.fst =
      (c0LoopW0Trace x₂ ++ [(0x0630#32, BioIoOp.pure)] ++
        feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (feMulWords x₂ x₂) i₂.bB ++
        [(0x0632#32, BioIoOp.pure), (0x0634#32, BioIoOp.pure)] ++ waitEvTrace 0x05be false 1#32 ++
        [(0x0636#32, BioIoOp.pure), (0x0638#32, BioIoOp.pure), (0x063a#32, BioIoOp.pure)] ++
        feSubSFifoTr i₂.sC2 ++ c0LoopW1W2Trace h'2 t1_2 i₂.f' i₂.cmdHi i₂.cmdLo ++
        [(0x0658#32, BioIoOp.pure)]).map Prod.fst := by
    simp only [List.map_append]
    rw [c0LoopW0Trace_pcs_indep x₁ x₂ hx1 hx2, feAddFifoTr_pcs_indep _ _ _ _ _ _ ha1 hb1 ha2 hb2,
      feSubSFifoTr_pcs_indep _ _ hs1 hs2,
      c0LoopW1W2Trace_pcs_indep _ _ _ _ _ _ _ _ _ _ hh1 ht1_1 hf'1 hh2 ht1_2 hf'2]
  have hMidPcs :
      (c0LoopW4Trace i₁.fH eH1 ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst =
      (c0LoopW4Trace i₂.fH eH2 ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst := by
    simp only [List.map_append]
    rw [c0LoopW4Trace_pcs_indep _ _ _ _ hfH1 heH1 hfH2 heH2]
  have hTailPcs := c0MaddLoTailTrace_pcs_indep i₁.fL i₂.fL
  refine ⟨(feMulWords_spec _ _ hfL1 heL1).1, (feMulWords_spec _ _ hfL2 heL2).1, ?_, ?_, ?_, ?_⟩
  · dsimp only [c0LoopIterTrace]
    simp only [traceCommKind_append]
    rw [traceCommKind_c0LoopW0 x₁ x₂ hx1 hx2,
      traceCommKind_feAddFifo _ _ _ _ _ _ ha1 hb1 ha2 hb2,
      traceCommKind_feSubSFifo _ _ hs1 hs2,
      traceCommKind_c0LoopW1W2 _ _ _ _ _ _ _ _ _ _ hh1 ht1_1 hf'1 hh2 ht1_2 hf'2,
      traceCommKind_c0MaddCore _ _ _ _ _ _ _ _ hch1 hch2 hx1_1 hy1_1 hm1h1 hx1_2 hy1_2 hm1h2,
      traceCommKind_c0LoopW4 _ _ _ _ hfH1 heH1 hfH2 heH2,
      traceCommKind_c0MaddCore _ _ _ _ _ _ _ _ hcl1 hcl2 hx2_1 hy2_1 hm1l1 hx2_2 hy2_2 hm1l2,
      traceCommKind_c0MaddLoTail _ _ hfL1 hfL2]
  · dsimp only [c0LoopIterTrace]
    simp only [List.map_append, List.filter_append]
    rw [filter_eq_of_pcs_eq (c0LoopW0Trace_pcs_indep x₁ x₂ hx1 hx2),
      filter_eq_of_pcs_eq (feAddFifoTr_pcs_indep _ _ _ _ _ _ ha1 hb1 ha2 hb2),
      filter_eq_of_pcs_eq (feSubSFifoTr_pcs_indep _ _ hs1 hs2),
      filter_eq_of_pcs_eq
        (c0LoopW1W2Trace_pcs_indep _ _ _ _ _ _ _ _ _ _ hh1 ht1_1 hf'1 hh2 ht1_2 hf'2),
      c0MaddCoreTr_filtered_indep _ _ _ _ _ _ _ _ hch1 hch2 hx1_1 hy1_1 hm1h1 hx1_2 hy1_2 hm1h2,
      filter_eq_of_pcs_eq (c0LoopW4Trace_pcs_indep _ _ _ _ hfH1 heH1 hfH2 heH2),
      c0MaddCoreTr_filtered_indep _ _ _ _ _ _ _ _ hcl1 hcl2 hx2_1 hy2_1 hm1l1 hx2_2 hy2_2 hm1l2,
      filter_eq_of_pcs_eq hTailPcs]
  · dsimp only [c0LoopIterTrace]
    have hL1 := len_eq_of_pcs_eq hPrePcs
    have hL2 := len_eq_of_pcs_eq hMidPcs
    have hL3 := len_eq_of_pcs_eq hTailPcs
    have hM1 := c0MaddCoreTr_len_le _ _ _ _ _ _ _ _ hch1 hch2 hx1_1 hy1_1 hm1h1 hx1_2 hy1_2 hm1h2
    have hM2 := c0MaddCoreTr_len_le _ _ _ _ _ _ _ _ hcl1 hcl2 hx2_1 hy2_1 hm1l1 hx2_2 hy2_2 hm1l2
    dsimp only [h'1, h'2, e'1, e'2, t1_1, t1_2, x1_1, x1_2, eH1, eH2, x2_1, x2_2] at hL1 hL2
    simp only [List.length_append] at hL1 hL2 ⊢
    omega
  · intro pre b₁ b₂ hTailCyc
    have hM := ed3PicoCycles_c0MaddCore_congr
      ((c0LoopW4Trace i₁.fH eH1 ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst)
      ((c0LoopW4Trace i₂.fH eH2 ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst)
      ((c0MaddLoTailTrace i₁.fL).map Prod.fst ++ b₁)
      ((c0MaddLoTailTrace i₂.fL).map Prod.fst ++ b₂)
      i₁.cmdLo i₂.cmdLo x2_1 i₁.y2 i₁.m1L x2_2 i₂.y2 i₂.m1L
      hcl1 hcl2 hx2_1 hy2_1 hm1l1 hx2_2 hy2_2 hm1l2
      0x0674#32 (getLast?_map_append_pair _ _ _ _ _) (getLast?_map_append_pair _ _ _ _ _)
      (.inl c0_0674_is_jal) hMidPcs hTailCyc
    have hR := ed3PicoCycles_c0MaddCore_congr
      (pre ++ (c0LoopW0Trace x₁ ++ [(0x0630#32, BioIoOp.pure)] ++
        feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (feMulWords x₁ x₁) i₁.bB ++
        [(0x0632#32, BioIoOp.pure), (0x0634#32, BioIoOp.pure)] ++ waitEvTrace 0x05be false 1#32 ++
        [(0x0636#32, BioIoOp.pure), (0x0638#32, BioIoOp.pure), (0x063a#32, BioIoOp.pure)] ++
        feSubSFifoTr i₁.sC2 ++ c0LoopW1W2Trace h'1 t1_1 i₁.f' i₁.cmdHi i₁.cmdLo ++
        [(0x0658#32, BioIoOp.pure)]).map Prod.fst)
      (pre ++ (c0LoopW0Trace x₂ ++ [(0x0630#32, BioIoOp.pure)] ++
        feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (feMulWords x₂ x₂) i₂.bB ++
        [(0x0632#32, BioIoOp.pure), (0x0634#32, BioIoOp.pure)] ++ waitEvTrace 0x05be false 1#32 ++
        [(0x0636#32, BioIoOp.pure), (0x0638#32, BioIoOp.pure), (0x063a#32, BioIoOp.pure)] ++
        feSubSFifoTr i₂.sC2 ++ c0LoopW1W2Trace h'2 t1_2 i₂.f' i₂.cmdHi i₂.cmdLo ++
        [(0x0658#32, BioIoOp.pure)]).map Prod.fst)
      ((c0LoopW4Trace i₁.fH eH1 ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst ++
        (c0MaddCoreTr i₁.cmdLo x2_1 i₁.y2 i₁.m1L).map Prod.fst ++
        ((c0MaddLoTailTrace i₁.fL).map Prod.fst ++ b₁))
      ((c0LoopW4Trace i₂.fH eH2 ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst ++
        (c0MaddCoreTr i₂.cmdLo x2_2 i₂.y2 i₂.m1L).map Prod.fst ++
        ((c0MaddLoTailTrace i₂.fL).map Prod.fst ++ b₂))
      i₁.cmdHi i₂.cmdHi x1_1 i₁.y1 i₁.m1H x1_2 i₂.y1 i₂.m1H
      hch1 hch2 hx1_1 hy1_1 hm1h1 hx1_2 hy1_2 hm1h2
      0x0658#32 (getLast?_append_map_singleton _ _ _ _) (getLast?_append_map_singleton _ _ _ _)
      (.inl c0_0658_is_jal) (congrArg (pre ++ ·) hPrePcs) hM
    dsimp only [c0LoopIterTrace]
    simpa only [List.map_append, List.append_assoc] using hR

private theorem c0LoopRun_ct (n : Nat) (x₁ x₂ : List (BitVec 32)) (l₁ l₂ : List C0IterInputs)
    (hl1 : l₁.length = n) (hl2 : l₂.length = n) (hx1 : x₁.length = 8) (hx2 : x₂.length = 8)
    (hv1 : ∀ i ∈ l₁, i.Valid) (hv2 : ∀ i ∈ l₂, i.Valid) :
    (c0LoopRun x₁ l₁).2.length = 8 ∧ (c0LoopRun x₂ l₂).2.length = 8 ∧
    traceCommKind (c0LoopRun x₁ l₁).1 = traceCommKind (c0LoopRun x₂ l₂).1 ∧
    ((c0LoopRun x₁ l₁).1.map Prod.fst).filter (!isAddSubCtPc 0 ·) =
      ((c0LoopRun x₂ l₂).1.map Prod.fst).filter (!isAddSubCtPc 0 ·) ∧
    (c0LoopRun x₁ l₁).1.length ≤ (c0LoopRun x₂ l₂).1.length + 8 * n ∧
    (∀ pre b₁ b₂, b₁ = b₂ →
      ed3PicoCycles 0 (pre ++ (c0LoopRun x₁ l₁).1.map Prod.fst ++ b₁) =
        ed3PicoCycles 0 (pre ++ (c0LoopRun x₂ l₂).1.map Prod.fst ++ b₂)) := by
  induction n generalizing x₁ x₂ l₁ l₂ with
  | zero =>
    cases l₁ with | cons _ _ => simp at hl1 | nil =>
    cases l₂ with | cons _ _ => simp at hl2 | nil =>
    refine ⟨hx1, hx2, rfl, rfl, Nat.le_refl 0, fun pre b₁ b₂ hb => by subst hb; rfl⟩
  | succ k ih =>
    cases l₁ with | nil => simp at hl1 | cons a₁ r₁ =>
    cases l₂ with | nil => simp at hl2 | cons a₂ r₂ =>
    have hIt := c0LoopIterTrace_ct x₁ x₂ a₁ a₂ hx1 hx2
      (hv1 _ (List.mem_cons_self ..)) (hv2 _ (List.mem_cons_self ..))
    have hRec := ih (c0IterNextX x₁ a₁) (c0IterNextX x₂ a₂) r₁ r₂
      (by simpa using hl1) (by simpa using hl2) hIt.1 hIt.2.1
      (fun x hx => hv1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hv2 x (List.mem_cons_of_mem _ hx))
    dsimp only [c0LoopRun]
    refine ⟨hRec.1, hRec.2.1,
      by rw [traceCommKind_append, traceCommKind_append, hIt.2.2.1, hRec.2.2.1],
      by simp only [List.map_append, List.filter_append]; rw [hIt.2.2.2.1, hRec.2.2.2.1],
      by simp only [List.length_append]; omega, fun pre b₁ b₂ hb => ?_⟩
    simp only [List.map_append, List.append_assoc]
    have hTailEq := c0MaddLoTailTrace_pcs_indep a₁.fL a₂.fL
    have hSub := hRec.2.2.2.2.2 ((c0MaddLoTailTrace a₁.fL).map Prod.fst) b₁ b₂ hb
    have hSub2 : ed3PicoCycles 0 ((c0MaddLoTailTrace a₁.fL).map Prod.fst ++
          ((c0LoopRun (c0IterNextX x₁ a₁) r₁).1.map Prod.fst ++ b₁)) =
        ed3PicoCycles 0 ((c0MaddLoTailTrace a₂.fL).map Prod.fst ++
          ((c0LoopRun (c0IterNextX x₂ a₂) r₂).1.map Prod.fst ++ b₂)) := by
      rw [← hTailEq]; simpa only [List.append_assoc] using hSub
    simpa only [List.append_assoc] using hIt.2.2.2.2.2 pre _ _ hSub2

/-! ## 3. Core 1 Full-Trace CT (`comm`, `filtered_pcs`, `cycles`, `len_le`) -/

private theorem c1SgLoopRun_ct (f₁ g₁ f₂ g₂ : List (BitVec 32))
    (m₁ m₂ : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32))
    (hm : m₁.length = m₂.length) :
    traceCommKind (c1SgLoopRun f₁ g₁ m₁).1 = traceCommKind (c1SgLoopRun f₂ g₂ m₂).1 ∧
    (c1SgLoopRun f₁ g₁ m₁).1.map Prod.fst = (c1SgLoopRun f₂ g₂ m₂).1.map Prod.fst := by
  induction m₁ generalizing f₁ g₁ f₂ g₂ m₂ with
  | nil =>
    cases m₂ with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hm
  | cons a₁ r₁ ih =>
    cases m₂ with
    | nil => simp at hm
    | cons a₂ r₂ =>
      rcases a₁ with ⟨u1, v1, q1, r1'⟩
      rcases a₂ with ⟨u2, v2, q2, r2'⟩
      cases r₁ with
      | nil =>
        cases r₂ with
        | nil =>
          simp only [c1SgLoopRun, c1SgRoundLastTrace, traceCommKind_append, List.map_append,
            List.map_cons, List.map_nil]
          exact ⟨by simp [traceCommKind, bioIoCommKind], trivial⟩
        | cons _ _ => simp at hm
      | cons b₁ t₁ =>
        cases r₂ with
        | nil => simp at hm
        | cons b₂ t₂ =>
          have hRec := ih (sgUpdateFg u1 v1 f₁ g₁) (sgUpdateFg q1 r1' f₁ g₁)
            (sgUpdateFg u2 v2 f₂ g₂) (sgUpdateFg q2 r2' f₂ g₂) (b₂ :: t₂) (by simpa using hm)
          dsimp only [c1SgLoopRun]
          have hRnd : traceCommKind (c1SgRoundContTrace u1 v1 q1 r1'
                (sgLimb0 u1 v1 (f₁.getD 0 0#32) (f₁.getD 1 0#32) (g₁.getD 0 0#32) (g₁.getD 1 0#32))
                (sgLimb0 q1 r1' (f₁.getD 0 0#32) (f₁.getD 1 0#32) (g₁.getD 0 0#32)
                  (g₁.getD 1 0#32))) =
              traceCommKind (c1SgRoundContTrace u2 v2 q2 r2'
                (sgLimb0 u2 v2 (f₂.getD 0 0#32) (f₂.getD 1 0#32) (g₂.getD 0 0#32) (g₂.getD 1 0#32))
                (sgLimb0 q2 r2' (f₂.getD 0 0#32) (f₂.getD 1 0#32) (g₂.getD 0 0#32)
                  (g₂.getD 1 0#32))) ∧
              (c1SgRoundContTrace u1 v1 q1 r1'
                (sgLimb0 u1 v1 (f₁.getD 0 0#32) (f₁.getD 1 0#32) (g₁.getD 0 0#32) (g₁.getD 1 0#32))
                (sgLimb0 q1 r1' (f₁.getD 0 0#32) (f₁.getD 1 0#32) (g₁.getD 0 0#32)
                  (g₁.getD 1 0#32))).map Prod.fst =
              (c1SgRoundContTrace u2 v2 q2 r2'
                (sgLimb0 u2 v2 (f₂.getD 0 0#32) (f₂.getD 1 0#32) (g₂.getD 0 0#32) (g₂.getD 1 0#32))
                (sgLimb0 q2 r2' (f₂.getD 0 0#32) (f₂.getD 1 0#32) (g₂.getD 0 0#32)
                  (g₂.getD 1 0#32))).map Prod.fst := by
            simp only [c1SgRoundContTrace, traceCommKind_append, List.map_append,
              List.map_cons, List.map_nil]
            exact ⟨by simp [traceCommKind, bioIoCommKind], trivial⟩
          exact ⟨by rw [traceCommKind_append, traceCommKind_append, hRnd.1, hRec.1],
            by rw [List.map_append, List.map_append, hRnd.2, hRec.2]⟩

private theorem c1LoopIterTrace_ct (b₁ b₂ j : Nat) (y₁ y₂ : List (BitVec 32))
    (i₁ i₂ : C1IterInputs) (hy1 : y₁.length = 8) (hy2 : y₂.length = 8)
    (hv1 : i₁.Valid) (hv2 : i₂.Valid) :
    (c1IterNextY b₁ j y₁ i₁).length = 8 ∧ (c1IterNextY b₂ j y₂ i₂).length = 8 ∧
    traceCommKind (c1LoopIterTrace b₁ j y₁ i₁) = traceCommKind (c1LoopIterTrace b₂ j y₂ i₂) ∧
    ((c1LoopIterTrace b₁ j y₁ i₁).map Prod.fst).filter (!isAddSubCtPc 1 ·) =
      ((c1LoopIterTrace b₂ j y₂ i₂).map Prod.fst).filter (!isAddSubCtPc 1 ·) ∧
    (c1LoopIterTrace b₁ j y₁ i₁).length = (c1LoopIterTrace b₂ j y₂ i₂).length ∧
    (∀ pre rest₁ rest₂,
      ed3PicoCycles 1 ((c1MaddLoTailTrace i₁.gL).map Prod.fst ++ rest₁) =
        ed3PicoCycles 1 ((c1MaddLoTailTrace i₂.gL).map Prod.fst ++ rest₂) →
      ed3PicoCycles 1 (pre ++ (c1LoopIterTrace b₁ j y₁ i₁).map Prod.fst ++ rest₁) =
        ed3PicoCycles 1 (pre ++ (c1LoopIterTrace b₂ j y₂ i₂).map Prod.fst ++ rest₂)) := by
  rcases hv1 with ⟨ha1, hh'1, hf'1, hx1_1, hm0h1, hgH1, hx2_1, hm0l1, hgL1⟩
  rcases hv2 with ⟨ha2, hh'2, hf'2, hx1_2, hm0h2, hgH2, hx2_2, hm0l2, hgL2⟩
  have hch1 := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b₁ j
  have hcl1 := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b₁ j
  have hch2 := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b₂ j
  have hcl2 := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b₂ j
  have hb1 := (feMulWords_spec y₁ y₁ hy1 hy1).1
  have hb2 := (feMulWords_spec y₂ y₂ hy2 hy2).1
  have hg'1 := (pfSub8_mod ha1 hb1).1
  have hg'2 := (pfSub8_mod ha2 hb2).1
  have hy1_1 := (feMulWords_spec _ _ hg'1 hh'1).1
  have hy1_2 := (feMulWords_spec _ _ hg'2 hh'2).1
  have hz1_1 := (feMulWords_spec _ _ hf'1 hg'1).1
  have hz1_2 := (feMulWords_spec _ _ hf'2 hg'2).1
  have hm1h1 := (feMulWords_spec _ _
    (c1AddSubCtOut_length (combCmdWord ⟨1, by decide⟩ b₁ j).msb _ _ hy1_1 hx1_1)
    (c1TblWords_length _ hch1)).1
  have hm1h2 := (feMulWords_spec _ _
    (c1AddSubCtOut_length (combCmdWord ⟨1, by decide⟩ b₂ j).msb _ _ hy1_2 hx1_2)
    (c1TblWords_length _ hch2)).1
  have hhH1 : (c1MaddCoreOut (combCmdWord ⟨1, by decide⟩ b₁ j) _ i₁.x1 i₁.m0H).2.length = 8 :=
    c1AddSubCtOut_length (combCmdWord ⟨1, by decide⟩ b₁ j).msb _ _ hm1h1 hm0h1
  have hhH2 : (c1MaddCoreOut (combCmdWord ⟨1, by decide⟩ b₂ j) _ i₂.x1 i₂.m0H).2.length = 8 :=
    c1AddSubCtOut_length (combCmdWord ⟨1, by decide⟩ b₂ j).msb _ _ hm1h2 hm0h2
  have hy2_1 := (feMulWords_spec _ _ hgH1 hhH1).1
  have hy2_2 := (feMulWords_spec _ _ hgH2 hhH2).1
  have hm1l1 := (feMulWords_spec _ _
    (c1AddSubCtOut_length (combCmdWord ⟨0, by decide⟩ b₁ j).msb _ _ hy2_1 hx2_1)
    (c1TblWords_length _ hcl1)).1
  have hm1l2 := (feMulWords_spec _ _
    (c1AddSubCtOut_length (combCmdWord ⟨0, by decide⟩ b₂ j).msb _ _ hy2_2 hx2_2)
    (c1TblWords_length _ hcl2)).1
  have hhL1 : (c1MaddCoreOut (combCmdWord ⟨0, by decide⟩ b₁ j) _ i₁.x2 i₁.m0L).2.length = 8 :=
    c1AddSubCtOut_length (combCmdWord ⟨0, by decide⟩ b₁ j).msb _ _ hm1l1 hm0l1
  have hhL2 : (c1MaddCoreOut (combCmdWord ⟨0, by decide⟩ b₂ j) _ i₂.x2 i₂.m0L).2.length = 8 :=
    c1AddSubCtOut_length (combCmdWord ⟨0, by decide⟩ b₂ j).msb _ _ hm1l2 hm0l2
  let ch1 := combCmdWord ⟨1, by decide⟩ b₁ j
  let cl1 := combCmdWord ⟨0, by decide⟩ b₁ j
  let ch2 := combCmdWord ⟨1, by decide⟩ b₂ j
  let cl2 := combCmdWord ⟨0, by decide⟩ b₂ j
  let g'1 := pfSub8 i₁.aA (feMulWords y₁ y₁)
  let g'2 := pfSub8 i₂.aA (feMulWords y₂ y₂)
  let y1_1 := feMulWords g'1 i₁.h'
  let y1_2 := feMulWords g'2 i₂.h'
  let hH1 := (c1MaddCoreOut ch1 y1_1 i₁.x1 i₁.m0H).2
  let hH2 := (c1MaddCoreOut ch2 y1_2 i₂.x1 i₂.m0H).2
  let y2_1 := feMulWords i₁.gH hH1
  let y2_2 := feMulWords i₂.gH hH2
  have hPrePcs :
      (c1LoopW0Trace y₁ ++ [(0x0600#32, BioIoOp.pure)] ++
        feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ (feMulWords y₁ y₁) i₁.aA ++
        c1LoopW1Trace i₁.h' g'1 ch1 cl1 ++
        c1LoopW2Trace i₁.f' (feMulWords i₁.f' g'1) ch1 cl1 ++
        [(0x0632#32, BioIoOp.pure)]).map Prod.fst =
      (c1LoopW0Trace y₂ ++ [(0x0600#32, BioIoOp.pure)] ++
        feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ (feMulWords y₂ y₂) i₂.aA ++
        c1LoopW1Trace i₂.h' g'2 ch2 cl2 ++
        c1LoopW2Trace i₂.f' (feMulWords i₂.f' g'2) ch2 cl2 ++
        [(0x0632#32, BioIoOp.pure)]).map Prod.fst := by
    simp only [List.map_append]
    rw [c1LoopW0Trace_pcs_indep y₁ y₂ hy1 hy2, feSubBaFifoTr_pcs_indep _ _ _ _ _ _ hb1 ha1 hb2 ha2,
      c1LoopW1Trace_pcs_indep _ _ _ _ _ _ _ _ hh'1 hg'1 hh'2 hg'2,
      c1LoopW2Trace_pcs_indep _ _ _ _ _ _ _ _ hz1_1 hz1_2]
  have hMidPcs :
      (c1LoopW4Trace i₁.gH hH1 ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst =
      (c1LoopW4Trace i₂.gH hH2 ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst := by
    simp only [List.map_append]
    rw [c1LoopW4Trace_pcs_indep _ _ _ _ hgH1 hhH1 hgH2 hhH2]
  have hTailPcs := c1MaddLoTailTrace_pcs_indep i₁.gL i₂.gL
  refine ⟨(feMulWords_spec _ _ hgL1 hhL1).1, (feMulWords_spec _ _ hgL2 hhL2).1, ?_, ?_, ?_, ?_⟩
  · dsimp only [c1LoopIterTrace]
    simp only [traceCommKind_append]
    rw [traceCommKind_c1LoopW0 y₁ y₂ hy1 hy2,
      traceCommKind_feSubBaFifo_eq_add _ _ _ _ _ _ hb1 ha1 hb2 ha2,
      traceCommKind_feSubBaFifo_eq_add _ _ _ _ _ _ hb2 ha2 hb2 ha2,
      traceCommKind_c1LoopW1 _ _ _ _ _ _ _ _ hh'1 hg'1 hh'2 hg'2,
      traceCommKind_c1LoopW2 _ _ _ _ _ _ _ _ hf'1 hz1_1 hf'2 hz1_2,
      traceCommKind_c1MaddCore _ _ _ _ _ _ _ _ hch1 hch2 hy1_1 hx1_1 hm0h1 hy1_2 hx1_2 hm0h2,
      traceCommKind_c1LoopW4 _ _ _ _ hgH1 hhH1 hgH2 hhH2,
      traceCommKind_c1MaddCore _ _ _ _ _ _ _ _ hcl1 hcl2 hy2_1 hx2_1 hm0l1 hy2_2 hx2_2 hm0l2,
      traceCommKind_c1MaddLoTail _ _ hgL1 hgL2]
  · dsimp only [c1LoopIterTrace]
    simp only [List.map_append, List.filter_append]
    rw [filter_eq_of_pcs_eq (c1LoopW0Trace_pcs_indep y₁ y₂ hy1 hy2),
      filter_eq_of_pcs_eq (feSubBaFifoTr_pcs_indep _ _ _ _ _ _ hb1 ha1 hb2 ha2),
      filter_eq_of_pcs_eq (c1LoopW1Trace_pcs_indep _ _ _ _ _ _ _ _ hh'1 hg'1 hh'2 hg'2),
      filter_eq_of_pcs_eq (c1LoopW2Trace_pcs_indep _ _ _ _ _ _ _ _ hz1_1 hz1_2),
      c1MaddCoreTr_filtered_indep _ _ _ _ _ _ _ _ hch1 hch2 hy1_1 hx1_1 hm0h1 hy1_2 hx1_2 hm0h2,
      filter_eq_of_pcs_eq (c1LoopW4Trace_pcs_indep _ _ _ _ hgH1 hhH1 hgH2 hhH2),
      c1MaddCoreTr_filtered_indep _ _ _ _ _ _ _ _ hcl1 hcl2 hy2_1 hx2_1 hm0l1 hy2_2 hx2_2 hm0l2,
      filter_eq_of_pcs_eq hTailPcs]
  · dsimp only [c1LoopIterTrace]
    have hL1 := len_eq_of_pcs_eq hPrePcs
    have hL2 := len_eq_of_pcs_eq hMidPcs
    have hL3 := len_eq_of_pcs_eq hTailPcs
    have hM1 := c1MaddCoreTr_len_eq _ _ _ _ _ _ _ _ hch1 hch2 hy1_1 hx1_1 hm0h1 hy1_2 hx1_2 hm0h2
    have hM2 := c1MaddCoreTr_len_eq _ _ _ _ _ _ _ _ hcl1 hcl2 hy2_1 hx2_1 hm0l1 hy2_2 hx2_2 hm0l2
    dsimp only [ch1, cl1, ch2, cl2, g'1, g'2, y1_1, y1_2, hH1, hH2, y2_1, y2_2] at hL1 hL2
    simp only [List.length_append] at hL1 hL2 ⊢
    omega
  · intro pre rest₁ rest₂ hTailCyc
    have hM := ed3PicoCycles_c1MaddCore_congr
      ((c1LoopW4Trace i₁.gH hH1 ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst)
      ((c1LoopW4Trace i₂.gH hH2 ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst)
      ((c1MaddLoTailTrace i₁.gL).map Prod.fst ++ rest₁)
      ((c1MaddLoTailTrace i₂.gL).map Prod.fst ++ rest₂)
      cl1 cl2 y2_1 i₁.x2 i₁.m0L y2_2 i₂.x2 i₂.m0L
      hcl1 hcl2 hy2_1 hx2_1 hm0l1 hy2_2 hx2_2 hm0l2
      0x064e#32 (getLast?_map_append_pair _ _ _ _ _) (getLast?_map_append_pair _ _ _ _ _)
      (.inl c1_064e_is_jal) hMidPcs hTailCyc
    have hR := ed3PicoCycles_c1MaddCore_congr
      (pre ++ (c1LoopW0Trace y₁ ++ [(0x0600#32, BioIoOp.pure)] ++
        feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ (feMulWords y₁ y₁) i₁.aA ++
        c1LoopW1Trace i₁.h' g'1 ch1 cl1 ++
        c1LoopW2Trace i₁.f' (feMulWords i₁.f' g'1) ch1 cl1 ++
        [(0x0632#32, BioIoOp.pure)]).map Prod.fst)
      (pre ++ (c1LoopW0Trace y₂ ++ [(0x0600#32, BioIoOp.pure)] ++
        feSubBaFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ (feMulWords y₂ y₂) i₂.aA ++
        c1LoopW1Trace i₂.h' g'2 ch2 cl2 ++
        c1LoopW2Trace i₂.f' (feMulWords i₂.f' g'2) ch2 cl2 ++
        [(0x0632#32, BioIoOp.pure)]).map Prod.fst)
      ((c1LoopW4Trace i₁.gH hH1 ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst ++
        (c1MaddCoreTr cl1 y2_1 i₁.x2 i₁.m0L).map Prod.fst ++
        ((c1MaddLoTailTrace i₁.gL).map Prod.fst ++ rest₁))
      ((c1LoopW4Trace i₂.gH hH2 ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst ++
        (c1MaddCoreTr cl2 y2_2 i₂.x2 i₂.m0L).map Prod.fst ++
        ((c1MaddLoTailTrace i₂.gL).map Prod.fst ++ rest₂))
      ch1 ch2 y1_1 i₁.x1 i₁.m0H y1_2 i₂.x1 i₂.m0H
      hch1 hch2 hy1_1 hx1_1 hm0h1 hy1_2 hx1_2 hm0h2
      0x0632#32 (getLast?_append_map_singleton _ _ _ _) (getLast?_append_map_singleton _ _ _ _)
      (.inl c1_0632_is_jal) (congrArg (pre ++ ·) hPrePcs) hM
    dsimp only [c1LoopIterTrace]
    simpa only [List.map_append, List.append_assoc] using hR

private theorem c1LoopRun_ct (b₁ b₂ : Nat) (n : Nat) (y₁ y₂ : List (BitVec 32))
    (l₁ l₂ : List C1IterInputs) (hl1 : l₁.length = n) (hl2 : l₂.length = n)
    (hy1 : y₁.length = 8) (hy2 : y₂.length = 8)
    (hv1 : ∀ i ∈ l₁, i.Valid) (hv2 : ∀ i ∈ l₂, i.Valid) :
    (c1LoopRun b₁ y₁ l₁).2.length = 8 ∧ (c1LoopRun b₂ y₂ l₂).2.length = 8 ∧
    traceCommKind (c1LoopRun b₁ y₁ l₁).1 = traceCommKind (c1LoopRun b₂ y₂ l₂).1 ∧
    ((c1LoopRun b₁ y₁ l₁).1.map Prod.fst).filter (!isAddSubCtPc 1 ·) =
      ((c1LoopRun b₂ y₂ l₂).1.map Prod.fst).filter (!isAddSubCtPc 1 ·) ∧
    (c1LoopRun b₁ y₁ l₁).1.length = (c1LoopRun b₂ y₂ l₂).1.length ∧
    (∀ pre rest₁ rest₂, rest₁ = rest₂ →
      ed3PicoCycles 1 (pre ++ (c1LoopRun b₁ y₁ l₁).1.map Prod.fst ++ rest₁) =
        ed3PicoCycles 1 (pre ++ (c1LoopRun b₂ y₂ l₂).1.map Prod.fst ++ rest₂)) := by
  induction n generalizing y₁ y₂ l₁ l₂ with
  | zero =>
    cases l₁ with | cons _ _ => simp at hl1 | nil =>
    cases l₂ with | cons _ _ => simp at hl2 | nil =>
    refine ⟨hy1, hy2, rfl, rfl, rfl, fun pre rest₁ rest₂ hr => by subst hr; rfl⟩
  | succ k ih =>
    cases l₁ with | nil => simp at hl1 | cons a₁ r₁ =>
    cases l₂ with | nil => simp at hl2 | cons a₂ r₂ =>
    have hr1 : r₁.length = k := by simpa using hl1
    have hr2 : r₂.length = k := by simpa using hl2
    have hIt := c1LoopIterTrace_ct b₁ b₂ k y₁ y₂ a₁ a₂ hy1 hy2
      (hv1 _ (List.mem_cons_self ..)) (hv2 _ (List.mem_cons_self ..))
    have hRec := ih (c1IterNextY b₁ k y₁ a₁) (c1IterNextY b₂ k y₂ a₂) r₁ r₂
      hr1 hr2 hIt.1 hIt.2.1
      (fun x hx => hv1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hv2 x (List.mem_cons_of_mem _ hx))
    dsimp only [c1LoopRun]
    rw [hr1, hr2]
    refine ⟨hRec.1, hRec.2.1,
      by rw [traceCommKind_append, traceCommKind_append, hIt.2.2.1, hRec.2.2.1],
      by simp only [List.map_append, List.filter_append]; rw [hIt.2.2.2.1, hRec.2.2.2.1],
      by simp only [List.length_append]; omega, fun pre rest₁ rest₂ hr => ?_⟩
    simp only [List.map_append, List.append_assoc]
    have hTailEq := c1MaddLoTailTrace_pcs_indep a₁.gL a₂.gL
    have hSub := hRec.2.2.2.2.2 ((c1MaddLoTailTrace a₁.gL).map Prod.fst) rest₁ rest₂ hr
    have hSub2 : ed3PicoCycles 1 ((c1MaddLoTailTrace a₁.gL).map Prod.fst ++
          ((c1LoopRun b₁ (c1IterNextY b₁ k y₁ a₁) r₁).1.map Prod.fst ++ rest₁)) =
        ed3PicoCycles 1 ((c1MaddLoTailTrace a₂.gL).map Prod.fst ++
          ((c1LoopRun b₂ (c1IterNextY b₂ k y₂ a₂) r₂).1.map Prod.fst ++ rest₂)) := by
      rw [← hTailEq]; simpa only [List.append_assoc] using hSub
    simpa only [List.append_assoc] using hIt.2.2.2.2.2 pre _ _ hSub2

private theorem ed3CoreTrace_0 (rs : List (BitVec 32)) :
    ed3CoreTrace rs 0 = c0FullTrace rs (ed3Run rs).cmdHi21 (ed3Run rs).cmdLo21 (ed3Run rs).ypx21
      (ed3Run rs).x2Init (ed3Run rs).y2Init (ed3Run rs).m1Lo21 (ed3Run rs).fLo21
      (ed3Run rs).c0Iters c2ConstInv2Words (ed3Run rs).sgMats (ed3Run rs).fSign
      (ed3Run rs).yOut := rfl

private theorem ed3CoreTrace_1 (rs : List (BitVec 32)) :
    ed3CoreTrace rs 1 = c1FullTrace rs (ed3Run rs).ymx21 (ed3Run rs).y2Init (ed3Run rs).x2Init
      (ed3Run rs).m0Lo21 (ed3Run rs).gLo21 (ed3Run rs).c1Iters (ed3Run rs).zf (ed3Run rs).sgMats
      (ed3Run rs).zInv := rfl

private theorem ed3CoreTrace_2 (rs : List (BitVec 32)) :
    ed3CoreTrace rs 2 = c2FullTrace (ed3Run rs).cmdLo21 (ed3Run rs).eInit (ed3Run rs).hInit
      (ed3Run rs).c2Iters (ed3Run rs).sgNexts := rfl

private theorem sgUpdateDeBv_len8 (u v : BitVec 32) (d e : List (BitVec 32))
    (hd : d.length = 8) (he : e.length = 8) :
    (sgUpdateDeBv u v d e).length = 8 := by
  match d, hd, e, he with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem c0SgLoopRun_len8 (d e : List (BitVec 32)) (ms : List SgMat4)
    (hd : d.length = 8) (he : e.length = 8) : (c0SgLoopRun d e ms).2.length = 8 := by
  induction ms generalizing d e with
  | nil => exact hd
  | cons a rest ih =>
    rcases a with ⟨u, v, q, r⟩
    cases rest with
    | nil => exact sgUpdateDeBv_len8 u v d e hd he
    | cons _ _ => exact ih _ _ (sgUpdateDeBv_len8 u v d e hd he) (sgUpdateDeBv_len8 q r d e hd he)

private theorem c0FullTrace_ct_gen (rs₁ rs₂ : List (BitVec 32)) (d1 d2 : Ed3RunData)
    (h1 : rs₁.length = 8) (h2 : rs₂.length = 8)
    (hch1 : isC2TblCmd d1.cmdHi21) (hcl1 : isC2TblCmd d1.cmdLo21)
    (hypx1 : d1.ypx21.length = 8) (hx2I1 : d1.x2Init.length = 8) (hy2I1 : d1.y2Init.length = 8)
    (hm1_1 : d1.m1Lo21.length = 8) (hfL1 : d1.fLo21.length = 8)
    (hl0_1 : d1.c0Iters.length = 21) (ha0_1 : ∀ i ∈ d1.c0Iters, i.Valid)
    (hsgM1 : d1.sgMats.length = 20) (hyO1 : d1.yOut.length = 8)
    (hch2 : isC2TblCmd d2.cmdHi21) (hcl2 : isC2TblCmd d2.cmdLo21)
    (hypx2 : d2.ypx21.length = 8) (hx2I2 : d2.x2Init.length = 8) (hy2I2 : d2.y2Init.length = 8)
    (hm1_2 : d2.m1Lo21.length = 8) (hfL2 : d2.fLo21.length = 8)
    (hl0_2 : d2.c0Iters.length = 21) (ha0_2 : ∀ i ∈ d2.c0Iters, i.Valid)
    (hsgM2 : d2.sgMats.length = 20) (hyO2 : d2.yOut.length = 8) :
    let t1 := c0FullTrace rs₁ d1.cmdHi21 d1.cmdLo21 d1.ypx21 d1.x2Init d1.y2Init d1.m1Lo21
      d1.fLo21 d1.c0Iters c2ConstInv2Words d1.sgMats d1.fSign d1.yOut
    let t2 := c0FullTrace rs₂ d2.cmdHi21 d2.cmdLo21 d2.ypx21 d2.x2Init d2.y2Init d2.m1Lo21
      d2.fLo21 d2.c0Iters c2ConstInv2Words d2.sgMats d2.fSign d2.yOut
    traceCommKind t1 = traceCommKind t2 ∧
    (t1.map Prod.fst).filter (!isAddSubCtPc 0 ·) = (t2.map Prod.fst).filter (!isAddSubCtPc 0 ·) ∧
    ed3PicoCycles 0 (t1.map Prod.fst) = ed3PicoCycles 0 (t2.map Prod.fst) ∧
    t1.length ≤ t2.length + 172 := by
  have hE1 := (pfSub8_mod hypx1 (c0TblWords_length _ hch1)).1
  have hE2 := (pfSub8_mod hypx2 (c0TblWords_length _ hch2)).1
  have hM01 := (feMulWords_spec _ _ (c0AddSubCtOut_length d1.cmdLo21.msb _ _ hx2I1 hy2I1)
    (c0TblWords_length _ hcl1)).1
  have hM02 := (feMulWords_spec _ _ (c0AddSubCtOut_length d2.cmdLo21.msb _ _ hx2I2 hy2I2)
    (c0TblWords_length _ hcl2)).1
  have hELo1 : (c0MaddCoreOut d1.cmdLo21 d1.x2Init d1.y2Init d1.m1Lo21).2.length = 8 :=
    c0AddSubCtOut_length d1.cmdLo21.msb _ _ hM01 hm1_1
  have hELo2 : (c0MaddCoreOut d2.cmdLo21 d2.x2Init d2.y2Init d2.m1Lo21).2.length = 8 :=
    c0AddSubCtOut_length d2.cmdLo21.msb _ _ hM02 hm1_2
  have hx21_1 := (feMulWords_spec _ _ hfL1 hELo1).1
  have hx21_2 := (feMulWords_spec _ _ hfL2 hELo2).1
  have hLp := c0LoopRun_ct 21 _ _ d1.c0Iters d2.c0Iters hl0_1 hl0_2 hx21_1 hx21_2 ha0_1 ha0_2
  have hSg := c0SgLoopRun_ct (List.replicate 8 0#32) c2ConstInv2Words
    (List.replicate 8 0#32) c2ConstInv2Words d1.sgMats d2.sgMats (hsgM1.trans hsgM2.symm)
  have hd20_1 :=
    c0SgLoopRun_len8 (List.replicate 8 0#32) c2ConstInv2Words d1.sgMats rfl (by decide +kernel)
  have hd20_2 :=
    c0SgLoopRun_len8 (List.replicate 8 0#32) c2ConstInv2Words d2.sgMats rfl (by decide +kernel)
  have hP5 := c0Phase5Trace_ct _ _ d1.yOut _ _ d2.yOut d1.fSign d2.fSign
    hLp.1 hd20_1 hyO1 hLp.2.1 hd20_2 hyO2
  have hPrePcs :
      (c0StartPopFwdTrace rs₁ d1.cmdHi21 d1.cmdLo21 ++ [(0x0610#32, BioIoOp.pure)] ++
        feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (c0TblWords d1.cmdHi21) d1.ypx21 ++
        c0InitTailTrace (pfSub8 d1.ypx21 (c0TblWords d1.cmdHi21)) d1.x2Init ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst =
      (c0StartPopFwdTrace rs₂ d2.cmdHi21 d2.cmdLo21 ++ [(0x0610#32, BioIoOp.pure)] ++
        feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (c0TblWords d2.cmdHi21) d2.ypx21 ++
        c0InitTailTrace (pfSub8 d2.ypx21 (c0TblWords d2.cmdHi21)) d2.x2Init ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst := by
    simp only [List.map_append]
    rw [c0StartPopFwdTrace_pcs_indep rs₁ rs₂ _ _ _ _ h1 h2,
      feSubBaFifoTr_pcs_indep _ _ _ _ _ _ (c0TblWords_length _ hch1) hypx1
        (c0TblWords_length _ hch2) hypx2,
      c0InitTailTrace_pcs_indep _ _ _ _ hE1 hx2I1 hE2 hx2I2]
  have hTailPcs := c0MaddLoTailTrace_pcs_indep d1.fLo21 d2.fLo21
  let x1Fin := (c0LoopRun
    (feMulWords d1.fLo21 (c0MaddCoreOut d1.cmdLo21 d1.x2Init d1.y2Init d1.m1Lo21).2) d1.c0Iters).2
  let x2Fin := (c0LoopRun
    (feMulWords d2.fLo21 (c0MaddCoreOut d2.cmdLo21 d2.x2Init d2.y2Init d2.m1Lo21).2) d2.c0Iters).2
  let d1Fin := (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d1.sgMats).2
  let d2Fin := (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d2.sgMats).2
  have hPostPcs :
      (c0Phase4PrepTrace c2ConstInv2Words ++
        (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d1.sgMats).1 ++
        c0Phase5Trace x1Fin d1Fin d1.fSign d1.yOut).map Prod.fst =
      (c0Phase4PrepTrace c2ConstInv2Words ++
        (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d2.sgMats).1 ++
        c0Phase5Trace x2Fin d2Fin d2.fSign d2.yOut).map Prod.fst := by
    simp only [List.map_append]; rw [hSg.2, hP5.2]
  dsimp only [c0FullTrace, c0CombToPhase4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [traceCommKind_append]
    rw [traceCommKind_c0StartPopFwd rs₁ rs₂ _ _ _ _ h1 h2,
      traceCommKind_feSubBaFifo_eq_add _ _ _ _ _ _ (c0TblWords_length _ hch1) hypx1
        (c0TblWords_length _ hch2) hypx2,
      traceCommKind_feSubBaFifo_eq_add _ _ _ _ _ _ (c0TblWords_length _ hch2) hypx2
        (c0TblWords_length _ hch2) hypx2,
      traceCommKind_c0InitTail _ _ _ _ hE1 hx2I1 hE2 hx2I2,
      traceCommKind_c0MaddCore _ _ _ _ _ _ _ _ hcl1 hcl2 hx2I1 hy2I1 hm1_1 hx2I2 hy2I2 hm1_2,
      traceCommKind_c0MaddLoTail _ _ hfL1 hfL2, hLp.2.2.1, hSg.1, hP5.1]
  · simp only [List.map_append, List.filter_append]
    rw [filter_eq_of_pcs_eq (c0StartPopFwdTrace_pcs_indep rs₁ rs₂ _ _ _ _ h1 h2),
      filter_eq_of_pcs_eq (feSubBaFifoTr_pcs_indep _ _ _ _ _ _ (c0TblWords_length _ hch1) hypx1
        (c0TblWords_length _ hch2) hypx2),
      filter_eq_of_pcs_eq (c0InitTailTrace_pcs_indep _ _ _ _ hE1 hx2I1 hE2 hx2I2),
      c0MaddCoreTr_filtered_indep _ _ _ _ _ _ _ _ hcl1 hcl2 hx2I1 hy2I1 hm1_1 hx2I2 hy2I2 hm1_2,
      filter_eq_of_pcs_eq hTailPcs, hLp.2.2.2.1, filter_eq_of_pcs_eq hSg.2,
      filter_eq_of_pcs_eq hP5.2]
  · have hRest := hLp.2.2.2.2.2 ((c0MaddLoTailTrace d1.fLo21).map Prod.fst) _ _ hPostPcs
    have hRest' : ed3PicoCycles 0
        ((c0MaddLoTailTrace d1.fLo21).map Prod.fst ++
          (c0LoopRun
            (feMulWords d1.fLo21 (c0MaddCoreOut d1.cmdLo21 d1.x2Init d1.y2Init d1.m1Lo21).2)
            d1.c0Iters).1.map Prod.fst ++
          (c0Phase4PrepTrace c2ConstInv2Words ++
            (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d1.sgMats).1 ++
            c0Phase5Trace x1Fin d1Fin d1.fSign d1.yOut).map Prod.fst) =
        ed3PicoCycles 0
          ((c0MaddLoTailTrace d2.fLo21).map Prod.fst ++
            (c0LoopRun
              (feMulWords d2.fLo21 (c0MaddCoreOut d2.cmdLo21 d2.x2Init d2.y2Init d2.m1Lo21).2)
              d2.c0Iters).1.map Prod.fst ++
            (c0Phase4PrepTrace c2ConstInv2Words ++
              (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d2.sgMats).1 ++
              c0Phase5Trace x2Fin d2Fin d2.fSign d2.yOut).map Prod.fst) := by
      rw [← hTailPcs]; exact hRest
    have hS := ed3PicoCycles_c0MaddCore_congr
      ((c0StartPopFwdTrace rs₁ d1.cmdHi21 d1.cmdLo21 ++ [(0x0610#32, BioIoOp.pure)] ++
        feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (c0TblWords d1.cmdHi21) d1.ypx21 ++
        c0InitTailTrace (pfSub8 d1.ypx21 (c0TblWords d1.cmdHi21)) d1.x2Init ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst)
      ((c0StartPopFwdTrace rs₂ d2.cmdHi21 d2.cmdLo21 ++ [(0x0610#32, BioIoOp.pure)] ++
        feSubBaFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ (c0TblWords d2.cmdHi21) d2.ypx21 ++
        c0InitTailTrace (pfSub8 d2.ypx21 (c0TblWords d2.cmdHi21)) d2.x2Init ++
        [(0x0672#32, BioIoOp.pure), (0x0674#32, BioIoOp.pure)]).map Prod.fst)
      _ _ d1.cmdLo21 d2.cmdLo21 d1.x2Init d1.y2Init d1.m1Lo21 d2.x2Init d2.y2Init d2.m1Lo21
      hcl1 hcl2 hx2I1 hy2I1 hm1_1 hx2I2 hy2I2 hm1_2
      0x0674#32 (getLast?_map_append_pair _ _ _ _ _) (getLast?_map_append_pair _ _ _ _ _)
      (.inl c0_0674_is_jal) hPrePcs hRest'
    simpa only [List.map_append, List.append_assoc] using hS
  · have hLPre := len_eq_of_pcs_eq hPrePcs
    have hLTail := len_eq_of_pcs_eq hTailPcs
    have hLPost := len_eq_of_pcs_eq hPostPcs
    have hLM := c0MaddCoreTr_len_le _ _ _ _ _ _ _ _ hcl1 hcl2 hx2I1 hy2I1 hm1_1 hx2I2 hy2I2 hm1_2
    dsimp only [x1Fin, x2Fin, d1Fin, d2Fin] at hLPost
    simp only [List.length_append] at hLPre hLPost ⊢
    have hLpLen := hLp.2.2.2.2.1
    omega

private theorem c1FullTrace_ct_gen (rs₁ rs₂ : List (BitVec 32)) (d1 d2 : Ed3RunData)
    (h1 : rs₁.length = 8) (h2 : rs₂.length = 8)
    (hymx1 : d1.ymx21.length = 8) (hx2I1 : d1.x2Init.length = 8) (hy2I1 : d1.y2Init.length = 8)
    (hm0_1 : d1.m0Lo21.length = 8) (hgL1 : d1.gLo21.length = 8)
    (hl1_1 : d1.c1Iters.length = 21) (ha1_1 : ∀ i ∈ d1.c1Iters, i.Valid)
    (hzf1 : d1.zf.length = 8) (hsgM1 : d1.sgMats.length = 20) (hzI1 : d1.zInv.length = 8)
    (hymx2 : d2.ymx21.length = 8) (hx2I2 : d2.x2Init.length = 8) (hy2I2 : d2.y2Init.length = 8)
    (hm0_2 : d2.m0Lo21.length = 8) (hgL2 : d2.gLo21.length = 8)
    (hl1_2 : d2.c1Iters.length = 21) (ha1_2 : ∀ i ∈ d2.c1Iters, i.Valid)
    (hzf2 : d2.zf.length = 8) (hsgM2 : d2.sgMats.length = 20) (hzI2 : d2.zInv.length = 8) :
    let t1 := c1FullTrace rs₁ d1.ymx21 d1.y2Init d1.x2Init d1.m0Lo21 d1.gLo21 d1.c1Iters
      d1.zf d1.sgMats d1.zInv
    let t2 := c1FullTrace rs₂ d2.ymx21 d2.y2Init d2.x2Init d2.m0Lo21 d2.gLo21 d2.c1Iters
      d2.zf d2.sgMats d2.zInv
    traceCommKind t1 = traceCommKind t2 ∧
    (t1.map Prod.fst).filter (!isAddSubCtPc 1 ·) = (t2.map Prod.fst).filter (!isAddSubCtPc 1 ·) ∧
    ed3PicoCycles 1 (t1.map Prod.fst) = ed3PicoCycles 1 (t2.map Prod.fst) ∧
    t1.length = t2.length := by
  let b1 := combBits 264 (oddAdjustL (limbs32Val rs₁))
  let b2 := combBits 264 (oddAdjustL (limbs32Val rs₂))
  have hch1' := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b1 21
  have hcl1' := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b1 21
  have hch2' := combCmdWord_isC2TblCmd ⟨1, by decide⟩ b2 21
  have hcl2' := combCmdWord_isC2TblCmd ⟨0, by decide⟩ b2 21
  have hH1 := (pfAdd8_mod (c1TblWords_length _ hch1') hymx1).1
  have hH2 := (pfAdd8_mod (c1TblWords_length _ hch2') hymx2).1
  have hM11 := (feMulWords_spec _ _
    (c1AddSubCtOut_length (combCmdWord ⟨0, by decide⟩ b1 21).msb _ _ hy2I1 hx2I1)
    (c1TblWords_length _ hcl1')).1
  have hM12 := (feMulWords_spec _ _
    (c1AddSubCtOut_length (combCmdWord ⟨0, by decide⟩ b2 21).msb _ _ hy2I2 hx2I2)
    (c1TblWords_length _ hcl2')).1
  have hHLo1 :
      (c1MaddCoreOut (combCmdWord ⟨0, by decide⟩ b1 21) d1.y2Init d1.x2Init d1.m0Lo21).2.length =
        8 :=
    c1AddSubCtOut_length (combCmdWord ⟨0, by decide⟩ b1 21).msb _ _ hM11 hm0_1
  have hHLo2 :
      (c1MaddCoreOut (combCmdWord ⟨0, by decide⟩ b2 21) d2.y2Init d2.x2Init d2.m0Lo21).2.length =
        8 :=
    c1AddSubCtOut_length (combCmdWord ⟨0, by decide⟩ b2 21).msb _ _ hM12 hm0_2
  have hy21_1 := (feMulWords_spec _ _ hgL1 hHLo1).1
  have hy21_2 := (feMulWords_spec _ _ hgL2 hHLo2).1
  have hLp := c1LoopRun_ct b1 b2 21 _ _ d1.c1Iters d2.c1Iters hl1_1 hl1_2 hy21_1 hy21_2 ha1_1 ha1_2
  have hSg := c1SgLoopRun_ct c1Phase4FInitWords (d1.zf ++ [0#32])
    c1Phase4FInitWords (d2.zf ++ [0#32]) d1.sgMats d2.sgMats (hsgM1.trans hsgM2.symm)
  have hYout1 := (feMulWords_spec _ _ hLp.1 hzI1).1
  have hYout2 := (feMulWords_spec _ _ hLp.2.1 hzI2).1
  have hPrePcs :
      (c1StartOddCmdsTrace rs₁ (combCmdWord ⟨1, by decide⟩ b1 21)
          (combCmdWord ⟨0, by decide⟩ b1 21) ++
        [(0x05e4#32, BioIoOp.pure)] ++
        feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩
          (c1TblWords (combCmdWord ⟨1, by decide⟩ b1 21)) d1.ymx21 ++
        c1InitTailTrace (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b1 21)) d1.ymx21)
          d1.y2Init ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst =
      (c1StartOddCmdsTrace rs₂ (combCmdWord ⟨1, by decide⟩ b2 21)
          (combCmdWord ⟨0, by decide⟩ b2 21) ++
        [(0x05e4#32, BioIoOp.pure)] ++
        feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩
          (c1TblWords (combCmdWord ⟨1, by decide⟩ b2 21)) d2.ymx21 ++
        c1InitTailTrace (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b2 21)) d2.ymx21)
          d2.y2Init ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst := by
    simp only [List.map_append]
    rw [c1StartOddCmdsTrace_pcs_indep rs₁ rs₂ _ _ _ _ h1 h2,
      feAddFifoTr_pcs_indep _ _ _ _ _ _ (c1TblWords_length _ hch1') hymx1
        (c1TblWords_length _ hch2') hymx2,
      c1InitTailTrace_pcs_indep _ _ _ _ hH1 hy2I1 hH2 hy2I2]
  have hTailPcs := c1MaddLoTailTrace_pcs_indep d1.gLo21 d2.gLo21
  let y1Fin := (c1LoopRun b1
    (feMulWords d1.gLo21
      (c1MaddCoreOut (combCmdWord ⟨0, by decide⟩ b1 21) d1.y2Init d1.x2Init d1.m0Lo21).2)
    d1.c1Iters).2
  let y2Fin := (c1LoopRun b2
    (feMulWords d2.gLo21
      (c1MaddCoreOut (combCmdWord ⟨0, by decide⟩ b2 21) d2.y2Init d2.x2Init d2.m0Lo21).2)
    d2.c1Iters).2
  have hPostPcs :
      (c1Phase4PrepTrace d1.zf ++
        (c1SgLoopRun c1Phase4FInitWords (d1.zf ++ [0#32]) d1.sgMats).1 ++
        c1Phase5Trace d1.zInv (feMulWords y1Fin d1.zInv)).map Prod.fst =
      (c1Phase4PrepTrace d2.zf ++
        (c1SgLoopRun c1Phase4FInitWords (d2.zf ++ [0#32]) d2.sgMats).1 ++
        c1Phase5Trace d2.zInv (feMulWords y2Fin d2.zInv)).map Prod.fst := by
    simp only [List.map_append]
    rw [c1Phase4PrepTrace_pcs_indep _ _ hzf1 hzf2, hSg.2,
      c1Phase5Trace_pcs_indep _ _ _ _ hzI1 hYout1 hzI2 hYout2]
  dsimp only [c1FullTrace, c1CombToPhase4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [traceCommKind_append]
    rw [traceCommKind_c1StartOddCmds rs₁ rs₂ _ _ _ _ h1 h2,
      traceCommKind_feAddFifo _ _ _ _ _ _ (c1TblWords_length _ hch1') hymx1
        (c1TblWords_length _ hch2') hymx2,
      traceCommKind_c1InitTail _ _ _ _ hH1 hy2I1 hH2 hy2I2,
      traceCommKind_c1MaddCore _ _ _ _ _ _ _ _ hcl1' hcl2' hy2I1 hx2I1 hm0_1 hy2I2 hx2I2 hm0_2,
      traceCommKind_c1MaddLoTail _ _ hgL1 hgL2, hLp.2.2.1,
      traceCommKind_c1Phase4Prep _ _ hzf1 hzf2, hSg.1,
      traceCommKind_c1Phase5 _ _ _ _ hzI1 hYout1 hzI2 hYout2]
  · simp only [List.map_append, List.filter_append]
    rw [filter_eq_of_pcs_eq (c1StartOddCmdsTrace_pcs_indep rs₁ rs₂ _ _ _ _ h1 h2),
      filter_eq_of_pcs_eq (feAddFifoTr_pcs_indep _ _ _ _ _ _ (c1TblWords_length _ hch1') hymx1
        (c1TblWords_length _ hch2') hymx2),
      filter_eq_of_pcs_eq (c1InitTailTrace_pcs_indep _ _ _ _ hH1 hy2I1 hH2 hy2I2),
      c1MaddCoreTr_filtered_indep _ _ _ _ _ _ _ _ hcl1' hcl2' hy2I1 hx2I1 hm0_1 hy2I2 hx2I2 hm0_2,
      filter_eq_of_pcs_eq hTailPcs, hLp.2.2.2.1,
      filter_eq_of_pcs_eq (c1Phase4PrepTrace_pcs_indep _ _ hzf1 hzf2),
      filter_eq_of_pcs_eq hSg.2,
      filter_eq_of_pcs_eq (c1Phase5Trace_pcs_indep _ _ _ _ hzI1 hYout1 hzI2 hYout2)]
  · have hRest := hLp.2.2.2.2.2 ((c1MaddLoTailTrace d1.gLo21).map Prod.fst) _ _ hPostPcs
    have hRest' : ed3PicoCycles 1
        ((c1MaddLoTailTrace d1.gLo21).map Prod.fst ++
          (c1LoopRun b1
            (feMulWords d1.gLo21
              (c1MaddCoreOut (combCmdWord ⟨0, by decide⟩ b1 21) d1.y2Init d1.x2Init d1.m0Lo21).2)
            d1.c1Iters).1.map Prod.fst ++
          (c1Phase4PrepTrace d1.zf ++
            (c1SgLoopRun c1Phase4FInitWords (d1.zf ++ [0#32]) d1.sgMats).1 ++
            c1Phase5Trace d1.zInv (feMulWords y1Fin d1.zInv)).map Prod.fst) =
        ed3PicoCycles 1
          ((c1MaddLoTailTrace d2.gLo21).map Prod.fst ++
            (c1LoopRun b2
              (feMulWords d2.gLo21
                (c1MaddCoreOut (combCmdWord ⟨0, by decide⟩ b2 21) d2.y2Init d2.x2Init d2.m0Lo21).2)
              d2.c1Iters).1.map Prod.fst ++
            (c1Phase4PrepTrace d2.zf ++
              (c1SgLoopRun c1Phase4FInitWords (d2.zf ++ [0#32]) d2.sgMats).1 ++
              c1Phase5Trace d2.zInv (feMulWords y2Fin d2.zInv)).map Prod.fst) := by
      rw [← hTailPcs]; exact hRest
    have hS := ed3PicoCycles_c1MaddCore_congr
      ((c1StartOddCmdsTrace rs₁ (combCmdWord ⟨1, by decide⟩ b1 21)
          (combCmdWord ⟨0, by decide⟩ b1 21) ++
        [(0x05e4#32, BioIoOp.pure)] ++
        feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩
          (c1TblWords (combCmdWord ⟨1, by decide⟩ b1 21)) d1.ymx21 ++
        c1InitTailTrace (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b1 21)) d1.ymx21)
          d1.y2Init ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst)
      ((c1StartOddCmdsTrace rs₂ (combCmdWord ⟨1, by decide⟩ b2 21)
          (combCmdWord ⟨0, by decide⟩ b2 21) ++
        [(0x05e4#32, BioIoOp.pure)] ++
        feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩
          (c1TblWords (combCmdWord ⟨1, by decide⟩ b2 21)) d2.ymx21 ++
        c1InitTailTrace (pfAdd8 (c1TblWords (combCmdWord ⟨1, by decide⟩ b2 21)) d2.ymx21)
          d2.y2Init ++
        [(0x064c#32, BioIoOp.pure), (0x064e#32, BioIoOp.pure)]).map Prod.fst)
      _ _ (combCmdWord ⟨0, by decide⟩ b1 21) (combCmdWord ⟨0, by decide⟩ b2 21)
      d1.y2Init d1.x2Init d1.m0Lo21 d2.y2Init d2.x2Init d2.m0Lo21
      hcl1' hcl2' hy2I1 hx2I1 hm0_1 hy2I2 hx2I2 hm0_2
      0x064e#32 (getLast?_map_append_pair _ _ _ _ _) (getLast?_map_append_pair _ _ _ _ _)
      (.inl c1_064e_is_jal) hPrePcs hRest'
    simpa only [List.map_append, List.append_assoc] using hS
  · have hLPre := len_eq_of_pcs_eq hPrePcs
    have hLTail := len_eq_of_pcs_eq hTailPcs
    have hLPost := len_eq_of_pcs_eq hPostPcs
    have hLM := c1MaddCoreTr_len_eq _ _ _ _ _ _ _ _ hcl1' hcl2' hy2I1 hx2I1 hm0_1 hy2I2 hx2I2 hm0_2
    have hLpLen := hLp.2.2.2.2.1
    dsimp only [b1, b2, y1Fin, y2Fin] at hLPre hLPost hLM hLpLen
    simp only [List.length_append] at hLPre hLPost ⊢
    omega

@[expose] public section

/-! ## 4. Public Constant-Time & Bound Theorems for `ed3CoreTrace` -/

/-- Canonical fixed zero 8-word scalar used to anchor secret-independent CT constants. -/
def ed3RefScalar : List (BitVec 32) := List.replicate 8 0#32

theorem ed3RefScalar_length : ed3RefScalar.length = 8 := rfl

/-- Parametric constant-length schedule upper bound anchored at scalar `rs`. -/
noncomputable def ed3SchedBoundOf (rs : List (BitVec 32)) : Nat :=
  (ed3CoreTrace rs 0).length +
  (ed3CoreTrace rs 1).length +
  (ed3CoreTrace rs 2).length + 172

/-- Uniform constant-length padded schedule upper bound across all 256-bit secret scalars. -/
noncomputable def ed3SchedBound : Nat := ed3SchedBoundOf ed3RefScalar

/-- **Full-Trace CT Bundle for `ed3CoreTrace rs c`:**
For any two 8-word scalars `rs₁, rs₂`:
1. `traceCommKind` is identical on all 3 cores,
2. Core 2 retired PCs are identical,
3. Filtered retired PCs outside `isAddSubCtPc c` are identical on all 3 cores,
4. PicoRV32 RTL cycles (`ed3PicoCycles c`) are identical on all 3 cores, and
5. `(ed3CoreTrace rs₁ 0).length + (ed3CoreTrace rs₁ 1).length + (ed3CoreTrace rs₁ 2).length
    ≤ ed3SchedBound`. -/
theorem ed3CoreTrace_ct_all (rs₁ rs₂ : List (BitVec 32))
    (h1 : rs₁.length = 8) (h2 : rs₂.length = 8) :
    (∀ c : Fin 3, traceCommKind (ed3CoreTrace rs₁ c) = traceCommKind (ed3CoreTrace rs₂ c)) ∧
    ((ed3CoreTrace rs₁ 2).map Prod.fst = (ed3CoreTrace rs₂ 2).map Prod.fst) ∧
    (∀ c : Fin 3,
      ((ed3CoreTrace rs₁ c).map Prod.fst).filter (!isAddSubCtPc c ·) =
        ((ed3CoreTrace rs₂ c).map Prod.fst).filter (!isAddSubCtPc c ·)) ∧
    (∀ c : Fin 3,
      ed3PicoCycles c ((ed3CoreTrace rs₁ c).map Prod.fst) =
        ed3PicoCycles c ((ed3CoreTrace rs₂ c).map Prod.fst)) ∧
    (ed3CoreTrace rs₁ 0).length ≤ (ed3CoreTrace rs₂ 0).length + 172 ∧
    (ed3CoreTrace rs₁ 1).length = (ed3CoreTrace rs₂ 1).length ∧
    (ed3CoreTrace rs₁ 2).length = (ed3CoreTrace rs₂ 2).length := by
  have hV1 := ed3Run_valid_all rs₁ h1
  have hV2 := ed3Run_valid_all rs₂ h2
  rcases hV1 with ⟨hch1, hcl1, hymx1, hypx1, heI1, hhI1, hx2I1, hy2I1, hm0_1, hm1_1, hfL1, hgL1,
    hl0_1, hl1_1, hl2_1, ha0_1, ha1_1, ha2_1, hxF1, hyF1, _, hzf1, hsgM1, hsgN1, _, hzI1, hyO1, _⟩
  rcases hV2 with ⟨hch2, hcl2, hymx2, hypx2, heI2, hhI2, hx2I2, hy2I2, hm0_2, hm1_2, hfL2, hgL2,
    hl0_2, hl1_2, hl2_2, ha0_2, ha1_2, ha2_2, hxF2, hyF2, _, hzf2, hsgM2, hsgN2, _, hzI2, hyO2, _⟩
  have hC2Pcs : (ed3CoreTrace rs₁ 2).map Prod.fst = (ed3CoreTrace rs₂ 2).map Prod.fst := by
    rw [ed3CoreTrace_2 rs₁, ed3CoreTrace_2 rs₂]
    exact c2FullTrace_pcs_indep _ _ _ _ _ _ _ _ _ _
      hcl1 hcl2 heI1 hhI1 heI2 hhI2 hl2_1 hl2_2 ha2_1 ha2_2 (hsgN1.trans hsgN2.symm)
  have hC2Comm : traceCommKind (ed3CoreTrace rs₁ 2) = traceCommKind (ed3CoreTrace rs₂ 2) := by
    rw [ed3CoreTrace_2 rs₁, ed3CoreTrace_2 rs₂]
    exact traceCommKind_c2FullTrace _ _ _ _ _ _ _ _ _ _
      hcl1 hcl2 heI1 hhI1 heI2 hhI2 hl2_1 hl2_2 ha2_1 ha2_2 (hsgN1.trans hsgN2.symm)
  have hC0 : traceCommKind (ed3CoreTrace rs₁ 0) = traceCommKind (ed3CoreTrace rs₂ 0) ∧
      ((ed3CoreTrace rs₁ 0).map Prod.fst).filter (!isAddSubCtPc 0 ·) =
        ((ed3CoreTrace rs₂ 0).map Prod.fst).filter (!isAddSubCtPc 0 ·) ∧
      ed3PicoCycles 0 ((ed3CoreTrace rs₁ 0).map Prod.fst) =
        ed3PicoCycles 0 ((ed3CoreTrace rs₂ 0).map Prod.fst) ∧
      (ed3CoreTrace rs₁ 0).length ≤ (ed3CoreTrace rs₂ 0).length + 172 := by
    rw [ed3CoreTrace_0 rs₁, ed3CoreTrace_0 rs₂]
    exact c0FullTrace_ct_gen rs₁ rs₂ (ed3Run rs₁) (ed3Run rs₂) h1 h2 hch1 hcl1 hypx1 hx2I1 hy2I1
      hm1_1 hfL1 hl0_1 ha0_1 hsgM1 hyO1 hch2 hcl2 hypx2 hx2I2 hy2I2 hm1_2 hfL2 hl0_2 ha0_2
      hsgM2 hyO2
  have hC1 : traceCommKind (ed3CoreTrace rs₁ 1) = traceCommKind (ed3CoreTrace rs₂ 1) ∧
      ((ed3CoreTrace rs₁ 1).map Prod.fst).filter (!isAddSubCtPc 1 ·) =
        ((ed3CoreTrace rs₂ 1).map Prod.fst).filter (!isAddSubCtPc 1 ·) ∧
      ed3PicoCycles 1 ((ed3CoreTrace rs₁ 1).map Prod.fst) =
        ed3PicoCycles 1 ((ed3CoreTrace rs₂ 1).map Prod.fst) ∧
      (ed3CoreTrace rs₁ 1).length = (ed3CoreTrace rs₂ 1).length := by
    rw [ed3CoreTrace_1 rs₁, ed3CoreTrace_1 rs₂]
    exact c1FullTrace_ct_gen rs₁ rs₂ (ed3Run rs₁) (ed3Run rs₂) h1 h2 hymx1 hx2I1 hy2I1 hm0_1 hgL1
      hl1_1 ha1_1 hzf1 hsgM1 hzI1 hymx2 hx2I2 hy2I2 hm0_2 hgL2 hl1_2 ha1_2 hzf2 hsgM2 hzI2
  have hFin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := fun ⟨cv, hcv⟩ => by
    match cv, hcv with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr rfl)
  refine ⟨fun c => ?_, hC2Pcs, fun c => ?_, fun c => ?_, hC0.2.2.2, hC1.2.2.2,
    len_eq_of_pcs_eq hC2Pcs⟩
  · rcases hFin3 c with rfl | rfl | rfl
    · exact hC0.1
    · exact hC1.1
    · exact hC2Comm
  · rcases hFin3 c with rfl | rfl | rfl
    · exact hC0.2.1
    · exact hC1.2.1
    · exact congrArg (List.filter (!isAddSubCtPc 2 ·)) hC2Pcs
  · rcases hFin3 c with rfl | rfl | rfl
    · exact hC0.2.2.1
    · exact hC1.2.2.1
    · exact congrArg (ed3PicoCycles 2) hC2Pcs

private theorem nat_add3_le_eq {x0 x1 x2 a0 a1 a2 : Nat}
    (h0 : x0 ≤ a0 + 172) (h1 : x1 = a1) (h2 : x2 = a2) :
    x0 + x1 + x2 ≤ a0 + a1 + a2 + 172 := by omega

private theorem ed3CoreTrace_sum_len_le_aux (rs₁ rs₂ : List (BitVec 32))
    (h1 : rs₁.length = 8) (h2 : rs₂.length = 8) :
    (ed3CoreTrace rs₁ 0).length + (ed3CoreTrace rs₁ 1).length + (ed3CoreTrace rs₁ 2).length ≤
      ed3SchedBoundOf rs₂ :=
  let ⟨_, _, _, _, h0, h1', h2'⟩ := ed3CoreTrace_ct_all rs₁ rs₂ h1 h2
  nat_add3_le_eq h0 h1' h2'

/-- Total 3-core instruction count is uniformly bounded by `ed3SchedBound`. -/
theorem ed3CoreTrace_sum_len_le (rs : List (BitVec 32)) (hr : rs.length = 8) :
    (ed3CoreTrace rs 0).length + (ed3CoreTrace rs 1).length + (ed3CoreTrace rs 2).length ≤
      ed3SchedBound :=
  ed3CoreTrace_sum_len_le_aux rs ed3RefScalar hr ed3RefScalar_length

private theorem noHalt_feAddFifo (pf qf : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    ∀ op ∈ ioOfTrace (feAddFifoTr pf qf a b), op ≠ .halt := by
  rw [ioOfTrace_feAddFifo pf qf a b ha hb]
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => simp

private theorem noHalt_feSubBaFifo (pf qf : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    ∀ op ∈ ioOfTrace (feSubBaFifoTr pf qf a b), op ≠ .halt := by
  rw [ioOfTrace_feSubBaFifo pf qf a b ha hb]
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => simp

private theorem noHalt_append {a b : List (BitVec 32 × BioIoOp)}
    (ha : ∀ e ∈ a, e.2 ≠ .halt)
    (hb : ∀ k (hk : k < b.length), (b[k]'hk).2 = .halt → k + 1 = b.length) :
    ∀ k (hk : k < (a ++ b).length), ((a ++ b)[k]'hk).2 = .halt → k + 1 = (a ++ b).length := by
  intro k hk hH
  by_cases hlt : k < a.length
  · rw [List.getElem_append_left hlt] at hH
    exact absurd hH (ha _ (List.getElem_mem hlt))
  · rw [List.getElem_append_right (by omega)] at hH
    have := hb (k - a.length) (by simp at hk; omega) hH
    simp only [List.length_append]
    omega

private theorem c0PackOutHalt_halt_last (outWs : List (BitVec 32)) (hoL : outWs.length = 8) :
    ∀ k (hk : k < (c0PackOutHaltTrace outWs).length),
      ((c0PackOutHaltTrace outWs)[k]'hk).2 = .halt →
      k + 1 = (c0PackOutHaltTrace outWs).length := by
  let pre := pureOffsTrace 0 [0x0722, 0x0724, 0x0726, 0x0728, 0x072a] ++
    [(BitVec.ofNat 32 0x072c, .readClk), (BitVec.ofNat 32 0x072e, BioIoOp.pure),
     (BitVec.ofNat 32 0x0730, BioIoOp.pure), (BitVec.ofNat 32 0x0732, BioIoOp.pure)] ++
    fifoPush2xTrace 0x0596 ⟨2, by decide⟩ outWs ++
    [(BitVec.ofNat 32 0x0734, .fifoPushAny ⟨3, by decide⟩)]
  have hSplit : c0PackOutHaltTrace outWs = pre ++ [(BitVec.ofNat 32 0x0736, .halt)] := by
    simp only [c0PackOutHaltTrace, pre, List.append_assoc, List.cons_append, List.nil_append]
  rw [hSplit]
  refine noHalt_append ?_ (fun k hk _ => by simp only [List.length_singleton] at hk ⊢; omega)
  intro e he hh
  have hMem : e.2 ∈ ioOfTrace pre := by
    simp only [ioOfTrace, List.mem_filter, List.mem_map]
    exact ⟨⟨e, he, rfl⟩, by rw [hh]; rfl⟩
  simp only [pre, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_fifoPush2x _ _ outWs hoL,
    ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with ⟨_, _, heq⟩ | heq
  · rw [hh] at heq; cases heq
  · rw [hh] at heq; cases heq

private theorem c0FullTrace_halt_last_gen (rs : List (BitVec 32)) (d : Ed3RunData)
    (hr : rs.length = 8) (hch : isC2TblCmd d.cmdHi21) (hcl : isC2TblCmd d.cmdLo21)
    (hypx : d.ypx21.length = 8) (hx2I : d.x2Init.length = 8) (hy2I : d.y2Init.length = 8)
    (hm1 : d.m1Lo21.length = 8) (hfL : d.fLo21.length = 8) (hl0 : d.c0Iters.length = 21)
    (ha0 : ∀ i ∈ d.c0Iters, i.Valid) (hyOut : d.yOut.length = 8) :
    let tr := c0FullTrace rs d.cmdHi21 d.cmdLo21 d.ypx21 d.x2Init d.y2Init d.m1Lo21
      d.fLo21 d.c0Iters c2ConstInv2Words d.sgMats d.fSign d.yOut
    ∀ k (hk : k < tr.length), (tr[k]'hk).2 = .halt → k + 1 = tr.length := by
  have hEnd : ∃ pre outWs, outWs.length = 8 ∧
      c0FullTrace rs d.cmdHi21 d.cmdLo21 d.ypx21 d.x2Init d.y2Init d.m1Lo21
        d.fLo21 d.c0Iters c2ConstInv2Words d.sgMats d.fSign d.yOut =
        pre ++ c0PackOutHaltTrace outWs ∧
      (∀ e ∈ pre, e.2 ≠ .halt) := by
    have hNeHaltComm : ∀ (tr : List (BitVec 32 × BioIoOp)),
        (∀ op ∈ ioOfTrace tr, op ≠ .halt) → ∀ e ∈ tr, e.2 ≠ .halt := by
      intro tr hio e he hh
      have hMem : e.2 ∈ ioOfTrace tr := by
        simp only [ioOfTrace, List.mem_filter, List.mem_map]
        exact ⟨⟨e, he, rfl⟩, by rw [hh]; rfl⟩
      exact hio _ hMem hh
    have hE := (pfSub8_mod hypx (c0TblWords_length _ hch)).1
    have hM0 := (feMulWords_spec _ _ (c0AddSubCtOut_length d.cmdLo21.msb _ _ hx2I hy2I)
      (c0TblWords_length _ hcl)).1
    have hELo : (c0MaddCoreOut d.cmdLo21 d.x2Init d.y2Init d.m1Lo21).2.length = 8 :=
      c0AddSubCtOut_length d.cmdLo21.msb _ _ hM0 hm1
    have hx21 := (feMulWords_spec _ _ hfL hELo).1
    have hLpL :
        (c0LoopRun (feMulWords d.fLo21 (c0MaddCoreOut d.cmdLo21 d.x2Init d.y2Init d.m1Lo21).2)
          d.c0Iters).2.length = 8 :=
      (c0LoopRun_ct 21 _ _ d.c0Iters d.c0Iters hl0 hl0 hx21 hx21 ha0 ha0).1
    have hInv8 : c2ConstInv2Words.length = 8 := by decide +kernel
    have hd20L := c0SgLoopRun_len8 (List.replicate 8 0#32) c2ConstInv2Words d.sgMats rfl hInv8
    have hzI : (c0CnegWords d.fSign (feFreeze8
        (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d.sgMats).2)).length = 8 :=
      (c0CnegWords_spec _ _ (feFreeze8_exact hd20L).1
        (by rw [(feFreeze8_exact hd20L).2]; exact Nat.mod_lt _ (by decide))).1
    have hoL : (c0Phase5OutWords
        (c0LoopRun (feMulWords d.fLo21 (c0MaddCoreOut d.cmdLo21 d.x2Init d.y2Init d.m1Lo21).2)
          d.c0Iters).2
        (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d.sgMats).2
        d.fSign d.yOut).length = 8 := by
      dsimp only [c0Phase5OutWords]
      exact (c0PackWords_spec _ _ (feFreeze8_exact (feMulWords_spec _ _ hLpL hzI).1).1
        (feFreeze8_exact hyOut).1
        (by
          rw [(feFreeze8_exact hyOut).2]
          exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).1
    let comb := c0CombToPhase4 rs d.cmdHi21 d.cmdLo21 d.ypx21 d.x2Init d.y2Init d.m1Lo21 d.fLo21
      d.c0Iters c2ConstInv2Words
    let sg := c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d.sgMats
    let zInv := c0CnegWords d.fSign (feFreeze8 sg.2)
    let pre := comb.1 ++ sg.1 ++
      (pureOffsTrace 0 [0x06dc, 0x06de, 0x06e0] ++ feFreezeTr ++ c0CnegTrace d.fSign ++
       c0Phase5MidTrace zInv ++ [(0x071a#32, BioIoOp.pure)] ++ feFreezeTr ++
       c0Phase5PopYTrace d.yOut ++ [(0x0720#32, BioIoOp.pure)] ++ feFreezeTr)
    refine ⟨pre, c0Phase5OutWords comb.2 sg.2 d.fSign d.yOut, hoL, ?_, hNeHaltComm pre ?_⟩
    · dsimp only [c0FullTrace, c0Phase5Trace, comb, sg, zInv, pre]
      simp only [List.append_assoc]
    · have hApp : ∀ {a b : List (BitVec 32 × BioIoOp)},
          (∀ op ∈ ioOfTrace a, op ≠ .halt) → (∀ op ∈ ioOfTrace b, op ≠ .halt) →
          ∀ op ∈ ioOfTrace (a ++ b), op ≠ .halt := fun ha hb op hop => by
        rw [ioOfTrace_append, List.mem_append] at hop; exact hop.elim (ha op) (hb op)
      have hNil : ∀ {a : List (BitVec 32 × BioIoOp)},
          ioOfTrace a = [] → ∀ op ∈ ioOfTrace a, op ≠ .halt := fun h op hop => by
        rw [h] at hop; cases hop
      have hPure : ∀ {l : List (BitVec 32 × BioIoOp)},
          (∀ e ∈ l, e.2 = .pure) → ∀ op ∈ ioOfTrace l, op ≠ .halt := fun hp op hop => by
        simp only [ioOfTrace, List.mem_filter, List.mem_map] at hop
        rcases hop with ⟨⟨e, he, rfl⟩, hcomm⟩
        rw [hp e he] at hcomm; cases hcomm
      have hMap : ∀ {α : Type} (f : α → BioIoOp) (l : List α),
          (∀ x, f x ≠ .halt) → ∀ op ∈ l.map f, op ≠ .halt := fun f l hf op hop => by
        rcases List.mem_map.mp hop with ⟨x, _, rfl⟩; exact hf x
      have hList : ∀ {a b : List BioIoOp},
          (∀ op ∈ a, op ≠ .halt) → (∀ op ∈ b, op ≠ .halt) →
          ∀ op ∈ a ++ b, op ≠ .halt := fun ha hb op hop =>
        (List.mem_append.mp hop).elim (ha op) (hb op)
      have hWait : ∀ base hn m, ∀ op ∈ ioOfTrace (waitEvTrace base hn m), op ≠ .halt :=
        fun base hn m op hop => by
          rw [ioOfTrace_waitEv] at hop
          rcases List.mem_cons.mp hop with rfl | h2
          · simp
          · rcases List.mem_singleton.mp h2 with rfl; simp
      have hAddSub : ∀ neg a b, a.length = 8 → b.length = 8 →
          ∀ op ∈ ioOfTrace (c0AddSubCtTr neg a b), op ≠ .halt := fun neg a b ha hb => by
        rw [ioOfTrace_c0AddSubCt neg a b ha hb]
        exact noHalt_feAddFifo _ _ a b ha hb
      have hMadd : ∀ cmd x y m1, isC2TblCmd cmd → x.length = 8 → y.length = 8 → m1.length = 8 →
          ∀ op ∈ ioOfTrace (c0MaddCoreTr cmd x y m1), op ≠ .halt := fun cmd x y m1 hc hx hy hm => by
        have hm0 := (feMulWords_spec _ _ (c0AddSubCtOut_length cmd.msb _ _ hx hy)
          (c0TblWords_length _ hc)).1
        dsimp only [c0MaddCoreTr]
        exact hApp (hApp (hApp (hApp (hApp (hNil (ioOfTrace_pureOffs _ _))
          (hAddSub cmd.msb x y hx hy)) (hNil (ioOfTrace_pureOffs _ _)))
          (hNil (ioOfTrace_feMulMem 0))) (hNil (ioOfTrace_pureOffs _ _)))
          (hAddSub cmd.msb _ m1 hm0 hm)
      have hPair : ∀ {a b : BioIoOp}, a ≠ .halt → b ≠ .halt → ∀ op ∈ [a, b], op ≠ .halt :=
        fun ha hb _ h => by
          rcases List.mem_cons.mp h with rfl | h2
          · exact ha
          · rcases List.mem_singleton.mp h2 with rfl
            exact hb
      have hLoTail : ∀ f, f.length = 8 → ∀ op ∈ ioOfTrace (c0MaddLoTailTrace f), op ≠ .halt :=
        fun f hf => by
          rw [ioOfTrace_c0MaddLoTail f hf]
          exact hList (hList (hPair (by simp) (by simp))
            (hMap _ _ fun _ => by simp)) (fun _ h => by rw [List.mem_singleton.mp h]; simp)
      have hNoHaltLoop : ∀ (x : List (BitVec 32)) (its : List C0IterInputs),
          x.length = 8 → (∀ i ∈ its, i.Valid) →
          ∀ op ∈ ioOfTrace (c0LoopRun x its).1, op ≠ .halt := by
        intro x its
        induction its generalizing x with
        | nil => intro _ _ op hop; cases hop
        | cons inp rest ih =>
          intro hx hvs
          have hv := hvs inp (List.mem_cons_self ..)
          rcases hv with ⟨hb, hs, hf', hch', hcl', hy1', hm1h', hfH', hy2', hm1l', hfL'⟩
          have ha' := (feMulWords_spec x x hx hx).1
          have hh' := (pfAdd8_mod ha' hb).1
          have he'' := (pfSub8_mod hh' hs).1
          have ht1' := (feMulWords_spec _ _ he'' hh').1
          have hx1' := (feMulWords_spec _ _ he'' hf').1
          have hm0h' := (feMulWords_spec _ _ (c0AddSubCtOut_length inp.cmdHi.msb _ _ hx1' hy1')
            (c0TblWords_length _ hch')).1
          have heH' : (c0MaddCoreOut inp.cmdHi _ inp.y1 inp.m1H).2.length = 8 :=
            c0AddSubCtOut_length inp.cmdHi.msb _ _ hm0h' hm1h'
          have hx2' := (feMulWords_spec _ _ heH' hfH').1
          have hm0l' := (feMulWords_spec _ _ (c0AddSubCtOut_length inp.cmdLo.msb _ _ hx2' hy2')
            (c0TblWords_length _ hcl')).1
          have heL' : (c0MaddCoreOut inp.cmdLo _ inp.y2 inp.m1L).2.length = 8 :=
            c0AddSubCtOut_length inp.cmdLo.msb _ _ hm0l' hm1l'
          have hxn := (feMulWords_spec _ _ hfL' heL').1
          dsimp only [c0LoopRun]
          refine hApp ?_ (ih _ hxn (fun i hi => hvs i (List.mem_cons_of_mem _ hi)))
          dsimp only [c0LoopIterTrace]
          have hW0 : ∀ op ∈ ioOfTrace (c0LoopW0Trace x), op ≠ .halt := by
            rw [ioOfTrace_c0LoopW0 x hx]; exact hMap _ _ fun _ => by simp
          have hSubS : ∀ op ∈ ioOfTrace (feSubSFifoTr inp.sC2), op ≠ .halt := by
            rw [ioOfTrace_feSubSFifo inp.sC2 hs]; exact hMap _ _ fun _ => by simp
          have hW12 : ∀ op ∈ ioOfTrace (c0LoopW1W2Trace (pfAdd8 (feMulWords x x) inp.bB)
              (feMulWords (pfSub8 (pfAdd8 (feMulWords x x) inp.bB) inp.sC2)
                (pfAdd8 (feMulWords x x) inp.bB))
              inp.f' inp.cmdHi inp.cmdLo), op ≠ .halt := by
            rw [ioOfTrace_c0LoopW1W2 _ _ _ _ _ hh' ht1' hf']
            exact hList (hList (hList (hMap _ _ fun _ => by simp) (hMap _ _ fun _ => by simp))
              (hMap _ _ fun _ => by simp)) (hPair (by simp) (by simp))
          have hW4 : ∀ op ∈ ioOfTrace (c0LoopW4Trace inp.fH
              (c0MaddCoreOut inp.cmdHi (feMulWords (pfSub8 (pfAdd8 (feMulWords x x) inp.bB) inp.sC2)
                inp.f') inp.y1 inp.m1H).2), op ≠ .halt := by
            rw [ioOfTrace_c0LoopW4 _ _ hfH' heH']
            exact hList (hList (hList (hPair (by simp) (by simp))
              (hMap _ _ fun _ => by simp)) (hMap _ _ fun _ => by simp))
              (fun _ h => by rw [List.mem_singleton.mp h]; simp)
          exact hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp
            hW0 (hPure (by simp))) (noHalt_feAddFifo _ _ _ _ ha' hb)) (hPure (by simp)))
            (hWait _ _ _)) (hPure (by simp))) hSubS) hW12) (hPure (by simp)))
            (hMadd _ _ _ _ hch' hx1' hy1' hm1h')) hW4) (hPure (by simp)))
            (hMadd _ _ _ _ hcl' hx2' hy2' hm1l')) (hLoTail _ hfL')
      have hSgRnd : ∀ u v q r b, ∀ op ∈ ioOfTrace (c0SgRoundTrace u v q r b), op ≠ .halt := by
        intro u v q r b
        dsimp only [c0SgRoundTrace]
        have hPop4 : ∀ op ∈ ioOfTrace [(0x06ac#32, .fifoPop ⟨0, by decide⟩ u),
            (0x06ae#32, .fifoPop ⟨0, by decide⟩ v), (0x06b0#32, .fifoPop ⟨0, by decide⟩ q),
            (0x06b2#32, .fifoPop ⟨0, by decide⟩ r)], op ≠ .halt := by
          intro op hop
          simp only [ioOfTrace_cons, ioOfTrace_nil, isCommOp, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false] at hop
          rcases hop with rfl | rfl | rfl | rfl <;> simp
        refine hApp (hApp (hApp (hApp hPop4 (hNil (ioOfTrace_pureOffs _ _)))
          (hNil ioOfTrace_sgUpdateDe)) (hNil (ioOfTrace_pureOffs _ _))) ?_
        cases b
        · exact hApp (hApp (hNil (ioOfTrace_pureOffs _ _)) (hNil ioOfTrace_sgUpdateDe))
            (hPure (by simp))
        · exact hNil rfl
      have hNoHaltSg : ∀ dd ee ms, ∀ op ∈ ioOfTrace (c0SgLoopRun dd ee ms).1, op ≠ .halt := by
        intro dd ee ms
        induction ms generalizing dd ee with
        | nil => intro op hop; cases hop
        | cons a rest ih =>
          rcases a with ⟨u, v, q, r⟩
          cases rest with
          | nil => exact hSgRnd u v q r true
          | cons _ _ => exact hApp (hSgRnd u v q r false) (ih _ _)
      have hStart : ∀ op ∈ ioOfTrace (c0StartPopFwdTrace rs d.cmdHi21 d.cmdLo21), op ≠ .halt := by
        rw [ioOfTrace_c0StartPopFwd _ _ _ hr]
        exact hList (hList (hMap _ _ fun _ => by simp) (hMap _ _ fun _ => by simp))
          (hPair (by simp) (by simp))
      have hInitTail : ∀ op ∈ ioOfTrace
          (c0InitTailTrace (pfSub8 d.ypx21 (c0TblWords d.cmdHi21)) d.x2Init), op ≠ .halt := by
        rw [ioOfTrace_c0InitTail _ _ hE hx2I]
        exact hList (hList (hMap _ _ fun _ => by simp) (hPair (by simp) (by simp)))
          (hMap _ _ fun _ => by simp)
      have hP4 : ∀ op ∈ ioOfTrace (c0Phase4PrepTrace c2ConstInv2Words), op ≠ .halt := by
        rw [ioOfTrace_c0Phase4Prep _ hInv8]; exact hMap _ _ fun _ => by simp
      have hCneg : ∀ op ∈ ioOfTrace (c0CnegTrace d.fSign), op ≠ .halt := by
        rw [ioOfTrace_c0Cneg]; exact fun _ h => by rw [List.mem_singleton.mp h]; simp
      have hMid : ∀ op ∈ ioOfTrace (c0Phase5MidTrace zInv), op ≠ .halt := by
        rw [ioOfTrace_c0Phase5Mid _ hzI]; exact hMap _ _ fun _ => by simp
      have hPopY : ∀ op ∈ ioOfTrace (c0Phase5PopYTrace d.yOut), op ≠ .halt := by
        rw [ioOfTrace_c0Phase5PopY _ hyOut]; exact hMap _ _ fun _ => by simp
      dsimp only [pre, comb, sg, c0CombToPhase4]
      exact hApp (hApp
        (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp hStart (hPure (by simp)))
          (noHalt_feSubBaFifo _ _ _ _ (c0TblWords_length _ hch) hypx)) hInitTail)
          (hPure (by simp))) (hMadd _ _ _ _ hcl hx2I hy2I hm1)) (hLoTail _ hfL))
          (hNoHaltLoop _ _ hx21 ha0)) hP4)
        (hNoHaltSg _ _ _))
        (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hApp (hNil (ioOfTrace_pureOffs _ _))
          (hNil ioOfTrace_feFreeze)) hCneg) hMid) (hPure (by simp)))
          (hNil ioOfTrace_feFreeze)) hPopY) (hPure (by simp))) (hNil ioOfTrace_feFreeze))
  rcases hEnd with ⟨pre, outWs, hoL, hEq, hPre⟩
  rw [hEq]
  exact noHalt_append hPre (c0PackOutHalt_halt_last outWs hoL)

/-- Every `.halt` in Core 0's trace occurs strictly at the last instruction (`k + 1 = length`). -/
theorem ed3CoreTrace0_halt_last (rs : List (BitVec 32)) (hr : rs.length = 8) :
    ∀ k (hk : k < (ed3CoreTrace rs 0).length),
      ((ed3CoreTrace rs 0)[k]'hk).2 = .halt → k + 1 = (ed3CoreTrace rs 0).length := by
  have hV := ed3Run_valid_all rs hr
  rcases hV with ⟨hch, hcl, _, hypx, _, _, hx2I, hy2I, _, hm1, hfL, _, hl0, _, _, ha0, _, _,
    _, _, _, _, _, _, _, _, hyOut, _⟩
  rw [ed3CoreTrace_0 rs]
  exact c0FullTrace_halt_last_gen rs (ed3Run rs) hr hch hcl hypx hx2I hy2I hm1 hfL hl0 ha0 hyOut

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
