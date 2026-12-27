/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnSchedule

/-!
# Compositional RTL-Cycle Splicing & Communication-Trace Independence
  (`Ed25519_3Bio.TraceCtIndep`)

Provides:
1. Jump-boundary RTL-cycle splicing (`picoCyclesAux_flush_of_last_jump`,
   `ed3PicoCycles_c0AddSubCt_splice`, `ed3PicoCycles_c1AddSubCt_splice`) so every secret-sign
   `c0_addsub_ct` / `c1_addsub_ct` call cleanly folds into `+ 467` cycles regardless of `neg`.
2. Secret-erased communication-channel (`traceCommKind`) independence proofs for all verified
   stages of Core 0, Core 1, and Core 2.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Jump-Boundary RTL-Cycle Splicing & Filtered-PC Combinators -/

theorem picoCyclesAux_flush_of_last_jump (img : BioCryptoImage) (pref : Bool)
    (pend : Option (BitVec 32)) (a : List (BitVec 32)) (pcLast : BitVec 32)
    (hLast : a.getLast? = some pcLast)
    (hJmp : (classifyRv32imcAt img pcLast).2 = .jal ∨
            (classifyRv32imcAt img pcLast).2 = .jalr) :
    (picoCyclesAux img pref pend a).2.1 = false := by
  induction a generalizing pref pend with
  | nil => cases hLast
  | cons pc rest ih =>
    cases rest with
    | nil =>
      have hEq : pc = pcLast := by
        simpa [List.getLast?_singleton] using hLast
      subst hEq
      dsimp only [picoCyclesAux]
      rcases hJmp with h | h <;> simp [h]
    | cons pc2 rest2 =>
      have hLast' : (pc2 :: rest2).getLast? = some pcLast := by
        simpa [List.getLast?_cons_cons] using hLast
      have hStep : (picoCyclesAux img pref pend (pc :: pc2 :: rest2)).2.1 =
          (picoCyclesAux img
            (match (classifyRv32imcAt img pc).2 with
             | .jal | .jalr => false
             | .branch =>
               if (pc2 != pc + BitVec.ofNat 32 (classifyRv32imcAt img pc).1) then false
               else (pc.toNat % 4 == 0 && (classifyRv32imcAt img pc).1 == 2)
             | _ => pc.toNat % 4 == 0 && (classifyRv32imcAt img pc).1 == 2)
            (some (pc + BitVec.ofNat 32 (classifyRv32imcAt img pc).1))
            (pc2 :: rest2)).2.1 := rfl
      rw [hStep]
      exact ih _ _ hLast'

theorem ed3PicoCycles_append_of_last_jump (c : Fin 3) (a b : List (BitVec 32))
    (pcLast : BitVec 32) (hLast : a.getLast? = some pcLast)
    (hJmp : (classifyRv32imcAt (imgOfCore c) pcLast).2 = .jal ∨
            (classifyRv32imcAt (imgOfCore c) pcLast).2 = .jalr) :
    ed3PicoCycles c (a ++ b) = ed3PicoCycles c a + ed3PicoCycles c b := by
  apply ed3PicoCycles_append_reset c a b
    (picoCyclesAux_flush_of_last_jump (imgOfCore c) false none a pcLast hLast hJmp)
  rw [hLast]
  rcases hJmp with h | h <;> simp [h]

private theorem c0AddSubCtPcs_last (neg : Bool) :
    (c0AddSubCtPcs neg).getLast? = some 0x0078#32 := by
  cases neg <;> decide

private theorem c1AddSubCtPcs_last (neg : Bool) :
    (c1AddSubCtPcs neg).getLast? = some 0x0078#32 := by
  cases neg <;> decide

private theorem c0_ret_is_jalr : (classifyRv32imcAt (imgOfCore 0) 0x0078#32).2 = .jalr := by
  decide

private theorem c1_ret_is_jalr : (classifyRv32imcAt (imgOfCore 1) 0x0078#32).2 = .jalr := by
  decide

/-- Splice a `c0_addsub_ct` call cleanly out of any Core 0 PC trace when preceded by a jump. -/
theorem ed3PicoCycles_c0AddSubCt_splice (a b : List (BitVec 32)) (neg : Bool)
    (pcLast : BitVec 32) (hLast : a.getLast? = some pcLast)
    (hJmp : (classifyRv32imcAt (imgOfCore 0) pcLast).2 = .jal ∨
            (classifyRv32imcAt (imgOfCore 0) pcLast).2 = .jalr) :
    ed3PicoCycles 0 (a ++ c0AddSubCtPcs neg ++ b) =
      ed3PicoCycles 0 a + 467 + ed3PicoCycles 0 b := by
  rw [List.append_assoc, ed3PicoCycles_append_of_last_jump 0 a _ pcLast hLast hJmp,
    ed3PicoCycles_append_of_last_jump 0 (c0AddSubCtPcs neg) b 0x0078#32
      (c0AddSubCtPcs_last neg) (.inr c0_ret_is_jalr),
    (c0AddSubCt_cycles_eq neg).1, Nat.add_assoc]

/-- Splice a `c1_addsub_ct` call cleanly out of any Core 1 PC trace when preceded by a jump. -/
theorem ed3PicoCycles_c1AddSubCt_splice (a b : List (BitVec 32)) (neg : Bool)
    (pcLast : BitVec 32) (hLast : a.getLast? = some pcLast)
    (hJmp : (classifyRv32imcAt (imgOfCore 1) pcLast).2 = .jal ∨
            (classifyRv32imcAt (imgOfCore 1) pcLast).2 = .jalr) :
    ed3PicoCycles 1 (a ++ c1AddSubCtPcs neg ++ b) =
      ed3PicoCycles 1 a + 467 + ed3PicoCycles 1 b := by
  rw [List.append_assoc, ed3PicoCycles_append_of_last_jump 1 a _ pcLast hLast hJmp,
    ed3PicoCycles_append_of_last_jump 1 (c1AddSubCtPcs neg) b 0x0078#32
      (c1AddSubCtPcs_last neg) (.inr c1_ret_is_jalr),
    (c1AddSubCt_cycles_eq neg).1, Nat.add_assoc]

theorem filter_nonAddSub_append (c : Fin 3) (a b : List (BitVec 32)) :
    (a ++ b).filter (fun pc => !isAddSubCtPc c pc) =
      a.filter (fun pc => !isAddSubCtPc c pc) ++ b.filter (fun pc => !isAddSubCtPc c pc) := by
  simp only [List.filter_append]

theorem filter_nonAddSub_c0AddSubCt_splice (a b : List (BitVec 32)) (neg : Bool) :
    (a ++ c0AddSubCtPcs neg ++ b).filter (fun pc => !isAddSubCtPc 0 pc) =
      a.filter (fun pc => !isAddSubCtPc 0 pc) ++ [0x05c8#32] ++
        b.filter (fun pc => !isAddSubCtPc 0 pc) := by
  simp only [List.filter_append, c0AddSubCt_filtered_pcs]

theorem filter_nonAddSub_c1AddSubCt_splice (a b : List (BitVec 32)) (neg : Bool) :
    (a ++ c1AddSubCtPcs neg ++ b).filter (fun pc => !isAddSubCtPc 1 pc) =
      a.filter (fun pc => !isAddSubCtPc 1 pc) ++ [0x0500#32] ++
        b.filter (fun pc => !isAddSubCtPc 1 pc) := by
  simp only [List.filter_append, c1AddSubCt_filtered_pcs]

/-! ## 2. `traceCommKind` Independence for Core 0 Stages & Loop Parts -/

theorem traceCommKind_c0Cneg (f₁ f₂ : BitVec 32) :
    traceCommKind (c0CnegTrace f₁) = traceCommKind (c0CnegTrace f₂) := by
  simp only [traceCommKind, c0CnegTrace, List.filterMap_cons, bioIoCommKind]

theorem traceCommKind_c0PackOutHalt (w₁ w₂ : List (BitVec 32))
    (h1 : w₁.length = 8) (h2 : w₂.length = 8) :
    traceCommKind (c0PackOutHaltTrace w₁) = traceCommKind (c0PackOutHaltTrace w₂) := by
  simp only [c0PackOutHaltTrace, traceCommKind_append,
    traceCommKind_fifoPush2x _ _ w₁ w₂ h1 h2]

theorem traceCommKind_c0StartPopFwd (r₁ r₂ : List (BitVec 32)) (h₁ l₁ h₂ l₂ : BitVec 32)
    (hr1 : r₁.length = 8) (hr2 : r₂.length = 8) :
    traceCommKind (c0StartPopFwdTrace r₁ h₁ l₁) =
      traceCommKind (c0StartPopFwdTrace r₂ h₂ l₂) := by
  simp only [c0StartPopFwdTrace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ r₁ r₂ hr1 hr2,
    traceCommKind_fifoPush2x _ _ r₁ r₂ hr1 hr2]
  rfl

theorem traceCommKind_c0InitTail (e₁ x₁ e₂ x₂ : List (BitVec 32))
    (he1 : e₁.length = 8) (hx1 : x₁.length = 8) (he2 : e₂.length = 8) (hx2 : x₂.length = 8) :
    traceCommKind (c0InitTailTrace e₁ x₁) = traceCommKind (c0InitTailTrace e₂ x₂) := by
  simp only [c0InitTailTrace, traceCommKind_append,
    traceCommKind_fifoPush2x _ _ e₁ e₂ he1 he2,
    traceCommKind_fifoPop2x _ _ x₁ x₂ hx1 hx2]

theorem traceCommKind_c0Phase4Prep (i₁ i₂ : List (BitVec 32))
    (h1 : i₁.length = 8) (h2 : i₂.length = 8) :
    traceCommKind (c0Phase4PrepTrace i₁) = traceCommKind (c0Phase4PrepTrace i₂) := by
  simp only [c0Phase4PrepTrace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ i₁ i₂ h1 h2]

theorem traceCommKind_c0Phase5Mid (z₁ z₂ : List (BitVec 32))
    (h1 : z₁.length = 8) (h2 : z₂.length = 8) :
    traceCommKind (c0Phase5MidTrace z₁) = traceCommKind (c0Phase5MidTrace z₂) := by
  simp only [c0Phase5MidTrace, traceCommKind_append,
    traceCommKind_fifoPush2x _ _ z₁ z₂ h1 h2]

theorem traceCommKind_c0Phase5PopY (y₁ y₂ : List (BitVec 32))
    (h1 : y₁.length = 8) (h2 : y₂.length = 8) :
    traceCommKind (c0Phase5PopYTrace y₁) = traceCommKind (c0Phase5PopYTrace y₂) := by
  simp only [c0Phase5PopYTrace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ y₁ y₂ h1 h2]

theorem traceCommKind_c0LoopW0 (x₁ x₂ : List (BitVec 32))
    (h1 : x₁.length = 8) (h2 : x₂.length = 8) :
    traceCommKind (c0LoopW0Trace x₁) = traceCommKind (c0LoopW0Trace x₂) := by
  simp only [c0LoopW0Trace, traceCommKind_append,
    traceCommKind_fifoPush7f2x _ _ x₁ x₂ h1 h2]

theorem traceCommKind_c0LoopW1W2 (h₁ t₁ f₁ h₂ t₂ f₂ : List (BitVec 32))
    (ch₁ cl₁ ch₂ cl₂ : BitVec 32)
    (hh1 : h₁.length = 8) (ht1 : t₁.length = 8) (hf1 : f₁.length = 8)
    (hh2 : h₂.length = 8) (ht2 : t₂.length = 8) (hf2 : f₂.length = 8) :
    traceCommKind (c0LoopW1W2Trace h₁ t₁ f₁ ch₁ cl₁) =
      traceCommKind (c0LoopW1W2Trace h₂ t₂ f₂ ch₂ cl₂) := by
  simp only [c0LoopW1W2Trace, traceCommKind_append,
    traceCommKind_fifoPush2x _ _ h₁ h₂ hh1 hh2,
    traceCommKind_fifoPush2x _ _ t₁ t₂ ht1 ht2,
    traceCommKind_fifoPop2x _ _ f₁ f₂ hf1 hf2]
  rfl

theorem traceCommKind_c0LoopW4 (f₁ e₁ f₂ e₂ : List (BitVec 32))
    (hf1 : f₁.length = 8) (he1 : e₁.length = 8) (hf2 : f₂.length = 8) (he2 : e₂.length = 8) :
    traceCommKind (c0LoopW4Trace f₁ e₁) = traceCommKind (c0LoopW4Trace f₂ e₂) := by
  simp only [c0LoopW4Trace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ f₁ f₂ hf1 hf2,
    traceCommKind_fifoPush2x _ _ e₁ e₂ he1 he2]

theorem traceCommKind_c0MaddLoTail (f₁ f₂ : List (BitVec 32))
    (h1 : f₁.length = 8) (h2 : f₂.length = 8) :
    traceCommKind (c0MaddLoTailTrace f₁) = traceCommKind (c0MaddLoTailTrace f₂) := by
  simp only [c0MaddLoTailTrace, traceCommKind_append,
    traceCommKind_feMulFifo 0 f₁ f₂ h1 h2]

/-! ## 3. `traceCommKind` Independence for Core 1 Stages & Loop Parts -/

theorem traceCommKind_c1StartOddCmds (r₁ r₂ : List (BitVec 32)) (h₁ l₁ h₂ l₂ : BitVec 32)
    (hr1 : r₁.length = 8) (hr2 : r₂.length = 8) :
    traceCommKind (c1StartOddCmdsTrace r₁ h₁ l₁) =
      traceCommKind (c1StartOddCmdsTrace r₂ h₂ l₂) := by
  simp only [c1StartOddCmdsTrace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ r₁ r₂ hr1 hr2]
  rfl

theorem traceCommKind_c1InitTail (h₁ y₁ h₂ y₂ : List (BitVec 32))
    (hh1 : h₁.length = 8) (hy1 : y₁.length = 8) (hh2 : h₂.length = 8) (hy2 : y₂.length = 8) :
    traceCommKind (c1InitTailTrace h₁ y₁) = traceCommKind (c1InitTailTrace h₂ y₂) := by
  simp only [c1InitTailTrace, traceCommKind_append,
    traceCommKind_fifoPush2x _ _ h₁ h₂ hh1 hh2,
    traceCommKind_fifoPop2x _ _ y₁ y₂ hy1 hy2]

theorem traceCommKind_c1Phase4Prep (z₁ z₂ : List (BitVec 32))
    (h1 : z₁.length = 8) (h2 : z₂.length = 8) :
    traceCommKind (c1Phase4PrepTrace z₁) = traceCommKind (c1Phase4PrepTrace z₂) := by
  simp only [c1Phase4PrepTrace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ z₁ z₂ h1 h2]

private theorem traceCommKind_fifoPushCLoop (base : Nat) (fid : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (fifoPushCLoopTrace base fid a) =
      traceCommKind (fifoPushCLoopTrace base fid b) := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_c1Phase5 (z₁ y₁ z₂ y₂ : List (BitVec 32))
    (hz1 : z₁.length = 8) (hy1 : y₁.length = 8) (hz2 : z₂.length = 8) (hy2 : y₂.length = 8) :
    traceCommKind (c1Phase5Trace z₁ y₁) = traceCommKind (c1Phase5Trace z₂ y₂) := by
  simp only [c1Phase5Trace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ z₁ z₂ hz1 hz2,
    traceCommKind_fifoPushCLoop _ _ y₁ y₂ hy1 hy2]

theorem traceCommKind_c1LoopW0 (y₁ y₂ : List (BitVec 32))
    (h1 : y₁.length = 8) (h2 : y₂.length = 8) :
    traceCommKind (c1LoopW0Trace y₁) = traceCommKind (c1LoopW0Trace y₂) := by
  simp only [c1LoopW0Trace, traceCommKind_append,
    traceCommKind_fifoPush7f2x _ _ y₁ y₂ h1 h2]

theorem traceCommKind_c1LoopW1 (h₁ g₁ h₂ g₂ : List (BitVec 32))
    (ch₁ cl₁ ch₂ cl₂ : BitVec 32)
    (hh1 : h₁.length = 8) (hg1 : g₁.length = 8) (hh2 : h₂.length = 8) (hg2 : g₂.length = 8) :
    traceCommKind (c1LoopW1Trace h₁ g₁ ch₁ cl₁) =
      traceCommKind (c1LoopW1Trace h₂ g₂ ch₂ cl₂) := by
  simp only [c1LoopW1Trace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ h₁ h₂ hh1 hh2,
    traceCommKind_fifoPush7f2x _ _ g₁ g₂ hg1 hg2]
  rfl

theorem traceCommKind_c1LoopW2 (f₁ z₁ f₂ z₂ : List (BitVec 32))
    (ch₁ cl₁ ch₂ cl₂ : BitVec 32)
    (hf1 : f₁.length = 8) (hz1 : z₁.length = 8) (hf2 : f₂.length = 8) (hz2 : z₂.length = 8) :
    traceCommKind (c1LoopW2Trace f₁ z₁ ch₁ cl₁) =
      traceCommKind (c1LoopW2Trace f₂ z₂ ch₂ cl₂) := by
  simp only [c1LoopW2Trace, traceCommKind_append,
    traceCommKind_feMulFifo 1 f₁ f₂ hf1 hf2,
    traceCommKind_fifoPush7f2x _ _ z₁ z₂ hz1 hz2]
  rfl

theorem traceCommKind_c1LoopW4 (g₁ h₁ g₂ h₂ : List (BitVec 32))
    (hg1 : g₁.length = 8) (hh1 : h₁.length = 8) (hg2 : g₂.length = 8) (hh2 : h₂.length = 8) :
    traceCommKind (c1LoopW4Trace g₁ h₁) = traceCommKind (c1LoopW4Trace g₂ h₂) := by
  simp only [c1LoopW4Trace, traceCommKind_append,
    traceCommKind_fifoPop2x _ _ g₁ g₂ hg1 hg2,
    traceCommKind_fifoPush2x _ _ h₁ h₂ hh1 hh2]

theorem traceCommKind_c1MaddLoTail (g₁ g₂ : List (BitVec 32))
    (h1 : g₁.length = 8) (h2 : g₂.length = 8) :
    traceCommKind (c1MaddLoTailTrace g₁) = traceCommKind (c1MaddLoTailTrace g₂) := by
  simp only [c1MaddLoTailTrace, traceCommKind_append,
    traceCommKind_feMulFifo 1 g₁ g₂ h1 h2]

/-! ## 4. `traceCommKind` Independence for Core 2 Phase 1–4 Prep Driver -/

theorem traceCommKind_c2MaddLo (f₁ g₁ f₂ g₂ : List (BitVec 32))
    (hf1 : f₁.length = 8) (hg1 : g₁.length = 8) (hf2 : f₂.length = 8) (hg2 : g₂.length = 8) :
    traceCommKind (c2MaddLoTrace f₁ g₁) = traceCommKind (c2MaddLoTrace f₂ g₂) := by
  simp only [c2MaddLoTrace, traceCommKind_append,
    traceCommKind_c2MaddFg f₁ g₁ f₂ g₂ hf1 hg1 hf2 hg2]

private theorem traceCommKind_c2InitPopX (a b : List (BitVec 32))
    (h1 : a.length = 8) (h2 : b.length = 8) :
    traceCommKind (c2InitPopXTrace a) = traceCommKind (c2InitPopXTrace b) := by
  match a, h1, b, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_c2Init (c₁ c₂ : BitVec 32) (x₁ y₁ x₂ y₂ : List (BitVec 32))
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hx2 : x₂.length = 8) (hy2 : y₂.length = 8) :
    traceCommKind (c2InitTrace c₁ x₁ y₁) = traceCommKind (c2InitTrace c₂ x₂ y₂) := by
  simp only [c2InitTrace, traceCommKind_append,
    traceCommKind_c2InitPopX x₁ x₂ hx1 hx2,
    traceCommKind_fifoPopC _ _ y₁ y₂ hy1 hy2,
    traceCommKind_fifoPushC _ _ (feDbl8Words x₁) (feDbl8Words x₂)
      (feDbl8Words_spec _ hx1).1 (feDbl8Words_spec _ hx2).1,
    traceCommKind_fifoPushC _ _ (feDbl8Words y₁) (feDbl8Words y₂)
      (feDbl8Words_spec _ hy1).1 (feDbl8Words_spec _ hy2).1]
  rfl

theorem traceCommKind_c2CombToPhase4
    (cmd₁ cmd₂ : BitVec 32) (x₁ y₁ x₂ y₂ : List (BitVec 32))
    (it₁ it₂ : List C2IterInputs)
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hc1 : isC2TblCmd cmd₁)
    (hx2 : x₂.length = 8) (hy2 : y₂.length = 8) (hc2 : isC2TblCmd cmd₂)
    (hl1 : it₁.length = 21) (hl2 : it₂.length = 21)
    (hv1 : ∀ i ∈ it₁, i.Valid) (hv2 : ∀ i ∈ it₂, i.Valid) :
    traceCommKind (c2CombToPhase4 cmd₁ x₁ y₁ it₁).1 =
      traceCommKind (c2CombToPhase4 cmd₂ x₂ y₂ it₂).1 := by
  have hMaddLoLen : ∀ (d t : List (BitVec 32)) (c : BitVec 32),
      d.length = 8 → t.length = 8 → isC2TblCmd c →
      (c2MaddLoStep d t c).1.length = 8 ∧
      (c2MaddLoStep d t c).2.1.length = 8 ∧ (c2MaddLoStep d t c).2.2.length = 8 := by
    intro d t c hd ht hc
    have htl := c2TblWords_length c hc
    dsimp only [c2MaddLoStep]
    generalize c2TblWords c = tbl at htl ⊢
    have hcl := (feMulWords_spec t tbl ht htl).1
    have hfl := (pfSub8Words_spec d _ hd hcl).1
    have hgl := (pfAdd8Words_spec d _ hd hcl).1
    refine ⟨(feMulWords_spec _ _ hfl hgl).1, ?_, ?_⟩ <;> (cases c.msb <;> simpa)
  have hIter : ∀ (z₁ z₂ : List (BitVec 32)) (i₁ i₂ : C2IterInputs),
      z₁.length = 8 → z₂.length = 8 → i₁.Valid → i₂.Valid →
      traceCommKind (c2LoopIterTrace z₁ i₁) = traceCommKind (c2LoopIterTrace z₂ i₂) ∧
      (c2IterStep z₁ i₁).zNext.length = 8 ∧ (c2IterStep z₂ i₂).zNext.length = 8 := by
    intro z₁ z₂ i₁ i₂ hz1 hz2 hv1' hv2'
    rcases hv1' with ⟨hx1', hy1', hg1', hch1', hcl1', ht1', hz1', hh1', he1'⟩
    rcases hv2' with ⟨hx2', hy2', hg2', hch2', hcl2', ht2', hz2', hh2', he2'⟩
    have hth1 := c2TblWords_length i₁.cmdHi hch1'
    have hth2 := c2TblWords_length i₂.cmdHi hch2'
    dsimp only [c2LoopIterTrace, c2IterStep]
    generalize c2TblWords i₁.cmdHi = tblHi1 at hth1 ⊢
    generalize c2TblWords i₂.cmdHi = tblHi2 at hth2 ⊢
    have hs1L : (feMulWords (pfAdd8Words i₁.x0 i₁.y0) (pfAdd8Words i₁.x0 i₁.y0)).length = 8 :=
      (feMulWords_spec _ _ (pfAdd8Words_spec _ _ hx1' hy1').1 (pfAdd8Words_spec _ _ hx1' hy1').1).1
    have hs2L : (feMulWords (pfAdd8Words i₂.x0 i₂.y0) (pfAdd8Words i₂.x0 i₂.y0)).length = 8 :=
      (feMulWords_spec _ _ (pfAdd8Words_spec _ _ hx2' hy2').1 (pfAdd8Words_spec _ _ hx2' hy2').1).1
    have hf'1L : (pfDblAdd8Words (feMulWords z₁ z₁) i₁.g').length = 8 :=
      (pfDblAdd8Words_spec _ _ (feMulWords_spec _ _ hz1 hz1).1 hg1').1
    have hf'2L : (pfDblAdd8Words (feMulWords z₂ z₂) i₂.g').length = 8 :=
      (pfDblAdd8Words_spec _ _ (feMulWords_spec _ _ hz2 hz2).1 hg2').1
    have hch1L := (feMulWords_spec _ _ ht1' hth1).1
    have hch2L := (feMulWords_spec _ _ ht2' hth2).1
    have hdh1L := (feDbl8Words_spec _ hz1').1
    have hdh2L := (feDbl8Words_spec _ hz2').1
    have hfH1L : (if i₁.cmdHi.msb then pfAdd8Words (feDbl8Words i₁.z1) (feMulWords i₁.t1 tblHi1)
        else pfSub8Words (feDbl8Words i₁.z1) (feMulWords i₁.t1 tblHi1)).length = 8 := by
      cases i₁.cmdHi.msb <;> simp [(pfSub8Words_spec _ _ hdh1L hch1L).1,
        (pfAdd8Words_spec _ _ hdh1L hch1L).1]
    have hgH1L : (if i₁.cmdHi.msb then pfSub8Words (feDbl8Words i₁.z1) (feMulWords i₁.t1 tblHi1)
        else pfAdd8Words (feDbl8Words i₁.z1) (feMulWords i₁.t1 tblHi1)).length = 8 := by
      cases i₁.cmdHi.msb <;> simp [(pfSub8Words_spec _ _ hdh1L hch1L).1,
        (pfAdd8Words_spec _ _ hdh1L hch1L).1]
    have hfH2L : (if i₂.cmdHi.msb then pfAdd8Words (feDbl8Words i₂.z1) (feMulWords i₂.t1 tblHi2)
        else pfSub8Words (feDbl8Words i₂.z1) (feMulWords i₂.t1 tblHi2)).length = 8 := by
      cases i₂.cmdHi.msb <;> simp [(pfSub8Words_spec _ _ hdh2L hch2L).1,
        (pfAdd8Words_spec _ _ hdh2L hch2L).1]
    have hgH2L : (if i₂.cmdHi.msb then pfSub8Words (feDbl8Words i₂.z1) (feMulWords i₂.t1 tblHi2)
        else pfAdd8Words (feDbl8Words i₂.z1) (feMulWords i₂.t1 tblHi2)).length = 8 := by
      cases i₂.cmdHi.msb <;> simp [(pfSub8Words_spec _ _ hdh2L hch2L).1,
        (pfAdd8Words_spec _ _ hdh2L hch2L).1]
    have hml1 := hMaddLoLen _ _ i₁.cmdLo
      (feDbl8Words_spec _
        (feMulWords_spec _ _ (pfSub8Words_spec _ _ hdh1L hch1L).1
          (pfAdd8Words_spec _ _ hdh1L hch1L).1).1).1
      (feMulWords_spec _ _ he1' hh1').1 hcl1'
    have hml2 := hMaddLoLen _ _ i₂.cmdLo
      (feDbl8Words_spec _
        (feMulWords_spec _ _ (pfSub8Words_spec _ _ hdh2L hch2L).1
          (pfAdd8Words_spec _ _ hdh2L hch2L).1).1).1
      (feMulWords_spec _ _ he2' hh2').1 hcl2'
    refine ⟨?_, hml1.1, hml2.1⟩
    simp only [c2LoopW0W2Trace, c2LoopW3W6Trace, traceCommKind_append]
    rw [traceCommKind_c2W0Add _ _ _ _ hx1' hy1' hx2' hy2',
      traceCommKind_fifoPush7fC 0x0486 ⟨2, by decide⟩ _ _ hs1L hs2L,
      traceCommKind_c2W1W2 _ _ _ _ hg1' hf'1L hg2' hf'2L,
      traceCommKind_feMulFifo 2 i₁.t1 i₂.t1 ht1' ht2',
      traceCommKind_feDblFifo _ _ hz1' hz2',
      traceCommKind_c2MaddFg _ _ _ _ hfH1L hgH1L hfH2L hgH2L,
      traceCommKind_fifoPopC 0x04a0 ⟨3, by decide⟩ _ _ hh1' hh2',
      traceCommKind_feMulFifo 2 i₁.eH i₂.eH he1' he2',
      traceCommKind_c2MaddLo _ _ _ _ hml1.2.1 hml1.2.2 hml2.2.1 hml2.2.2]
    rfl
  have hLoop : ∀ (n : Nat) (l₁ l₂ : List C2IterInputs) (z₁ z₂ : List (BitVec 32)),
      l₁.length = n → l₂.length = n → z₁.length = 8 → z₂.length = 8 →
      (∀ i ∈ l₁, i.Valid) → (∀ i ∈ l₂, i.Valid) →
      traceCommKind (c2LoopRun z₁ l₁).1 = traceCommKind (c2LoopRun z₂ l₂).1 ∧
      (c2LoopRun z₁ l₁).2.length = 8 ∧ (c2LoopRun z₂ l₂).2.length = 8 := by
    intro n
    induction n with
    | zero =>
      intro l₁ l₂ z₁ z₂ h1 h2 hz1 hz2 _ _
      cases l₁ <;> cases l₂ <;> simp_all [c2LoopRun]
    | succ k ih =>
      intro l₁ l₂ z₁ z₂ h1 h2 hz1 hz2 hv1' hv2'
      cases l₁ with | nil => simp at h1 | cons a₁ r₁ =>
      cases l₂ with | nil => simp at h2 | cons a₂ r₂ =>
      obtain ⟨hIc, hz1', hz2'⟩ := hIter z₁ z₂ a₁ a₂ hz1 hz2
        (hv1' _ (List.mem_cons_self ..)) (hv2' _ (List.mem_cons_self ..))
      obtain ⟨hRc, hzf1, hzf2⟩ := ih r₁ r₂ _ _ (by simpa using h1) (by simpa using h2) hz1' hz2'
        (fun x hx => hv1' x (List.mem_cons_of_mem _ hx))
        (fun x hx => hv2' x (List.mem_cons_of_mem _ hx))
      dsimp only [c2LoopRun]
      refine ⟨by rw [traceCommKind_append, traceCommKind_append, hIc, hRc], hzf1, hzf2⟩
  have hM1 :=
    hMaddLoLen c2InitDWords (feMulWords x₁ y₁) cmd₁ rfl (feMulWords_spec _ _ hx1 hy1).1 hc1
  have hM2 :=
    hMaddLoLen c2InitDWords (feMulWords x₂ y₂) cmd₂ rfl (feMulWords_spec _ _ hx2 hy2).1 hc2
  dsimp only [c2CombToPhase4]
  generalize c2MaddLoStep c2InitDWords (feMulWords x₁ y₁) cmd₁ = ml1 at hM1 ⊢
  generalize c2MaddLoStep c2InitDWords (feMulWords x₂ y₂) cmd₂ = ml2 at hM2 ⊢
  obtain ⟨hLc, hzf1, hzf2⟩ := hLoop 21 it₁ it₂ ml1.1 ml2.1 hl1 hl2 hM1.1 hM2.1 hv1 hv2
  generalize c2LoopRun ml1.1 it₁ = lr1 at hLc hzf1 ⊢
  generalize c2LoopRun ml2.1 it₂ = lr2 at hLc hzf2 ⊢
  simp only [traceCommKind_append]
  rw [traceCommKind_c2Init cmd₁ cmd₂ x₁ y₁ x₂ y₂ hx1 hy1 hx2 hy2,
    traceCommKind_c2MaddLo _ _ _ _ hM1.2.1 hM1.2.2 hM2.2.1 hM2.2.2, hLc,
    traceCommKind_c2Phase4Prep _ _ (c2FoldZWords_spec _ hzf1).1 (c2FoldZWords_spec _ hzf2).1]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
