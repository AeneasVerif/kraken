/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ProofsOps
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Top-Level `check_word_aig` WP Proof, `ModuleOk`, & `wordAigUnit`
(`Quartz.Backend.WordAigNative.Proofs`)

Proves `checkWordAig_wp`, `wordAigMod_acyclic`, `Fn.Wf` for all 21 functions in `wordAigMod`,
`wordAigMod_ok : ModuleOk wordAigEnv wordAigMod`, and packages the arch-free verified
`wordAigUnit : QbeUnit` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. `check_word_aig` Top-Level Soundness Bridge & WP Proof -/

private theorem wordAigOk_of_checks {aigBs wordBs witBs : List UInt8}
    (hAWf : AigBufWf aigBs) (hWWf : WordBufWf aigBs wordBs) (hWitWf : WitBufWf wordBs witBs)
    (hTopo : AigTopoWfRaw aigBs)
    (hIn : InSlotsOkRaw aigBs wordBs witBs)
    (hReg : RegSlotsOkRaw aigBs wordBs witBs)
    (hOut : OutSlotsOkRaw aigBs wordBs witBs)
    (hStmts : ∀ (g : Aig),
      g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat →
      ∀ (hSz : g.nodes.size = (rdU32At aigBs 16).toNat),
      (∀ i (hi : i < (rdU32At aigBs 16).toNat), g.nodes[i]'(by omega) =
        (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) →
      ∀ s < (rdU32At wordBs 12).toNat,
        StmtWitOk g wordBs witBs
          (rdU32At wordBs 4).toNat (rdU32At wordBs 8).toNat (rdU32At wordBs 16).toNat
          (rdU32At wordBs 12).toNat (rdU32At wordBs 20).toNat
          (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat (rdU32At witBs 12).toNat s) :
    WordAigOk aigBs wordBs witBs := by
  rcases hAWf with ⟨_, _, hNodes, _, _, _⟩
  rcases hWWf with ⟨_, _, hWInB, hWRegB, _, _, _, _, _, _⟩
  rcases hWitWf with ⟨_, _, hSlotsEq, _⟩
  rcases hTopo with ⟨hAnds, hNext, hOuts⟩
  rcases hIn with ⟨_, hInAll⟩
  rcases hReg with ⟨_, hRegAll⟩
  rcases hOut with ⟨hOutSum, hOutAll⟩
  exact wordAigRaw_sound rfl rfl rfl rfl (by unfold cecMaxNodes; exact hNodes)
    rfl rfl rfl rfl rfl hWInB hWRegB hSlotsEq hAnds hNext hOuts
    (fun In hInL hInW k hk => by
      have hTake := u32ArrSum_eq_list_take_sum hInL hInW k (by omega)
      have hK := hInAll k hk
      rw [hInW k hk] at hK
      refine ⟨hK.1, fun j hj => ?_⟩
      simpa [hTake] using hK.2.2 j hj)
    (fun Reg hRegL hRegW k hk => by
      have hTake := u32ArrSum_eq_list_take_sum hRegL hRegW k (by omega)
      have hK := hRegAll k hk
      rw [hRegW k hk] at hK
      refine ⟨hK.1, fun j hj => ?_⟩
      simpa [hTake] using (hK.2.2.2.2.2 j hj).1)
    (fun Reg hRegL _ hRegW k hk => by
      have hTake := u32ArrSum_eq_list_take_sum hRegL hRegW k (by omega)
      have hK := hRegAll k hk
      rw [hRegW k hk] at hK
      refine ⟨hK.2.2.1, hK.2.2.2.1, fun j hj => ?_⟩
      simpa [hTake] using (hK.2.2.2.2.2 j hj).2)
    (fun Out hOutL hOutW => by
      have hSum : Out.sum = (rdU32At aigBs 12).toNat := by
        have hEnd :=
          u32ArrSum_eq_list_take_sum hOutL hOutW (rdU32At wordBs 16).toNat (Nat.le_refl _)
        rw [← hOutL, List.take_length, hOutL] at hEnd
        exact hEnd.symm.trans hOutSum
      refine ⟨hSum, fun k hk => ?_⟩
      have hTake := u32ArrSum_eq_list_take_sum hOutL hOutW k (by omega)
      have hK := hOutAll k hk
      rw [hOutW k hk] at hK
      refine ⟨hK.1, hK.2.1, fun j hj => ?_⟩
      simpa [hTake] using hK.2.2.2 j hj)
    hStmts

@[expose] def checkWordAigSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aigLen, word, wordLen, wit, witLen, ()) m Q _ =>
    ∃ (aigBs wordBs witBs : List UInt8) (R : Mem 64 → Prop),
      aigLen.toNat = aigBs.length ∧
      wordLen.toNat = wordBs.length ∧
      witLen.toNat = witBs.length ∧
      aigBs.length ≤ 2 ^ 64 ∧ wordBs.length ≤ 2 ^ 64 ∧ witBs.length ≤ 2 ^ 64 ∧
      (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → WordAigOk aigBs wordBs witBs) →
        Q (rc, ()) m)

private theorem wp_jnz_eq32_split {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {t e : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X t m) (he : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var (a == b)) t e) m := by
  rw [wp_jnz]; simp only [Arg.val_var, beq_iff_eq, beq_eq_false_iff_ne]; exact ⟨ht, he⟩

set_option maxRecDepth 2048 in
theorem checkWordAig_wp (Γ : Env)
    (hAigWf : ∀ xs m Q X, waCheckAigWfSpec xs m Q X →
      Γ "wa_check_aig_wf" [i64] [i64] xs m Q X)
    (hSlotsIo : ∀ xs m Q X, waCheckSlotsIoSpec xs m Q X →
      Γ "wa_check_slots_io" [i64, i64, i64] [i64] xs m Q X)
    (hWireOp : ∀ xs m Q X, waCheckWireOpSpec xs m Q X →
      Γ "wa_check_wire_op" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hGateOp : ∀ xs m Q X, waCheckGateOpSpec xs m Q X →
      Γ "wa_check_gate_op" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, checkWordAigSpec xs m Q X → Func.wp Γ checkWordAigBody xs m Q X := by
  rintro ⟨aig, aigLen, word, wordLen, wit, witLen, ⟨⟩⟩ m Q X
    ⟨aigBs, wordBs, witBs, R, hALenV, hWLenV, hWitLenV, hA64, hW64, hWit64, hm, hQ⟩
  have hmA : (Eq (aigBs.At aig) ⋆ (Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (wordBs.At word) ⋆ (Eq (aigBs.At aig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmWit : (Eq (witBs.At wit) ⋆ (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ R)) m := sep_ac hm
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => by cases h)
  have hALenEq : aigLen = BitVec.ofNat 64 aigBs.length :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hALenV, Nat.mod_eq_of_lt aigLen.isLt])
  have hWLenEq : wordLen = BitVec.ofNat 64 wordBs.length :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hWLenV, Nat.mod_eq_of_lt wordLen.isLt])
  have hWitLenEq : witLen = BitVec.ofNat 64 witBs.length :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← hWitLenV, Nat.mod_eq_of_lt witLen.isLt])
  have hALt64 : aigBs.length < 2 ^ 64 := by rw [← hALenV]; exact aigLen.isLt
  have hWLt64 : wordBs.length < 2 ^ 64 := by rw [← hWLenV]; exact wordLen.isLt
  have hWitLt64 : witBs.length < 2 ^ 64 := by rw [← hWitLenV]; exact witLen.isLt
  dsimp only [Func.wp, checkWordAigBody]; wa_step_straight
  rw [hALenEq, bv64_ult_lit hALt64 (by decide)]
  refine wp_jnz_split (fun _ => by t_wp_unfold; exact hRet0) (fun ha20 => ?_)
  have hA20 : 20 ≤ aigBs.length := by
    have h := of_decide_eq_false ha20; change ¬ aigBs.length < 20 at h; omega
  wa_step_straight
  rw [hWLenEq, bv64_ult_lit hWLt64 (by decide)]
  refine wp_jnz_split (fun _ => by t_wp_unfold; exact hRet0) (fun hw32 => ?_)
  have hW32 : 32 ≤ wordBs.length := by
    have h := of_decide_eq_false hw32; change ¬ wordBs.length < 32 at h; omega
  wa_step_straight
  rw [hWitLenEq, bv64_ult_lit hWitLt64 (by decide)]
  refine wp_jnz_split (fun _ => by t_wp_unfold; exact hRet0) (fun hwit16 => ?_)
  have hWit16 : 16 ≤ witBs.length := by
    have h := of_decide_eq_false hwit16; change ¬ witBs.length < 16 at h; omega
  wa_step_straight
  refine ⟨_, loadVal_u32_At_zero (by omega) hA64 hmA, ?_⟩
  refine wp_jnz_eq32_split (fun hAMagBv => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hAMag : rdU32At aigBs 0 = wag1Magic := (bv32_eq_iff _ wag1Magic).mp hAMagBv
  wa_step_straight
  refine ⟨_, loadVal_u32_At_zero (by omega) hW64 hmW, ?_⟩
  refine wp_jnz_eq32_split (fun _ => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  wa_step_straight
  refine ⟨_, loadVal_u32_At_zero (by omega) hWit64 hmWit, ?_⟩
  refine wp_jnz_eq32_split (fun _ => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hA64 hmA, ?_⟩
  simp only [extuw_toBitVec]
  let nI := (rdU32At aigBs 4).toNat; let nL := (rdU32At aigBs 8).toNat
  let nO := (rdU32At aigBs 12).toNat; let nG := (rdU32At aigBs 16).toNat
  have hnILt : nI < 2 ^ 32 := (rdU32At aigBs 4).toNat_lt
  have hnLLt : nL < 2 ^ 32 := (rdU32At aigBs 8).toNat_lt
  have hnOLt : nO < 2 ^ 32 := (rdU32At aigBs 12).toNat_lt
  have hnGLt : nG < 2 ^ 32 := (rdU32At aigBs 16).toNat_lt
  rw [bv64_ofNat_add (by omega : nI + nL < 2 ^ 64),
    bv64_ofNat_add_lit (nI + nL) 1 (by omega),
    bv64_ofNat_add (by omega : nI + nL + 1 + nG < 2 ^ 64),
    bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hTotOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hATot : nI + nL + 1 + nG < 0x04000000 := of_decide_eq_true hTotOk
  wa_step_straight
  rw [bv64_ule_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hOOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hAOBd : nO ≤ 1048576 := of_decide_eq_true hOOk
  wa_step_straight
  rw [bv64_8mul_toNat (by omega : nG < 2 ^ 64),
    bv64_ofNat_add (by omega : nL + nO < 2 ^ 64),
    show (BitVec.ofNat 64 (nL + nO) <<< 2) = BitVec.ofNat 64 (4 * (nL + nO)) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nL + nO) (s := 2) (by omega),
    bv64_lit_add_ofNat 20 (8 * nG) (by omega),
    bv64_ofNat_add (by omega : 20 + 8 * nG + 4 * (nL + nO) < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hALenOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hALen : aigBs.length = 20 + 8 * nG + 4 * nL + 4 * nO := by
    have := (bv64_ofNat_eq_iff hALt64 (by omega)).mp hALenOk; omega
  have hAWf : AigBufWf aigBs := ⟨hA20, hA64, hATot, hAOBd, hALen, hAMag⟩
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 24) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 28) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let nInS := (rdU32At wordBs 4).toNat; let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat; let nOutS := (rdU32At wordBs 16).toNat
  let nC := (rdU32At wordBs 20).toNat
  have hnInSLt : nInS < 2 ^ 32 := (rdU32At wordBs 4).toNat_lt
  have hnRegSLt : nRegS < 2 ^ 32 := (rdU32At wordBs 8).toNat_lt
  have hnStLt : nSt < 2 ^ 32 := (rdU32At wordBs 12).toNat_lt
  have hnOutSLt : nOutS < 2 ^ 32 := (rdU32At wordBs 16).toNat_lt
  have hnCLt : nC < 2 ^ 32 := (rdU32At wordBs 20).toNat_lt
  have hwInBLt : (rdU32At wordBs 24).toNat < 2 ^ 32 := (rdU32At wordBs 24).toNat_lt
  have hwRegBLt : (rdU32At wordBs 28).toNat < 2 ^ 32 := (rdU32At wordBs 28).toNat_lt
  refine wp_jnz_eq_split (fun hInBEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hWInB : (rdU32At wordBs 24).toNat = nI := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hInBEq
  wa_step_straight
  refine wp_jnz_eq_split (fun hRegBEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hWRegB : (rdU32At wordBs 28).toNat = nL :=
    (bv64_ofNat_eq_iff (by omega) (by omega)).mp hRegBEq
  wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hInSOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hInSBd : nInS < 0x1000000 := of_decide_eq_true hInSOk
  wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hRegSOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hRegSBd : nRegS < 0x1000000 := of_decide_eq_true hRegSOk
  wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hOutSOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hOutSBd : nOutS < 0x1000000 := of_decide_eq_true hOutSOk
  wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hStOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hStBd : nSt < 0x1000000 := of_decide_eq_true hStOk
  wa_step_straight; rw [bv64_ult_lit (by omega) (by decide)]
  refine wp_jnz_split (fun hCOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hCBd : nC < 0x10000000 := of_decide_eq_true hCOk
  wa_step_straight
  rw [bv64_ofNat_add (by omega : nInS + nRegS < 2 ^ 64),
    bv64_ofNat_add (by omega : nInS + nRegS + nOutS < 2 ^ 64),
    show (BitVec.ofNat 64 (nInS + nRegS + nOutS) <<< 2) =
        BitVec.ofNat 64 (4 * (nInS + nRegS + nOutS)) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nInS + nRegS + nOutS) (s := 2) (by omega),
    bv64_lit_add_ofNat 32 (4 * (nInS + nRegS + nOutS)) (by omega),
    bv64_mul_lit nSt 20 (by omega) (by omega) (by decide), show nSt * 20 = 20 * nSt by omega,
    bv64_ofNat_add (by omega : 32 + 4 * (nInS + nRegS + nOutS) + 20 * nSt < 2 ^ 64),
    bv64_ofNat_add (by omega : nRegS + nOutS < 2 ^ 64),
    show (BitVec.ofNat 64 (nRegS + nOutS) <<< 2) = BitVec.ofNat 64 (4 * (nRegS + nOutS)) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nRegS + nOutS) (s := 2) (by omega),
    bv64_ofNat_add (by omega :
      32 + 4 * (nInS + nRegS + nOutS) + 20 * nSt + 4 * (nRegS + nOutS) < 2 ^ 64),
    show (BitVec.ofNat 64 nC <<< 2) = BitVec.ofNat 64 (4 * nC) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nC) (s := 2) (by omega),
    bv64_ofNat_add (by omega :
      32 + 4 * (nInS + nRegS + nOutS) + 20 * nSt + 4 * (nRegS + nOutS) + 4 * nC < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hWLenOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hWLen : wordBs.length = wrdTotalBytes nInS nRegS nOutS nSt nC := by
    have := (bv64_ofNat_eq_iff hWLt64 (by omega)).mp hWLenOk
    simp only [wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff]; omega
  have hWWf : WordBufWf aigBs wordBs :=
    ⟨hW32, hW64, hWInB, hWRegB, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hWit64 hmWit, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hWit64 hmWit, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hWit64 hmWit, ?_⟩
  simp only [extuw_toBitVec]
  let nSlots := (rdU32At witBs 4).toNat; let nSL := (rdU32At witBs 8).toNat
  let nAux := (rdU32At witBs 12).toNat
  have hnSlotsLt : nSlots < 2 ^ 32 := (rdU32At witBs 4).toNat_lt
  have hnSLLt : nSL < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
  have hnAuxLt : nAux < 2 ^ 32 := (rdU32At witBs 12).toNat_lt
  rw [bv64_ofNat_add (by omega : nInS + nRegS + nSt < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hSlEq => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hSlotsEq : nSlots = nInS + nRegS + nSt :=
    (bv64_ofNat_eq_iff (by omega) (by omega)).mp hSlEq
  wa_step_straight
  rw [bv64_mul_lit nSlots 12 (by omega) (by omega) (by decide),
    show nSlots * 12 = 12 * nSlots by omega,
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    show (BitVec.ofNat 64 nAux <<< 2) = BitVec.ofNat 64 (4 * nAux) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nAux) (s := 2) (by omega),
    bv64_lit_add_ofNat 16 (12 * nSlots) (by omega),
    bv64_ofNat_add (by omega : 16 + 12 * nSlots + 4 * nSL < 2 ^ 64),
    bv64_ofNat_add (by omega : 16 + 12 * nSlots + 4 * nSL + 4 * nAux < 2 ^ 64)]
  refine wp_jnz_eq_split (fun hWitLenOk => ?_) (fun _ => by t_wp_unfold; exact hRet0)
  have hWitLen : witBs.length = 16 + 12 * nSlots + 4 * nSL + 4 * nAux :=
    (bv64_ofNat_eq_iff hWitLt64 (by omega)).mp hWitLenOk
  have hWitWf : WitBufWf wordBs witBs := ⟨hWit16, hWit64, hSlotsEq, hWitLen⟩
  refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ AigTopoWfRaw aigBs)))
    (hAigWf (aig, ()) m _ X ⟨aigBs, _, hAWf, hmA, fun rc h => ⟨rfl, h⟩⟩)
    fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
  rcases hm1 with rfl; wa_step_straight
  rcases hrc1 with rfl | ⟨rfl, hTopo⟩
  · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
  · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
    refine stepCall (fun (rc, ()) m2 =>
      m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
        InSlotsOkRaw aigBs wordBs witBs ∧ RegSlotsOkRaw aigBs wordBs witBs ∧
        OutSlotsOkRaw aigBs wordBs witBs)))
      (hSlotsIo (aig, word, wit, ()) m _ X ⟨aigBs, wordBs, witBs, R, hAWf, hWWf, hWitWf, hm,
        fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2, hrc2⟩ => ?_
    rcases hm2 with rfl; wa_step_straight
    rcases hrc2 with rfl | ⟨rfl, hInOk, hRegOk, hOutOk⟩
    · refine wp_jnz_eq_split (fun _ => by t_wp_unfold; exact hRet0) (fun h => absurd rfl h)
    · refine wp_jnz_eq_split (fun h => absurd h (by decide)) (fun _ => ?_)
      wa_step_straight
      by_cases hSt0 : nSt = 0
      · refine wp_jnz_eq_split (fun _ => by
            t_wp_unfold
            exact hQ 1#64 (Or.inr rfl) (fun _ => wordAigOk_of_checks hAWf hWWf hWitWf hTopo
              hInOk hRegOk hOutOk (fun _ _ _ _ s hs => by omega)))
          (fun hne => absurd (congrArg (BitVec.ofNat 64) hSt0) hne)
      · have hStNe : BitVec.ofNat 64 nSt ≠ 0#64 := fun h =>
          hSt0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
        refine wp_jnz_eq_split (fun h => absurd h hStNe) (fun _ => ?_)
        wa_step_straight
        rw [bv64_lit_add wit 16 (12 * nSlots) (by omega)]
        have hPrior0 : PriorSlotsFit witBs (nInS + nRegS) := by
          intro u hu; by_cases huIn : u < nInS
          · have h := hInOk.2 u huIn; rw [h.1]; exact h.2.1
          · have hk : u - nInS < nRegS := by omega
            have h := hRegOk.2 (u - nInS) hk
            have heq : nInS + (u - nInS) = u := by omega
            rw [heq] at h; rw [h.1]; exact h.2.1
        let stmtProp (sLim : Nat) : Prop :=
          PriorSlotsFit witBs (nInS + nRegS + sLim) ∧
          ∀ (g : Aig), g.A = nI + nL → ∀ (hSz : g.nodes.size = nG),
            (∀ i (hi : i < nG), g.nodes[i]'(by omega) =
              (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) →
            ∀ s < sLim, StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s
        have hStOff0Eq : 32 + 4 * (nInS + nRegS + nOutS) = wrdStmtOff nInS nRegS nOutS := by
          unfold wrdStmtOff; omega
        refine wp_loop_break_group
          (fun () mEnd => m = mEnd ∧ stmtProp nSt)
          (fun rem (sv, ()) mL =>
            ∃ s : Nat, s < nSt ∧ rem = nSt - s ∧ sv = BitVec.ofNat 64 s ∧ m = mL ∧ stmtProp s)
          (fun _ () mEnd ⟨hmEnd, _, hAll⟩ => by
            rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
            exact hQ 1#64 (Or.inr rfl) (fun _ =>
              wordAigOk_of_checks hAWf hWWf hWitWf hTopo hInOk hRegOk hOutOk hAll))
          ?_
          (fun _ L _ hL => by
            t_wp_unfold
            exact hL nSt (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
              by simpa using hPrior0, fun _ _ _ _ s hs => absurd hs (Nat.not_lt_zero s)⟩)
        rintro B L rem ⟨sv, ⟨⟩⟩ mL hB hL ⟨s, hsLt, hrem, rfl, rfl, hPriorS, hStInv⟩
        dsimp only [Blocks.get_here]; wa_step_straight
        let slot := nInS + nRegS + s
        rw [bv64_ofNat_add (by omega : nInS + nRegS + s < 2 ^ 64),
          bv64_mul_lit slot 12 (by omega) (by omega) (by decide),
          show slot * 12 = 12 * slot by omega,
          bv64_lit_add wit 16 (12 * slot) (by omega)]
        refine ⟨_, loadVal_u32_At (off := 16 + 12 * slot) (by omega) hWit64 hmWit, ?_⟩
        rw [bv64_add_lit wit (16 + 12 * slot) 4 (by omega)]
        refine ⟨_, loadVal_u32_At (off := 16 + 12 * slot + 4) (by omega) hWit64 hmWit, ?_⟩
        simp only [extuw_toBitVec]
        let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
        let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
        have houtOffLt : outOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * slot)).toNat_lt
        have houtWLt : outW < 2 ^ 32 := (rdU32At witBs (16 + 12 * slot + 4)).toNat_lt
        rw [bv64_ofNat_add (by omega : outOff + outW < 2 ^ 64),
          bv64_ule_ofNat (by omega) (by omega)]
        refine wp_jnz_split (fun hoFit => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have houtFit : outOff + outW ≤ nSL := of_decide_eq_true hoFit
        wa_step_straight; rw [bv64_ule_lit (by omega) (by decide)]
        refine wp_jnz_split (fun hwBd => ?_) (fun _ => by t_wp_unfold; exact hRet0)
        have houtBd : outW ≤ waMaxWidth := of_decide_eq_true hwBd
        wa_step_straight
        let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
        have hstFit : stOff + 20 ≤ wordBs.length := by
          simp only [stOff, wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff,
            wrdStmtOff] at hWLen ⊢
          omega
        have hst64 : stOff < 2 ^ 64 :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) hstFit) hW64
        rw [show (BitVec.ofNat 64 outOff <<< 2) = BitVec.ofNat 64 (4 * outOff) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := outOff) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : 16 + 12 * nSlots + 4 * outOff < 2 ^ 64),
            bv64_mul_lit s 20 (by omega) (by omega) (by decide), show s * 20 = 20 * s by omega,
            hStOff0Eq, bv64_ofNat_add (x := wrdStmtOff nInS nRegS nOutS) (y := 20 * s) hst64]
        refine ⟨_, loadVal_u32_At (off := stOff) (by omega) hW64 hmW, ?_⟩
        simp only [extuw_toBitVec]
        have hPriorNext : PriorSlotsFit witBs (nInS + nRegS + (s + 1)) := by
          intro u hu; by_cases hus : u < slot
          · exact hPriorS u hus
          · have hueq : u = slot := by omega
            subst hueq; exact houtFit
        have hAfterOp :
            ∀ {rc : BitVec 64},
              (rc = 0#64 ∨ (rc = 1#64 ∧
                ∀ (g : Aig), g.A = nI + nL → ∀ (hSz : g.nodes.size = nG),
                  (∀ i (hi : i < nG), g.nodes[i]'(by omega) =
                    (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) →
                  StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s)) →
              (rc = 0#64 → Q (0#64, ()) m) ∧
              (rc ≠ 0#64 →
                ((BitVec.ofNat 64 s + 1).ult (BitVec.ofNat 64 nSt) = true →
                  L (BitVec.ofNat 64 s + 1, ()) m) ∧
                ((BitVec.ofNat 64 s + 1).ult (BitVec.ofNat 64 nSt) = false → B () m)) := by
          intro rc hrc
          rcases hrc with rfl | ⟨rfl, hStmtS⟩
          · exact ⟨fun _ => hRet0, fun h => absurd rfl h⟩
          · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            rw [bv64_ofNat_add_lit s 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hStInv' : stmtProp (s + 1) := by
              refine ⟨hPriorNext, fun g hA hSz hNd q hq => ?_⟩
              by_cases hqs : q < s
              · exact hStInv g hA hSz hNd q hqs
              · have hqeq : q = s := by omega
                subst hqeq; exact hStmtS g hA hSz hNd
            refine ⟨fun hmore => hL (nSt - (s + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
                ⟨s + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hStInv'⟩,
              fun hdone => ?_⟩
            have hseq : s + 1 = nSt := by have := of_decide_eq_false hdone; omega
            exact hB () _ ⟨rfl, hseq ▸ hStInv'⟩
        refine wp_jnz_split (fun _ => ?_) (fun _ => ?_)
        · refine stepCall (fun (rc, ()) m1 =>
            m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              ∀ (g : Aig), g.A = nI + nL → ∀ (hSz : g.nodes.size = nG),
                (∀ i (hi : i < nG), g.nodes[i]'(by omega) =
                  (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) →
                StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s)))
            (hWireOp (word, wit, BitVec.ofNat 64 stOff, BitVec.ofNat 64 slot,
              wit + BitVec.ofNat 64 (16 + 12 * nSlots + 4 * outOff), BitVec.ofNat 64 outW, ())
              m _ X ⟨aigBs, wordBs, witBs, s, _, _, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd,
                hPriorS, rfl, rfl, rfl, rfl, hmW, hmWit, fun rc h => ⟨rfl, by
                  rcases h with rfl | ⟨rfl, hw⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨rfl, fun g _ _ _ => hw g⟩⟩⟩)
            fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => by rcases hm1' with rfl; t_wp_unfold; exact hAfterOp hrc
        · refine stepCall (fun (rc, ()) m1 =>
            m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              ∀ (g : Aig), g.A = nI + nL → ∀ (hSz : g.nodes.size = nG),
                (∀ i (hi : i < nG), g.nodes[i]'(by omega) =
                  (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) →
                StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s)))
            (hGateOp (aig, word, wit, BitVec.ofNat 64 stOff, BitVec.ofNat 64 slot,
              wit + BitVec.ofNat 64 (16 + 12 * nSlots + 4 * outOff), ())
              m _ X ⟨aigBs, wordBs, witBs, s, R, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd,
                hPriorS, rfl, rfl, rfl, hm, fun rc h => ⟨rfl, h⟩⟩)
            fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => by rcases hm1' with rfl; t_wp_unfold; exact hAfterOp hrc

/-! ## 2. Verified `Env`, `ModuleOk`, and Arch-Free `QbeUnit` (`<= std3`) -/

@[expose] def wordAigEnv : Env :=
  fun f as bs => match f, as, bs with
    | "wa_check_and", [.bits 64, .bits 32, .bits 32, .bits 32], [.bits 64] => waCheckAndSpec
    | "wa_check_xor", [.bits 64, .bits 32, .bits 32, .bits 32, .bits 32, .bits 32], [.bits 64] =>
        waCheckXorSpec
    | "wa_check_ite", [.bits 64, .bits 32, .bits 32, .bits 32, .bits 32, .bits 64], [.bits 64] =>
        waCheckIteSpec
    | "wa_check_fa", [.bits 64, .bits 32, .bits 32, .bits 32, .bits 32, .bits 64], [.bits 64] =>
        waCheckFaSpec
    | "wa_check_addsub", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckAddSubSpec
    | "wa_check_cmp", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckCmpSpec
    | "wa_check_eq", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckEqSpec
    | "wa_check_shift", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckShiftSpec
    | "wa_check_mul", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckMulSpec
    | "wa_check_aig_wf", [.bits 64], [.bits 64] => waCheckAigWfSpec
    | "wa_check_in_slots", [.bits 64, .bits 64, .bits 64], [.bits 64] => waCheckInSlotsSpec
    | "wa_check_reg_slots", [.bits 64, .bits 64, .bits 64], [.bits 64] => waCheckRegSlotsSpec
    | "wa_check_out_slots", [.bits 64, .bits 64, .bits 64], [.bits 64] => waCheckOutSlotsSpec
    | "wa_check_slots_io", [.bits 64, .bits 64, .bits 64], [.bits 64] => waCheckSlotsIoSpec
    | "wa_check_wire_lo",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckWireOpSpec
    | "wa_check_wire_hi",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckWireOpSpec
    | "wa_check_wire_op",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckWireOpSpec
    | "wa_check_gate_hi",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckGateOpSpec
    | "wa_check_gate_lo",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckGateOpSpec
    | "wa_check_gate_op",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        waCheckGateOpSpec
    | "check_word_aig", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        checkWordAigSpec
    | _, _, _ => fun _ _ _ _ => False

public theorem wordAigMod_acyclic : wordAigMod.checkAcyclic = true := by t_kernel_rfl

public theorem waCheckAnd_wf : Fn.Wf waCheckAndFn := by t_wf_reify
public theorem waCheckXor_wf : Fn.Wf waCheckXorFn := by t_wf_reify
public theorem waCheckIte_wf : Fn.Wf waCheckIteFn := by t_wf_reify
public theorem waCheckFa_wf : Fn.Wf waCheckFaFn := by t_wf_reify
public theorem waCheckAddSub_wf : Fn.Wf waCheckAddSubFn := by t_wf_reify
public theorem waCheckCmp_wf : Fn.Wf waCheckCmpFn := by t_wf_reify
public theorem waCheckEq_wf : Fn.Wf waCheckEqFn := by t_wf_reify
public theorem waCheckShift_wf : Fn.Wf waCheckShiftFn := by t_wf_reify
public theorem waCheckMul_wf : Fn.Wf waCheckMulFn := by t_wf_reify
public theorem waCheckAigWf_wf : Fn.Wf waCheckAigWfFn := by t_wf_reify
public theorem waCheckInSlots_wf : Fn.Wf waCheckInSlotsFn := by t_wf_reify
public theorem waCheckRegSlots_wf : Fn.Wf waCheckRegSlotsFn := by t_wf_reify
public theorem waCheckOutSlots_wf : Fn.Wf waCheckOutSlotsFn := by t_wf_reify
public theorem waCheckSlotsIo_wf : Fn.Wf waCheckSlotsIoFn := by t_wf_reify
public theorem waCheckWireLo_wf : Fn.Wf waCheckWireLoFn := by t_wf_reify
public theorem waCheckWireHi_wf : Fn.Wf waCheckWireHiFn := by t_wf_reify
public theorem waCheckWireOp_wf : Fn.Wf waCheckWireOpFn := by t_wf_reify
public theorem waCheckGateHi_wf : Fn.Wf waCheckGateHiFn := by t_wf_reify
public theorem waCheckGateLo_wf : Fn.Wf waCheckGateLoFn := by t_wf_reify
public theorem waCheckGateOp_wf : Fn.Wf waCheckGateOpFn := by t_wf_reify
public theorem checkWordAig_wf : Fn.Wf checkWordAigFn := by t_wf_reify

public theorem wordAigMod_fn_wf : ∀ fn ∈ wordAigMod.fns, fn.Wf := by
  intro fn hfn
  simp only [wordAigMod, wordAigFns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact waCheckAnd_wf
  · exact waCheckXor_wf
  · exact waCheckIte_wf
  · exact waCheckFa_wf
  · exact waCheckAddSub_wf
  · exact waCheckCmp_wf
  · exact waCheckEq_wf
  · exact waCheckShift_wf
  · exact waCheckMul_wf
  · exact waCheckAigWf_wf
  · exact waCheckInSlots_wf
  · exact waCheckRegSlots_wf
  · exact waCheckOutSlots_wf
  · exact waCheckSlotsIo_wf
  · exact waCheckWireLo_wf
  · exact waCheckWireHi_wf
  · exact waCheckWireOp_wf
  · exact waCheckGateHi_wf
  · exact waCheckGateLo_wf
  · exact waCheckGateOp_wf
  · exact checkWordAig_wf

public theorem wordAigMod_ok : ModuleOk wordAigEnv wordAigMod :=
  Module.moduleOk_of_checkAcyclic wordAigMod_acyclic wordAigMod_fn_wf
    (fun _ h xs m Q X hc => by
      simp only [wordAigMod, wordAigFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact waCheckAnd_wp wordAigEnv xs m Q X hc
      · exact waCheckXor_wp wordAigEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckIte_wp wordAigEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckFa_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckAddSub_wp wordAigEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckCmp_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckEq_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckShift_wp wordAigEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckMul_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckAigWf_wp wordAigEnv xs m Q X hc
      · exact waCheckInSlots_wp wordAigEnv xs m Q X hc
      · exact waCheckRegSlots_wp wordAigEnv xs m Q X hc
      · exact waCheckOutSlots_wp wordAigEnv xs m Q X hc
      · exact waCheckSlotsIo_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckWireLo_wp wordAigEnv xs m Q X hc
      · exact waCheckWireHi_wp wordAigEnv xs m Q X hc
      · exact waCheckWireOp_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckGateHi_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckGateLo_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact waCheckGateOp_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact checkWordAig_wp wordAigEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc)

/-- Arch-free verified `QbeUnit` for native `WordNetlist → AigerSeq` lowering verification. -/
@[expose] def wordAigUnit : QbeUnit :=
  ⟨wordAigMod, wordAigEnv, wordAigMod_ok⟩

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
