module

public import LeanQbe.T.Examples.Cec.Src.AigStrash
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_mk_and
public import LeanQbe.T.Examples.Cec.Proofs.AigStrash.HtLemmas
import LeanQbe.T.Examples.Cec.Proofs.AigStrash.StrashLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.AigStrash

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.AigStrash
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem ma_pos_of_ge {n : Nat} (h : 16 ≤ n) : 0 < n := by omega

private theorem ma_pres_push {s : CecCtxState}
    (hLt : s.new_len.toNat < s.new_cap.toNat) :
    StrashHdrPreserved s { s with new_len := s.new_len + 1#32 } := by
  have hCapLt := s.new_cap.isLt
  refine ⟨rfl, ?_⟩
  change s.new_len.toNat ≤ (s.new_len + 1#32).toNat
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ma_ext_push {s : CecCtxState} {ng : Bitblast.Ref.Aig} (a b : BitVec 32)
    (hSz : s.new_len.toNat = ng.A + 1 + ng.nodes.size)
    (hLt : s.new_len.toNat < s.new_cap.toNat)
    (hCapB : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat) :
    NgExtends ng { ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) } := by
  have hMax : cecMaxNodesNat + 4 * cecMaxOutNat < 2 ^ 30 := by decide
  exact ngExtends_push a b (by omega)

private theorem ma_sub_succ_lt {p n : Nat} (h : p < n) : n - (p + 1) < n - p := by omega
private theorem ma_lt_prev {t p : Nat} (h1 : t < p + 1) (h2 : t ≠ p) : t < p := by omega
private theorem ma_ld_lt {x nl nc len : Nat} (h1 : x < nl) (h2 : nl ≤ nc) (h3 : len = nc) :
    x < len := by omega

public theorem cec_mk_and_wp (Γ : Env) (hHash : Γ.Has "bv_hash_pair" cecBvHashPairSpec) :
    ∀ xs m Q X, cecMkAndSpec xs m Q X → Func.wp Γ cec_mk_and_body xs m Q X := by
  rintro ⟨cx, lhs, rhs, ⟨⟩⟩ m Q X ⟨s, newW, ht, ng, R, hInv, hMem, hQ⟩
  have hMem0 := hMem
  have hNgRefl : NgExtends ng ng := by simp [NgExtends]
  have hPresRefl : StrashHdrPreserved s s := ⟨rfl, Nat.le_refl _⟩
  rw [strashStateMem, cecCtxMem_eq_At] at hMem
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 4294967295#32 s newW ht ng m hInv hPresRefl hNgRefl hMem0
          (fun h => absurd rfl h)
    · ftactic =>
        exact hQ 4294967295#32 s newW ht ng m hInv hPresRefl hNgRefl hMem0
          (fun h => absurd rfl h)
    · ftactic =>
        have hR : (rhs >>> 1).toNat < s.new_len.toNat :=
          Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (rhs >>> OfNat.ofNat 1).toNat›
        have hEq : lhs = 0#32 := ‹lhs = 0›
        subst hEq
        exact hQ 0#32 s newW ht ng m hInv hPresRefl hNgRefl hMem0
          (fun _ => mkAndPost_trivial_zero_l hInv hR)
    · ftactic =>
        have hL : (lhs >>> 1).toNat < s.new_len.toNat :=
          Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (lhs >>> OfNat.ofNat 1).toNat›
        have hEq : rhs = 0#32 := ‹rhs = 0›
        subst hEq
        exact hQ 0#32 s newW ht ng m hInv hPresRefl hNgRefl hMem0
          (fun _ => mkAndPost_trivial_zero_r hInv hL)
    · ftactic =>
        have hR : (rhs >>> 1).toNat < s.new_len.toNat :=
          Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (rhs >>> OfNat.ofNat 1).toNat›
        have hEq : lhs = 1#32 := ‹lhs = 1›
        subst hEq
        exact hQ rhs s newW ht ng m hInv hPresRefl hNgRefl hMem0
          (fun _ => mkAndPost_trivial_one_l hInv hR)
    · ftactic =>
        have hL : (lhs >>> 1).toNat < s.new_len.toNat :=
          Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (lhs >>> OfNat.ofNat 1).toNat›
        have hEq : rhs = 1#32 := ‹rhs = 1›
        subst hEq
        exact hQ lhs s newW ht ng m hInv hPresRefl hNgRefl hMem0
          (fun _ => mkAndPost_trivial_one_r hInv hL)
    · ftactic =>
        have hL : (lhs >>> 1).toNat < s.new_len.toNat :=
          Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (lhs >>> OfNat.ofNat 1).toNat›
        have hEq : lhs = rhs := ‹lhs = rhs›
        subst hEq
        exact hQ lhs s newW ht ng m hInv hPresRefl hNgRefl hMem0
          (fun _ => mkAndPost_trivial_same hInv hL)
    · ftactic =>
        have hR : (rhs >>> 1).toNat < s.new_len.toNat :=
          Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (rhs >>> OfNat.ofNat 1).toNat›
        have hEq : lhs = rhs ^^^ 1#32 := ‹lhs = rhs ^^^ 1›
        subst hEq
        exact hQ 0#32 s newW ht ng m hInv hPresRefl hNgRefl hMem0
          (fun _ => mkAndPost_trivial_compl hInv hR)
    · ftactic =>
        have hLhsLen : (lhs >>> 1).toNat < s.new_len.toNat :=
          Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (lhs >>> OfNat.ofNat 1).toNat›
        have hR : (rhs >>> 1).toNat < s.new_len.toNat :=
          Nat.lt_of_not_le ‹¬ s.new_len.toNat ≤ (rhs >>> OfNat.ofNat 1).toNat›
        have hL0 : lhs ≠ 0#32 := ‹¬ lhs = 0›
        have hR0 : rhs ≠ 0#32 := ‹¬ rhs = 0›
        have hL1 : lhs ≠ 1#32 := ‹¬ lhs = 1›
        have hR1 : rhs ≠ 1#32 := ‹¬ rhs = 1›
        have hLR : lhs ≠ rhs := ‹¬ lhs = rhs›
        have hLO : lhs ≠ rhs ^^^ 1#32 := ‹¬ lhs = rhs ^^^ 1›
        sym =>
          fjoin (fun (a, b, ()) (m' : Mem 64) => m' = m ∧ 2 ≤ a.toNat ∧ 2 ≤ b.toNat ∧
            a.toNat ≤ b.toNat ∧ (a >>> 1).toNat < s.new_len.toNat ∧
            (b >>> 1).toNat < s.new_len.toNat ∧ a ≠ b ∧ a ≠ b ^^^ 1#32 ∧
            ∀ ρ, (ng.evalLit ρ ⟨a⟩ && ng.evalLit ρ ⟨b⟩) =
              (ng.evalLit ρ ⟨lhs⟩ && ng.evalLit ρ ⟨rhs⟩))
          · tactic =>
              rename_i _J a b m1 hm1 ha2 hb2 hab haLen hbLen hNe hOpp hEv
              subst hm1
              have hCapPos : 0 < s.ht_cap.toNat := ma_pos_of_ge hInv.2.2.1
              have hStartMod : ((cecHashPairSpecVal a b) &&& (s.ht_cap - 1#32)).toNat =
                  (cecHashPairSpecVal a b).toNat % s.ht_cap.toNat :=
                and_pow2_sub_one_toNat _ _ hInv.2.2.2.2.1 hCapPos
              sym =>
                fsteps
                fcall hHash
                fsteps_nogrp
                ftactic =>
                  floop (slot : BitVec 32) (probe : BitVec 32)
                    inv (hMod : ((cecHashPairSpecVal a b).toNat % s.ht_cap.toNat +
                          probe.toNat) % s.ht_cap.toNat = slot.toNat)
                        (hProbeLe : probe.toNat ≤ s.ht_cap.toNat)
                        (hChain : ∀ t < probe.toNat, ∃ e,
                          ht[((cecHashPairSpecVal a b).toNat % s.ht_cap.toNat + t) %
                            s.ht_cap.toNat]? = some e ∧ e ≠ cecNone32)
                    mem (fun m' => m' = m1)
                    decreasing (s.ht_cap.toNat - probe.toNat)
                  · apply hJ
                    have hMod0 : ((cecHashPairSpecVal a b).toNat % s.ht_cap.toNat +
                        (0#32 : BitVec 32).toNat) % s.ht_cap.toNat =
                        (cecHashPairSpecVal a b &&& (s.ht_cap - 1#32)).toNat := by
                      rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero,
                        Nat.mod_eq_of_lt (Nat.mod_lt _ hCapPos), hStartMod]
                    exact ⟨(), hMod0, Nat.zero_le _,
                      fun _ ht => absurd ht (Nat.not_lt_zero _), rfl⟩
                  · subst hm
                    have hSlotLt : slot.toNat < s.ht_cap.toNat := by
                      rw [← hMod]; exact Nat.mod_lt _ hCapPos
                    have hSlotLtHt : slot.toNat < ht.length := hInv.2.1.symm ▸ hSlotLt
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hQ 4294967295#32 s newW ht ng mL hInv hPresRefl
                            hNgRefl hMem0 (fun h => absurd rfl h)
                      · ftactic =>
                          have hLtCap : s.new_len.toNat < s.new_cap.toNat :=
                            Nat.lt_of_not_le ‹¬ s.new_cap.toNat ≤ s.new_len.toNat›
                          have hNewLt : s.new_len.toNat < newW.length :=
                            hInv.1.2.2.2.2.2.1.symm ▸ hLtCap
                          have hPrLt : probe.toNat < s.ht_cap.toNat :=
                            ‹probe.toNat < s.ht_cap.toNat›
                          have hEmpty : ht[slot.toNat]? = some cecNone32 := by
                            rw [List.getElem?_eq_getElem hSlotLtHt]
                            exact congrArg some ‹ht[slot.toNat] = 4294967295›
                          sym =>
                            fsteps
                            ftactic =>
                              rename_i m1' pkNew hPkNew hLenNew hm1' m2' hm2'
                                mF pkHt hPkHt hLenHt hmF
                              let s' : CecCtxState :=
                                { s with new_len := s.new_len + 1#32 }
                              let ng' : Bitblast.Ref.Aig :=
                                { ng with nodes := ng.nodes.push (⟨a⟩, ⟨b⟩) }
                              have hNew' : NewAigInv s' pkNew ng' := by
                                rw [hPkNew]
                                exact newAigInv_push hInv.1 hLtCap ha2 hb2 hab haLen
                                  hbLen
                              have hHt' : HtInv s' pkNew pkHt := by
                                rw [hPkNew, hPkHt]
                                exact htInv_insert hInv.1 hInv.2 hLtCap hSlotLt hEmpty
                                  hPrLt hMod hChain
                              have hPres' : StrashHdrPreserved s s' :=
                                ma_pres_push hLtCap
                              have hExt' : NgExtends ng ng' :=
                                ma_ext_push a b hInv.1.2.2.1 hLtCap hInv.1.2.2.2.2.1
                              have hMem' : (strashStateMem cx s' pkNew pkHt ⋆ R) mF := by
                                rw [strashStateMem, cecCtxMem_eq_At]
                                dsimp only [s']
                                rw [← toCecCtx_set_new_len]
                                framecalc
                              have hOut :=
                                mkAndPost_push hInv.1 hLtCap hLhsLen hR haLen hbLen hEv
                              rw [← mul2_eq_shl1] at hOut
                              exact hQ (s.new_len * 2#32) s' pkNew pkHt ng' mF
                                ⟨hNew', hHt'⟩ hPres' hExt' hMem' (fun _ => hOut.2)
                      · ftactic =>
                          have hPrLt : probe.toNat < s.ht_cap.toNat :=
                            ‹probe.toNat < s.ht_cap.toNat›
                          have hOcc : ht[slot.toNat] ≠ cecNone32 :=
                            ‹¬ ht[slot.toNat] = 4294967295›
                          sym =>
                            fjoin (fun (_ : Tup Val []) (m' : Mem 64) => m' = mL)
                            · tactic =>
                                rename_i _J1 _st ml hml
                                subst hml
                                have hMod' :
                                    ((cecHashPairSpecVal a b &&& (s.ht_cap - 1#32)).toNat +
                                      probe.toNat) % s.ht_cap.toNat = slot.toNat := by
                                  rw [hStartMod]; exact hMod
                                have hP := probe_slot_step hInv.2.2.2.2.1 hInv.2.2.1
                                  hInv.2.2.2.1 hPrLt hMod'
                                rw [hStartMod] at hP
                                have hP1 : ((slot + 1) &&& (s.ht_cap - 1)).toNat =
                                    ((cecHashPairSpecVal a b).toNat % s.ht_cap.toNat +
                                      (probe.toNat + 1)) % s.ht_cap.toNat := hP.1
                                have hP2 : (probe + 1).toNat = probe.toNat + 1 := hP.2
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine ⟨(), ⟨hP2.symm ▸ hP1.symm,
                                      hP2.symm ▸ Nat.succ_le_of_lt hPrLt, ?_, rfl⟩,
                                      hP2.symm ▸ ma_sub_succ_lt hPrLt⟩
                                    intro t htLt
                                    rw [hP2] at htLt
                                    by_cases htEq : t = probe.toNat
                                    · subst htEq
                                      rw [hMod, List.getElem?_eq_getElem hSlotLtHt]
                                      exact ⟨ht[slot.toNat], rfl, hOcc⟩
                                    · exact hChain t (ma_lt_prev htLt htEq)
                            · fsteps
                              · tactic =>
                                  have hNpiLt : s.n_pi.toNat < ht[slot.toNat].toNat :=
                                    ‹s.n_pi.toNat < ht[slot.toNat].toNat›
                                  have hLenLt : ht[slot.toNat].toNat < s.new_len.toNat :=
                                    ‹ht[slot.toNat].toNat < s.new_len.toNat›
                                  have hLdLtNew : ht[slot.toNat].toNat < newW.length :=
                                    ma_ld_lt hLenLt hInv.1.2.2.2.1 hInv.1.2.2.2.2.2.1
                                  sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        have hWord : newW[ht[slot.toNat].toNat]? =
                                            some (encodeGate64 ⟨a⟩ ⟨b⟩) := by
                                          rw [List.getElem?_eq_getElem hLdLtNew]
                                          exact congrArg some ‹newW[ht[slot.toNat].toNat] = _›
                                        have hPost :=
                                          mkAndPost_hit hInv hNpiLt hLenLt hWord
                                            hLhsLen hR hEv
                                        rw [← mul2_eq_shl1] at hPost
                                        exact hQ (ht[slot.toNat] * 2#32) s newW ht ng mL
                                          hInv hPresRefl hNgRefl hMem0 (fun _ => hPost.2)
                                    · tactic => rfl
                              · tactic => rfl
                              · tactic => rfl
                      · ftactic =>
                          exact hQ 4294967295#32 s newW ht ng mL hInv hPresRefl
                            hNgRefl hMem0 (fun h => absurd rfl h)
          · fsteps_nogrp
            · tactic =>
                refine ⟨rfl, bv32_ge2_of_ne01 hR0 hR1, bv32_ge2_of_ne01 hL0 hL1,
                  Nat.le_of_lt ‹rhs.toNat < lhs.toNat›, hR, hLhsLen, Ne.symm hLR,
                  xor1_ne_comm hLO, fun ρ => by rw [Bool.and_comm]⟩
            · tactic =>
                exact ⟨rfl, bv32_ge2_of_ne01 hL0 hL1, bv32_ge2_of_ne01 hR0 hR1,
                  Nat.le_of_not_lt ‹¬ rhs.toNat < lhs.toNat›, hLhsLen, hR, hLR, hLO, fun _ => rfl⟩

end LeanQbe.T.Examples.Cec.Proofs.AigStrash