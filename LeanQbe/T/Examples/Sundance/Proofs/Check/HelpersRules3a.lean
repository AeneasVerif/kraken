/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: Datatype Table & Split Checkers (`HelpersRules3a`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) 4 DT helpers in
`Sundance/Check/Rules.lean`:
- `sc_dt_find_ctor`
- `sc_dt_find_pair`
- `sc_dt_term_ctor`
- `sc_check_dt_split`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Rules
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem dtRaw_decode_of_prob {prob : SundanceProb} {probBytes : List UInt8}
    (hprob : decodeProbBytes? probBytes = some prob) :
    decodeDtTableAux prob.dtRaw prob.dtRaw.size 0 [] = some prob.dts := by
  have he := decodeProbBytes?_elim hprob
  exact he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem dtRaw_get_eq {prob : SundanceProb} {probBytes : List UInt8}
    (hv : ProbWireView probBytes prob) {idx : Nat} (hi : idx < prob.dtRaw.size) :
    prob.dtRaw[idx] = rd32Bs probBytes (prob.hdr.layout.dtOff + 4 * idx) := by
  have h := hv.dt_get idx hi
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at h
  exact h

private theorem decodeDtCtorsAux_size {ws : Array UInt32} :
    ∀ {rem pos : Nat} {acc : List DtCtorWire} {ctors : Array DtCtorWire} {endPos : Nat},
      decodeDtCtorsAux ws rem pos acc = some (ctors, endPos) →
      ctors.size = acc.length + rem
  | 0, _, _, _, _, h => by
    simp only [decodeDtCtorsAux, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | rem + 1, _, _, _, _, h => by
    obtain ⟨_, _, _, hnext⟩ := decodeDtCtorsAux_step h
    have hsz := decodeDtCtorsAux_size hnext
    simp at hsz; omega

private theorem decodeDtCtorsAux_getElem {ws : Array UInt32} :
    ∀ {rem pos : Nat} {acc : List DtCtorWire} {ctors : Array DtCtorWire} {endPos : Nat}
      (h : decodeDtCtorsAux ws rem pos acc = some (ctors, endPos))
      (j : Nat) (hj : j < acc.length),
      ctors[j]'(by have := decodeDtCtorsAux_size h; omega) =
        acc.reverse[j]'(by simp; omega)
  | 0, _, acc, ctors, endPos, h, j, hj => by
    simp only [decodeDtCtorsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | rem + 1, _, _, _, _, h, j, hj => by
    obtain ⟨_, _, _, hnext⟩ := decodeDtCtorsAux_step h
    have hgj := decodeDtCtorsAux_getElem hnext j (by simp; omega)
    rw [hgj]; simp only [List.reverse_cons]
    exact List.getElem_append_left (by simp; omega)

private theorem decodeDtCtorsAux_zero_pos {ws : Array UInt32} {pos : Nat}
    {acc : List DtCtorWire} {ctors : Array DtCtorWire} {endPos : Nat}
    (h : decodeDtCtorsAux ws 0 pos acc = some (ctors, endPos)) : pos = endPos := by
  simp only [decodeDtCtorsAux, Option.some.injEq, Prod.mk.injEq] at h; exact h.2

private def DtOuterInv (prob : SundanceProb) (mem : Mem 64)
    (st : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (pos, ()) := st
  ml = mem ∧ pos.toNat ≤ prob.dtRaw.size ∧
  ∃ fuel acc, decodeDtTableAux prob.dtRaw fuel pos.toNat acc = some prob.dts

private def DtFindCtorInInv (prob : SundanceProb) (ctors : Array DtCtorWire)
    (endPos nc : Nat) (mem : Mem 64) (st : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (pos, c, ()) := st
  ml = mem ∧ c.toNat ≤ nc ∧ pos.toNat ≤ prob.dtRaw.size ∧
  ∃ acc, decodeDtCtorsAux prob.dtRaw (nc - c.toNat) pos.toNat acc = some (ctors, endPos)

private def DtFindPairInInv (prob : SundanceProb) (dsid sortId c1 c2 : BitVec 64)
    (ctors : Array DtCtorWire) (endPos nc : Nat) (mem : Mem 64)
    (st : Tup Val [i64, i64, i64, i64]) (ml : Mem 64) : Prop :=
  let (pos, f1, f2, c, ()) := st
  ml = mem ∧ c.toNat ≤ nc ∧ pos.toNat ≤ prob.dtRaw.size ∧
  (f1 = 1#64 → dsid = sortId ∧ ∃ dc ∈ ctors.toList, dc.ctorSym.toNat = c1.toNat) ∧
  (f2 = 1#64 → dsid = sortId ∧ ∃ dc ∈ ctors.toList, dc.ctorSym.toNat = c2.toNat) ∧
  ∃ acc, decodeDtCtorsAux prob.dtRaw (nc - c.toNat) pos.toNat acc = some (ctors, endPos)

private def DtSplitOkInv (prob : SundanceProb) (cn : NodeRec) (xTid : TermId)
    (ctors : Array DtCtorWire) (endPos nc : Nat) (mem : Mem 64)
    (st : Tup Val [i64, i64, i64]) (ml : Mem 64) : Prop :=
  let (pos, ok, c, ()) := st
  ml = mem ∧ c.toNat ≤ nc ∧ pos.toNat ≤ prob.dtRaw.size ∧
  (ok = 1#64 → ∀ j (hj : j < c.toNat),
    ∃ lc ln, prob.pool[cn.a0.toNat + j]? = some lc ∧ prob.nodes[lc.toNat]? = some ln ∧
      ln.op = NodeOp.dtTester.toUInt16 ∧ ln.ar = .inline1 ∧ ln.a0 = xTid ∧
      ∃ hc : j < ctors.size, ln.a1 = ctors[j].ctorSym) ∧
  ∃ acc, acc.length = c.toNat ∧
    decodeDtCtorsAux prob.dtRaw (nc - c.toNat) pos.toNat acc = some (ctors, endPos)

private def DtSplitJoinP (prob : SundanceProb) (pos0 endPos : Nat)
    (st : Tup Val [i64]) : Prop :=
  let (posN, ()) := st
  posN.toNat = endPos ∧ pos0 < endPos ∧ endPos ≤ prob.dtRaw.size

private def DtSplitCondP (dsidBv xSidBv ncBv clenBv : BitVec 64) (st : Tup Val [.bool]) : Prop :=
  st.1 = true → dsidBv = xSidBv ∧ ncBv = clenBv

private def DtSymRefCondP (nd : NodeRec) (st : Tup Val [.bool]) : Prop :=
  st.1 = true → (nd.ar = .inline0 ∨ nd.ar = .symRef) ∧ nd.op = NodeOp.symRef.toUInt16

private def DtSymAppCondP (nd : NodeRec) (st : Tup Val [.bool]) : Prop :=
  st.1 = true → nd.ar = .symApp ∧ nd.op = NodeOp.symApp.toUInt16 ∧ 1 ≤ nd.a1.toNat

/-- `sc_dt_find_ctor` satisfies `scDtFindCtorSpec`. -/
theorem sc_dt_find_ctor_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scDtFindCtorSpec xs m Q X →
      Func.wp Γ sc_dt_find_ctor_body xs m Q X := by
  rintro ⟨probPtr, dtOff, nDt, sortId, ctorSym, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hdt, hndt, hQ⟩
  unfold Func.wp sc_dt_find_ctor_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hdtB := hv.dt_bound
  have hdec0 := dtRaw_decode_of_prob hprob
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64]) (DtOuterInv prob mem)
        (fun (pos, ()) _ => prob.dtRaw.size - pos.toNat)
        (fun J hJ => ?_) (fun J (pos, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, prob.dtRaw.size, [], hdec0⟩
      · rcases hinv with ⟨rfl, hposLe, fuel, acc, hdec⟩
        try dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hposLt : pos.toNat < prob.dtRaw.size := by bv_omega
              obtain ⟨fuel', h1, ctors, pos', hct, hlt', hdwMem, hnext⟩ :=
                decodeDtTableAux_step hdec hposLt
              have hdsid := dtRaw_get_eq hv hposLt
              have hnc := dtRaw_get_eq hv h1
              sym =>
                fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
                ftactic =>
                  have hdsidEq := rd32Bv64_u32_of_off (dtOff + pos * 4) (by bv_omega) hdsid
                  have hncEq := rd32Bv64_u32_of_off (dtOff + (pos + 1) * 4) (by bv_omega) hnc
                  generalize hgd : rd32Bv64 probBytes (dtOff + pos * 4).toNat = dsidBv
                  generalize hgn : rd32Bv64 probBytes (dtOff + (pos + 1) * 4).toNat = ncBv
                  rw [hgd] at hdsidEq; rw [hgn] at hncEq; clear hgd hgn
                  refine wp_loop_inv (ts := [i64, i64])
                    (DtFindCtorInInv prob ctors pos' prob.dtRaw[pos.toNat + 1].toNat ml)
                    (fun (_, c, ()) _ => prob.dtRaw[pos.toNat + 1].toNat - c.toNat) ?_ ?_
                · ftactic => rintro Ji hJi
                  fsteps
                  tactic =>
                    have hp2 : (pos + 2).toNat = pos.toNat + 2 := by bv_omega
                    exact ⟨rfl, Nat.zero_le _, by omega, [], by rw [hp2]; exact hct⟩
                · ftactic =>
                    rintro Ji ⟨posI, c, ⟨⟩⟩ ml2 hinvI ihI
                    rcases hinvI with ⟨rfl, hcLe, hpiLe, accI, hdecI⟩
                    try dsimp only [Blocks.get]
                  fsteps_nogrp
                  · ftactic =>
                      have hcLt : c.toNat < prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                      have hrem : prob.dtRaw[pos.toNat + 1].toNat - c.toNat =
                          (prob.dtRaw[pos.toNat + 1].toNat - c.toNat - 1) + 1 := by omega
                      rw [hrem] at hdecI
                      obtain ⟨h1I, hleI, hcwMem, hnextI⟩ := decodeDtCtorsAux_step hdecI
                      have hcsym := dtRaw_get_eq hv (by omega : posI.toNat < prob.dtRaw.size)
                      have hns := dtRaw_get_eq hv h1I
                    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
                    ftactic =>
                      have hcsEq := rd32Bv64_u32_of_off (dtOff + posI * 4) (by bv_omega) hcsym
                      have hnsEq := rd32Bv64_u32_of_off (dtOff + (posI + 1) * 4) (by bv_omega) hns
                      generalize hgc : rd32Bv64 probBytes (dtOff + posI * 4).toNat = csymBv
                      generalize hgs : rd32Bv64 probBytes (dtOff + (posI + 1) * 4).toNat = nsBv
                      rw [hgc] at hcsEq; rw [hgs] at hnsEq; clear hgc hgs
                      refine wp_join_grp_mem (fun _ => True) ?_ ?_
                    · ftactic => rintro _ _
                      fsteps_nogrp
                      · tactic => bv_omega
                      · tactic =>
                          have hpiN : (posI + 2 + nsBv).toNat =
                              posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat := by bv_omega
                          have hcN : (c + 1).toNat = c.toNat + 1 := by bv_omega
                          refine ⟨rfl, by omega, by omega,
                            ⟨prob.dtRaw[posI.toNat], prob.dtRaw.extract (posI.toNat + 2)
                              (posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat)⟩ :: accI, ?_⟩
                          rw [hcN, hpiN, show prob.dtRaw[pos.toNat + 1].toNat -
                            (c.toNat + 1) = prob.dtRaw[pos.toNat + 1].toNat - c.toNat - 1
                            by omega]
                          exact hnextI
                    · ftactic => rintro Js hJs
                      fsteps_nogrp
                      · tactic =>
                          intro _
                          refine ⟨⟨prob.dtRaw[pos.toNat], ctors⟩, hdwMem,
                            ⟨prob.dtRaw[posI.toNat], prob.dtRaw.extract (posI.toNat + 2)
                              (posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat)⟩,
                            hcwMem, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · have : dsidBv = sortId := by bv_omega
                            rw [← hdsidEq, this]
                          · have hcsM : csymBv = ctorSym := by bv_omega
                            rw [← hcsEq, hcsM]
                          · bv_omega
                          · simp only [Array.size_extract]; bv_omega
                          · have hsub : (posI + 2).toNat - 1 = posI.toNat + 1 := by bv_omega
                            have hnsLt : prob.dtRaw[posI.toNat + 1].toNat < 2 ^ 32 :=
                              UInt32.toNat_lt_size _
                            rw [hsub, Array.getElem?_eq_getElem h1I, Option.some.injEq]
                            apply u32_eq_of_toNat
                            simp only [Array.size_extract,
                              u32_ofNat_toNat (by omega :
                                min (posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat)
                                  prob.dtRaw.size - (posI.toNat + 2) < 2 ^ 32)]
                            omega
                          · intro j hj
                            simp only [Array.size_extract] at hj
                            have hjLt : j < prob.dtRaw[posI.toNat + 1].toNat := by omega
                            have hadd : (posI + 2).toNat + j = posI.toNat + 2 + j := by bv_omega
                            rw [hadd, Array.getElem?_eq_getElem (by omega),
                              Array.getElem?_eq_getElem (by simp [Array.size_extract]; omega),
                              Array.getElem_extract]
                      · tactic => exact trivial
                      · tactic => exact trivial
                  · tactic =>
                      have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                      rw [hcEq, Nat.sub_self] at hdecI
                      have hpEq := decodeDtCtorsAux_zero_pos hdecI
                      omega
                  · tactic =>
                      have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                      rw [hcEq, Nat.sub_self] at hdecI
                      have hpEq := decodeDtCtorsAux_zero_pos hdecI
                      exact ⟨rfl, by omega, fuel', _, by rwa [hpEq]⟩
          · tactic => intro h; exact absurd rfl h

/-- `sc_dt_find_pair` satisfies `scDtFindPairSpec`. -/
theorem sc_dt_find_pair_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scDtFindPairSpec xs m Q X →
      Func.wp Γ sc_dt_find_pair_body xs m Q X := by
  rintro ⟨probPtr, dtOff, nDt, sortId, c1, c2, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hdt, hndt, hQ⟩
  unfold Func.wp sc_dt_find_pair_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hdtB := hv.dt_bound
  have hdec0 := dtRaw_decode_of_prob hprob
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64]) (DtOuterInv prob mem)
        (fun (pos, ()) _ => prob.dtRaw.size - pos.toNat)
        (fun J hJ => ?_) (fun J (pos, ()) ml hinv ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, prob.dtRaw.size, [], hdec0⟩
      · rcases hinv with ⟨rfl, hposLe, fuel, acc, hdec⟩
        try dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hposLt : pos.toNat < prob.dtRaw.size := by bv_omega
              obtain ⟨fuel', h1, ctors, pos', hct, hlt', hdwMem, hnext⟩ :=
                decodeDtTableAux_step hdec hposLt
              have hdsid := dtRaw_get_eq hv hposLt
              have hnc := dtRaw_get_eq hv h1
              sym =>
                fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
                ftactic =>
                  have hdsidEq := rd32Bv64_u32_of_off (dtOff + pos * 4) (by bv_omega) hdsid
                  have hncEq := rd32Bv64_u32_of_off (dtOff + (pos + 1) * 4) (by bv_omega) hnc
                  generalize hgd : rd32Bv64 probBytes (dtOff + pos * 4).toNat = dsidBv
                  generalize hgn : rd32Bv64 probBytes (dtOff + (pos + 1) * 4).toNat = ncBv
                  rw [hgd] at hdsidEq; rw [hgn] at hncEq; clear hgd hgn
                  refine wp_loop_inv (ts := [i64, i64, i64, i64])
                    (DtFindPairInInv prob dsidBv sortId c1 c2 ctors pos'
                      prob.dtRaw[pos.toNat + 1].toNat ml)
                    (fun (_, _, _, c, ()) _ => prob.dtRaw[pos.toNat + 1].toNat - c.toNat) ?_ ?_
                · ftactic => rintro Ji hJi
                  fsteps
                  tactic =>
                    have hp2 : (pos + 2).toNat = pos.toNat + 2 := by bv_omega
                    exact ⟨rfl, Nat.zero_le _, by omega,
                      fun h => absurd h (by decide), fun h => absurd h (by decide),
                      [], by rw [hp2]; exact hct⟩
                · ftactic =>
                    rintro Ji ⟨posI, f1, f2, c, ⟨⟩⟩ ml2 hinvI ihI
                    rcases hinvI with ⟨rfl, hcLe, hpiLe, hf1, hf2, accI, hdecI⟩
                    try dsimp only [Blocks.get]
                  fsteps_nogrp
                  · ftactic =>
                      have hcLt : c.toNat < prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                      have hrem : prob.dtRaw[pos.toNat + 1].toNat - c.toNat =
                          (prob.dtRaw[pos.toNat + 1].toNat - c.toNat - 1) + 1 := by omega
                      rw [hrem] at hdecI
                      obtain ⟨h1I, hleI, hcwMem, hnextI⟩ := decodeDtCtorsAux_step hdecI
                      have hcsym := dtRaw_get_eq hv (by omega : posI.toNat < prob.dtRaw.size)
                      have hns := dtRaw_get_eq hv h1I
                    fcall hRd32; fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have hcsEq :=
                        rd32Bv64_u32_of_off (dtOff + posI * 4) (by bv_omega) hcsym
                      have hnsEq :=
                        rd32Bv64_u32_of_off (dtOff + (posI + 1) * 4) (by bv_omega) hns
                      generalize hgc : rd32Bv64 probBytes (dtOff + posI * 4).toNat = csymBv
                      generalize hgs : rd32Bv64 probBytes (dtOff + (posI + 1) * 4).toNat = nsBv
                      rw [hgc] at hcsEq; rw [hgs] at hnsEq; clear hgc hgs
                      have hpiN : (posI + 2 + nsBv).toNat =
                          posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat := by bv_omega
                      have hcN : (c + 1).toNat = c.toNat + 1 := by bv_omega
                      have hnext' : decodeDtCtorsAux prob.dtRaw
                          (prob.dtRaw[pos.toNat + 1].toNat - (c + 1).toNat)
                          (posI + 2 + nsBv).toNat
                          (⟨prob.dtRaw[posI.toNat], prob.dtRaw.extract (posI.toNat + 2)
                            (posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat)⟩ :: accI) =
                          some (ctors, pos') := by
                        rw [hcN, hpiN, show prob.dtRaw[pos.toNat + 1].toNat -
                          (c.toNat + 1) = prob.dtRaw[pos.toNat + 1].toNat - c.toNat - 1
                          by omega]
                        exact hnextI
                    fsteps
                    · tactic => rw [hcN]; omega
                    · tactic =>
                        have hds : dsidBv = sortId := by bv_omega
                        have hc1 : csymBv = c1 := by bv_omega
                        have hc2 : csymBv = c2 := by bv_omega
                        exact ⟨rfl, by omega, by omega,
                          fun _ => ⟨hds, _, hcwMem, by rw [← hcsEq, hc1]⟩,
                          fun _ => ⟨hds, _, hcwMem, by rw [← hcsEq, hc2]⟩, _, hnext'⟩
                    · tactic => rw [hcN]; omega
                    · tactic =>
                        have hds : dsidBv = sortId := by bv_omega
                        have hc1 : csymBv = c1 := by bv_omega
                        exact ⟨rfl, by omega, by omega,
                          fun _ => ⟨hds, _, hcwMem, by rw [← hcsEq, hc1]⟩, hf2, _, hnext'⟩
                    · tactic => rw [hcN]; omega
                    · tactic =>
                        have hds : dsidBv = sortId := by bv_omega
                        have hc2 : csymBv = c2 := by bv_omega
                        exact ⟨rfl, by omega, by omega,
                          hf1, fun _ => ⟨hds, _, hcwMem, by rw [← hcsEq, hc2]⟩, _, hnext'⟩
                    · tactic => rw [hcN]; omega
                    · tactic => exact ⟨rfl, by omega, by omega, hf1, hf2, _, hnext'⟩
                    · tactic => rw [hcN]; omega
                    · tactic => exact ⟨rfl, by omega, by omega, hf1, hf2, _, hnext'⟩
                  · tactic => exact Or.inr rfl
                  · tactic =>
                      intro _
                      obtain ⟨hds, dc1, hdc1, hc1E⟩ := hf1 (by bv_omega)
                      obtain ⟨_, dc2, hdc2, hc2E⟩ := hf2 (by bv_omega)
                      exact ⟨⟨prob.dtRaw[pos.toNat], ctors⟩, hdwMem, dc1, hdc1, dc2, hdc2,
                        by rw [← hdsidEq, hds], hc1E, hc2E⟩
                  · tactic =>
                      have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                      rw [hcEq, Nat.sub_self] at hdecI
                      have hpEq := decodeDtCtorsAux_zero_pos hdecI
                      omega
                  · tactic =>
                      have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                      rw [hcEq, Nat.sub_self] at hdecI
                      have hpEq := decodeDtCtorsAux_zero_pos hdecI
                      exact ⟨rfl, by omega, fuel', _, by rwa [hpEq]⟩
                  · tactic =>
                      have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                      rw [hcEq, Nat.sub_self] at hdecI
                      have hpEq := decodeDtCtorsAux_zero_pos hdecI
                      omega
                  · tactic =>
                      have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                      rw [hcEq, Nat.sub_self] at hdecI
                      have hpEq := decodeDtCtorsAux_zero_pos hdecI
                      exact ⟨rfl, by omega, fuel', _, by rwa [hpEq]⟩
          · tactic => exact Or.inl rfl
          · tactic => intro h; exact absurd h (by decide)

/-- `sc_dt_term_ctor` satisfies `scDtTermCtorSpec`. -/
theorem sc_dt_term_ctor_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec) :
    ∀ xs m Q X, scDtTermCtorSpec xs m Q X →
      Func.wp Γ sc_dt_term_ctor_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, tid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, _hwf, htyp, hnode, hpool, htid, hQ⟩
  unfold Func.wp sc_dt_term_ctor_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hnodeB := hv.node_bound; have hsymB := hv.sym_bound; have hpoolB := hv.pool_bound
  obtain ⟨nd, hnd, hna0, hna1, hnop, hnar, _⟩ := hv.node_get tid.toNat htid
  have hretNone : Q (0xFFFFFFFF#64, ()) mem := hQ 0xFFFFFFFF#64 (fun h => absurd rfl h)
  sym =>
    fsteps_nogrp
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have ha0Eq := rd32Bv64_u32_of_off (nodeOff + tid * 16) (by bv_omega) hna0
      have ha1Eq := rd32Bv64_u32_of_off (nodeOff + tid * 16 + 4) (by bv_omega) hna1
      have hopEq := rd32Bv64_u16_of_off (nodeOff + tid * 16 + 8) (by bv_omega) hnop
      have harEq := rd32Bv64_hi16_u16_of_off (nodeOff + tid * 16 + 8) (by bv_omega) hnar
      generalize hg0 : rd32Bv64 probBytes (nodeOff + tid * 16).toNat = a0Bv
      generalize hg1 : rd32Bv64 probBytes (nodeOff + tid * 16 + 4).toNat = a1Bv
      generalize hg2 : rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat = w2Bv
      rw [hg0] at ha0Eq; rw [hg1] at ha1Eq; rw [hg2] at hopEq harEq
      clear hg0 hg1 hg2
    fsteps_nogrp
    ftactic =>
      refine wp_join_grp_mem (fun _ => True) ?_ ?_
    · -- `else`: `symApp` check
      ftactic => rintro _ _
      fsteps_nogrp
      · ftactic =>
          have harA : nd.ar = .symApp := arityCode_eq_symApp_of_shr16 harEq (by assumption)
          have hopA : nd.op = NodeOp.symApp.toUInt16 :=
            u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
          obtain ⟨ha1Ge, hpb⟩ := pool_bound_of_typed_symApp htyp htid hnd harA
          have hp0 := hv.pool_get nd.a0.toNat (by omega)
        fcall hRd32; fsteps_nogrp
        tactic =>
          have hval := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + a0Bv * 4)
            (prob.hdr.layout.poolOff + 4 * nd.a0.toNat) (by bv_omega)
          exact hQ _ fun _ => ⟨nd, hnd, Or.inr ⟨harA, hopA, ha1Ge, _, hp0, hval⟩⟩
      all_goals tactic => exact hretNone
    · -- `if ((ar == 0 || ar == 5) && op == 20)`
      ftactic => rintro Jelse hJelse
      fsteps
      all_goals ftactic => try exact trivial
      all_goals
        ftactic =>
          have hopS : nd.op = NodeOp.symRef.toUInt16 :=
            u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
          have harS : nd.ar = .inline0 ∨ nd.ar = .symRef := by
            first
            | have h : w2Bv >>> (16 : BitVec 64) = 0 := by assumption
              exact Or.inl ((arityCode_of_toNat harEq.symm).1 (by rw [h]; rfl))
            | have h : w2Bv >>> (16 : BitVec 64) = 5 := by assumption
              exact Or.inr ((arityCode_of_toNat harEq.symm).2.2.2.2.2.1 (by rw [h]; rfl))
          have hsymLt : nd.a0.toNat < prob.syms.size := by
            obtain ⟨nd', hnd', _, _, hbody⟩ := htyp.2 tid.toNat htid
            rw [hnd, Option.some.injEq] at hnd'; subst hnd'
            rcases harS with h0 | h5
            · rw [h0] at hbody
              rcases hbody with ⟨ho, _⟩ | ⟨_, sr, hsr, _⟩
              · rcases ho with ho | ho <;> (rw [hopS] at ho; simp [NodeOp.toUInt16] at ho)
              · cases Nat.lt_or_ge nd.a0.toNat prob.syms.size with
                | inl h => exact h
                | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr
            · rw [h5] at hbody
              obtain ⟨sr, hsr, _⟩ := hbody
              cases Nat.lt_or_ge nd.a0.toNat prob.syms.size with
              | inl h => exact h
              | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr
          obtain ⟨sr, hsr, hsk, _, _, _⟩ := hv.sym_get nd.a0.toNat hsymLt
        fcall hProbSec
        ftactic =>
          have hsoEq := probSecOff_bv64_toNat hph (1 : BitVec 64) (by simp [probSecOff]; omega)
          generalize hgs : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
            (1 : BitVec 64).toNat) = symOff
          rw [hgs] at hsoEq; clear hgs
          change symOff.toNat = prob.hdr.layout.symOff at hsoEq
        fsteps_nogrp; fcall hRd32
        ftactic =>
          have hskEq := rd32Bv64_u8_of_off (symOff + a0Bv * 16 + 4) (by bv_omega) hsk
          generalize hgsw : rd32Bv64 probBytes (symOff + a0Bv * 16 + 4).toNat = sw1Bv
          rw [hgsw] at hskEq; clear hgsw
        fsteps_nogrp
        · tactic =>
            refine hQ a0Bv fun _ => ⟨nd, hnd, Or.inl ⟨harS, hopS, sr, hsr, ?_, ha0Eq⟩⟩
            intro hv'
            have : sr.kind.toUInt8.toNat = 1 := by rw [hv']; rfl
            bv_omega
        · tactic => exact hretNone

private theorem dtTester_arg_dt_sort {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid : Nat} {tn : NodeRec} (htid : tid < prob.nodes.size)
    (htn : prob.nodes[tid]? = some tn) (hoT : tn.op = NodeOp.dtTester.toUInt16)
    (ha1 : tn.ar = .inline1) :
    ∃ xn sr, prob.nodes[tn.a0.toNat]? = some xn ∧ prob.sorts[xn.sortId.toNat]? = some sr ∧
      sr.kind = .dt := by
  obtain ⟨tn', htn', _, _, hbody⟩ := htyp.2 tid htid
  rw [htn, Option.some.injEq] at htn'; subst htn'
  rw [ha1] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hcases⟩ := hbody
  simp only [hoT, NodeOp.toUInt16] at hcases
  rcases hcases with ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨_, hdt, _⟩
  · cases ho
  · cases ho
  · cases ho
  · cases ho
  · exact ⟨c0, sk0, hc0, hsk0, hdt⟩

private theorem dtSplit_step_extend {prob : SundanceProb} {probBytes : List UInt8}
    {cn ln : NodeRec} {xTid csym : TermId} {ctors : Array DtCtorWire} {endPos nc : Nat}
    {accI : List DtCtorWire} {sels : Array UInt32}
    {c la0Bv la1Bv lcBv xTidBv csymBv lw2Bv : BitVec 64} {nextPos : Nat}
    (hnextI : decodeDtCtorsAux prob.dtRaw (nc - c.toNat - 1) nextPos (⟨csym, sels⟩ :: accI) =
      some (ctors, endPos))
    (haccL : accI.length = c.toNat)
    (hcN : (c + 1).toNat = c.toNat + 1)
    (hokF : ∀ j < c.toNat,
      ∃ lc ln, prob.pool[cn.a0.toNat + j]? = some lc ∧ prob.nodes[lc.toNat]? = some ln ∧
        ln.op = NodeOp.dtTester.toUInt16 ∧ ln.ar = .inline1 ∧ ln.a0 = xTid ∧
        ∃ hc : j < ctors.size, ln.a1 = ctors[j].ctorSym)
    (hplc : prob.pool[cn.a0.toNat + c.toNat]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + c.toNat))))
    (hlcEq : lcBv.toNat = (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat +
      c.toNat))).toNat)
    (hln : prob.nodes[lcBv.toNat]? = some ln)
    (hlop : (lw2Bv &&& 65535#64).toNat = ln.op.toNat)
    (hlar : (lw2Bv >>> (16 : BitVec 64)).toNat = ln.ar.toUInt16.toNat)
    (hlopE : lw2Bv &&& 65535#64 = 163#64) (hlarE : lw2Bv >>> (16 : BitVec 64) = 1#64)
    (ha0R : la0Bv.toNat = ln.a0.toNat) (ha1R : la1Bv.toNat = ln.a1.toNat)
    (ha0M : la0Bv = xTidBv) (ha1M : la1Bv = csymBv)
    (hxEq : xTidBv.toNat = xTid.toNat) (hcsEq : csymBv.toNat = csym.toNat) :
    ∀ j < (c + 1).toNat,
      ∃ lc ln, prob.pool[cn.a0.toNat + j]? = some lc ∧ prob.nodes[lc.toNat]? = some ln ∧
        ln.op = NodeOp.dtTester.toUInt16 ∧ ln.ar = .inline1 ∧ ln.a0 = xTid ∧
        ∃ hc : j < ctors.size, ln.a1 = ctors[j].ctorSym := by
  intro j hj; rw [hcN] at hj
  by_cases hjc : j < c.toNat
  · exact hokF j hjc
  · have hjE : j = c.toNat := by omega
    subst hjE
    have hsz := decodeDtCtorsAux_size hnextI
    have hctAtC : ctors[c.toNat]'(by simp at hsz; omega) = ⟨csym, sels⟩ := by
      have hg := decodeDtCtorsAux_getElem hnextI c.toNat (by simp; omega)
      rw [hg]; simp [haccL]
    refine ⟨_, ln, hplc, by rwa [← hlcEq],
      u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega),
      arityCode_eq_inline1_of_shr16 hlar hlarE,
      u32_eq_of_toNat (by rw [← ha0R, ha0M, hxEq]), by simp at hsz; omega, ?_⟩
    rw [hctAtC]
    exact u32_eq_of_toNat (by rw [← ha1R, ha1M, hcsEq])

private theorem dtSplit_finish {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {concl : BitVec 64} {xTid : TermId} {cn xn : NodeRec} {sr : SortRec} {dsid : UInt32}
    {ctors : Array DtCtorWire} {posI endPos nc : Nat} {accI : List DtCtorWire}
    (hconcl : concl.toNat < prob.nodes.size) (hnnLt : prob.nodes.size < 2 ^ 32)
    (hcn : prob.nodes[concl.toNat]? = some cn) (hcoO : cn.op = NodeOp.or.toUInt16)
    (hcaP : cn.ar = .pooled) (hxn : prob.nodes[xTid.toNat]? = some xn)
    (hdwMem : ⟨dsid, ctors⟩ ∈ prob.dts.toList) (hdsM : dsid = xn.sortId)
    (hsr : prob.sorts[xn.sortId.toNat]? = some sr) (hdtS : sr.kind = .dt)
    (hncClen : nc = cn.a1.toNat) (haccL : accI.length = nc)
    (hdec0 : decodeDtCtorsAux prob.dtRaw 0 posI accI = some (ctors, endPos))
    (hokF : ∀ j < nc,
      ∃ lc ln, prob.pool[cn.a0.toNat + j]? = some lc ∧ prob.nodes[lc.toNat]? = some ln ∧
        ln.op = NodeOp.dtTester.toUInt16 ∧ ln.ar = .inline1 ∧ ln.a0 = xTid ∧
        ∃ hc : j < ctors.size, ln.a1 = ctors[j].ctorSym) :
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
      evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat) := by
  intro M ρ hdtAx
  have hsz := decodeDtCtorsAux_size hdec0
  have hcid : (UInt32.ofNat concl.toNat).toNat = concl.toNat := u32_ofNat_toNat (by omega)
  refine dtSplit_of_check hwf htyp M ρ hdtAx (cn := cn) (xn := xn) (dw := ⟨dsid, ctors⟩)
    (sr := sr) (by rwa [hcid]) hcoO hcaP hxn hdwMem hdsM hsr hdtS (by dsimp only; omega)
    fun j hj => ?_
  obtain ⟨lc, ln, hlc, hln, hlo, hla, ha0, _, ha1⟩ := hokF j (by dsimp only at hj; omega)
  exact ⟨lc, ln, hlc, hln, hlo, hla, ha0, ha1⟩

/-- `sc_check_dt_split` satisfies `scCheckDtSplitSpec`. -/
theorem sc_check_dt_split_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scCheckDtSplitSpec xs m Q X →
      Func.wp Γ sc_check_dt_split_body xs m Q X := by
  rintro ⟨probPtr, dtOff, nDt, nodeOff, poolOff, concl, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hdt, hndt, hnode, hpool, hconcl, hQ⟩
  unfold Func.wp sc_check_dt_split_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound; have hdtB := hv.dt_bound; have hnnLt := hv.nNodes_lt
  have hdec0 := dtRaw_decode_of_prob hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨cn, hcn, hcna0, hcna1, hcnop, hcnar, _⟩ := hv.node_get concl.toNat hconcl
  sym =>
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hcop := rd32Bv64_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hcnop
      have hcar := rd32Bv64_hi16_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hcnar
      generalize hgw : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = cw2Bv
      rw [hgw] at hcop hcar; clear hgw
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have hcoO : cn.op = NodeOp.or.toUInt16 :=
        u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
      have hcaP : cn.ar = .pooled := arityCode_eq_pooled_of_shr16 hcar (by assumption)
      have hcpb := pool_bound_of_typed_pooled htyp hconcl hcn hcaP
      have hnf : cn.op ≠ NodeOp.forallOp.toUInt16 := by rw [hcoO]; decide
      have hne : cn.op ≠ NodeOp.existsOp.toUInt16 := by rw [hcoO]; decide
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hcpoEq := rd32Bv64_u32_of_off (nodeOff + concl * 16) (by bv_omega) hcna0
      have hclenEq := rd32Bv64_u32_of_off (nodeOff + concl * 16 + 4) (by bv_omega) hcna1
      generalize hgp : rd32Bv64 probBytes (nodeOff + concl * 16).toNat = cpoBv
      generalize hgl : rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat = clenBv
      rw [hgp] at hcpoEq; rw [hgl] at hclenEq; clear hgp hgl
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      have hclenPos : 0 < cn.a1.toNat := by bv_omega
      have hp0 := hv.pool_get cn.a0.toNat (by omega)
      have ht0Lt := Nat.lt_trans (pooled_child_lt hwf hconcl hcn hcaP hnf hne
        hcpb (k := 0) (by omega) (by simpa using hp0)) hconcl
    fcall hRd32
    ftactic =>
      have ht0Eq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + cpoBv * 4)
        (prob.hdr.layout.poolOff + 4 * cn.a0.toNat) (by bv_omega)
      generalize hgt0 : rd32Bv64 probBytes (poolOff + cpoBv * 4).toNat = t0Bv
      rw [hgt0] at ht0Eq; clear hgt0
      obtain ⟨t0n, ht0n, ht0a0, _, ht0op, ht0ar, _⟩ := hv.node_get t0Bv.toNat (by omega)
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have ht0opE := rd32Bv64_u16_of_off (nodeOff + t0Bv * 16 + 8) (by bv_omega) ht0op
      have ht0arE := rd32Bv64_hi16_u16_of_off (nodeOff + t0Bv * 16 + 8) (by bv_omega) ht0ar
      generalize hgw0 : rd32Bv64 probBytes (nodeOff + t0Bv * 16 + 8).toNat = t0w2Bv
      rw [hgw0] at ht0opE ht0arE; clear hgw0
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have ht0O : t0n.op = NodeOp.dtTester.toUInt16 :=
        u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
      have ht0A : t0n.ar = .inline1 := arityCode_eq_inline1_of_shr16 ht0arE (by assumption)
      have hxLt := Nat.lt_trans (inline1_child_lt hwf (by omega) ht0n ht0A)
        (by omega : t0Bv.toNat < prob.nodes.size)
      obtain ⟨xn, sr, hxn, hsr, hdtS⟩ := dtTester_arg_dt_sort htyp (by omega) ht0n ht0O ht0A
      obtain ⟨xn', hxn', _, _, _, _, hxns⟩ := hv.node_get t0n.a0.toNat hxLt
      rw [hxn, Option.some.injEq] at hxn'; subst xn'
    fcall hRd32
    ftactic =>
      have hxEq := rd32Bv64_u32_of_off (nodeOff + t0Bv * 16) (by bv_omega) ht0a0
      generalize hgx : rd32Bv64 probBytes (nodeOff + t0Bv * 16).toNat = xTidBv
      rw [hgx] at hxEq; clear hgx
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hxsEq := rd32Bv64_u32_of_off (nodeOff + xTidBv * 16 + 12) (by bv_omega) hxns
      generalize hgxs : rd32Bv64 probBytes (nodeOff + xTidBv * 16 + 12).toNat = xSidBv
      rw [hgxs] at hxsEq; clear hgxs
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64]) (DtOuterInv prob mem)
        (fun (pos, ()) _ => prob.dtRaw.size - pos.toNat) ?_ ?_
    · ftactic => rintro J hJ
      fsteps
      tactic => exact ⟨rfl, Nat.zero_le _, prob.dtRaw.size, [], hdec0⟩
    · ftactic =>
        rintro J ⟨pos, ⟨⟩⟩ ml hinv ih
        rcases hinv with ⟨rfl, hposLe, fuel, acc, hdec⟩
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · ftactic =>
          have hposLt : pos.toNat < prob.dtRaw.size := by bv_omega
          obtain ⟨fuel', h1, ctors, pos', hct, hlt', hdwMem, hnext⟩ :=
            decodeDtTableAux_step hdec hposLt
          have hdsid := dtRaw_get_eq hv hposLt
          have hnc := dtRaw_get_eq hv h1
        fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hdsidEq := rd32Bv64_u32_of_off (dtOff + pos * 4) (by bv_omega) hdsid
          have hncEq := rd32Bv64_u32_of_off (dtOff + (pos + 1) * 4) (by bv_omega) hnc
          generalize hgd : rd32Bv64 probBytes (dtOff + pos * 4).toNat = dsidBv
          generalize hgn : rd32Bv64 probBytes (dtOff + (pos + 1) * 4).toNat = ncBv
          rw [hgd] at hdsidEq; rw [hgn] at hncEq; clear hgd hgn
        fsteps_nogrp
        ftactic =>
          refine wp_join_grp_mem (DtSplitJoinP prob pos.toNat pos')
            (fun (posN, ()) hpN => by
              rcases hpN with ⟨hpe, hltP, hleP⟩
              exact ih (posN, ()) ml (by dsimp only; omega)
                ⟨rfl, by omega, fuel', _, by rwa [hpe]⟩) ?_
        ftactic =>
          rintro Jj hJj
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        · -- `else`: skip DT entry
          ftactic =>
            rintro _ _
            refine wp_loop_inv (ts := [i64, i64])
              (DtFindCtorInInv prob ctors pos' prob.dtRaw[pos.toNat + 1].toNat ml)
              (fun (_, c, ()) _ => prob.dtRaw[pos.toNat + 1].toNat - c.toNat) ?_ ?_
          · ftactic => rintro Ji hJi
            fsteps
            tactic =>
              have hp2 : (pos + 2).toNat = pos.toNat + 2 := by bv_omega
              exact ⟨rfl, Nat.zero_le _, by omega, [], by rw [hp2]; exact hct⟩
          · ftactic =>
              rintro Ji ⟨posI, c, ⟨⟩⟩ ml2 hinvI ihI
              rcases hinvI with ⟨rfl, hcLe, hpiLe, accI, hdecI⟩
              try dsimp only [Blocks.get]
            fsteps_nogrp
            · ftactic =>
                have hcLt : c.toNat < prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                have hrem : prob.dtRaw[pos.toNat + 1].toNat - c.toNat =
                    (prob.dtRaw[pos.toNat + 1].toNat - c.toNat - 1) + 1 := by omega
                rw [hrem] at hdecI
                obtain ⟨h1I, hleI, _, hnextI⟩ := decodeDtCtorsAux_step hdecI
                have hns := dtRaw_get_eq hv h1I
              fcall hRd32; fsteps_nogrp
              · tactic => bv_omega
              · tactic =>
                  have hnsEq := rd32Bv64_u32_of_off (dtOff + (posI + 1) * 4) (by bv_omega) hns
                  have hpiN : (posI + 2 + rd32Bv64 probBytes (dtOff + (posI + 1) * 4).toNat).toNat =
                      posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat := by bv_omega
                  have hcN : (c + 1).toNat = c.toNat + 1 := by bv_omega
                  refine ⟨rfl, by omega, by omega,
                    ⟨prob.dtRaw[posI.toNat], prob.dtRaw.extract (posI.toNat + 2)
                      (posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat)⟩ :: accI, ?_⟩
                  rw [hcN, hpiN, show prob.dtRaw[pos.toNat + 1].toNat - (c.toNat + 1) =
                    prob.dtRaw[pos.toNat + 1].toNat - c.toNat - 1 by omega]
                  exact hnextI
            · tactic =>
                have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                rw [hcEq, Nat.sub_self] at hdecI
                have hpEq := decodeDtCtorsAux_zero_pos hdecI
                exact ⟨hpEq, hlt', by omega⟩
        · -- `if (dsid == x_sid && nc == clen)`
          ftactic => rintro Jskip hJskip
          fsteps_nogrp
          · ftactic =>
              have hdsM : prob.dtRaw[pos.toNat] = xn.sortId := u32_eq_of_toNat (by
                have : dsidBv = xSidBv := by assumption
                rw [← hdsidEq, this, hxsEq])
              have hncClen : prob.dtRaw[pos.toNat + 1].toNat = cn.a1.toNat := by bv_omega
              refine wp_loop_inv (ts := [i64, i64, i64])
                (DtSplitOkInv prob cn t0n.a0 ctors pos' prob.dtRaw[pos.toNat + 1].toNat ml)
                (fun (_, _, c, ()) _ => prob.dtRaw[pos.toNat + 1].toNat - c.toNat) ?_ ?_
            · ftactic => rintro Ji hJi
              fsteps
              tactic =>
                have hp2 : (pos + 2).toNat = pos.toNat + 2 := by bv_omega
                exact ⟨rfl, Nat.zero_le _, by omega, fun _ _ hj => by bv_omega,
                  [], rfl, by rw [hp2]; exact hct⟩
            · ftactic =>
                rintro Ji ⟨posI, ok, c, ⟨⟩⟩ ml2 hinvI ihI
                rcases hinvI with ⟨rfl, hcLe, hpiLe, hokF, accI, haccL, hdecI⟩
                try dsimp only [Blocks.get]
              fsteps_nogrp
              · ftactic =>
                  have hcLt : c.toNat < prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                  have hrem : prob.dtRaw[pos.toNat + 1].toNat - c.toNat =
                      (prob.dtRaw[pos.toNat + 1].toNat - c.toNat - 1) + 1 := by omega
                  rw [hrem] at hdecI
                  obtain ⟨h1I, hleI, _, hnextI⟩ := decodeDtCtorsAux_step hdecI
                  have hcsym := dtRaw_get_eq hv (by omega : posI.toNat < prob.dtRaw.size)
                  have hns := dtRaw_get_eq hv h1I
                  have hplc := hv.pool_get (cn.a0.toNat + c.toNat) (by omega)
                  have hlcLt := Nat.lt_trans (pooled_child_lt hwf hconcl hcn hcaP hnf hne hcpb
                    (k := c.toNat) (by omega) hplc) hconcl
                fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                ftactic =>
                  have hcsEq := rd32Bv64_u32_of_off (dtOff + posI * 4) (by bv_omega) hcsym
                  have hnsEq := rd32Bv64_u32_of_off (dtOff + (posI + 1) * 4) (by bv_omega) hns
                  have hlcEq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (cpoBv + c) * 4)
                    (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + c.toNat)) (by bv_omega)
                  generalize hgc : rd32Bv64 probBytes (dtOff + posI * 4).toNat = csymBv
                  generalize hgs : rd32Bv64 probBytes (dtOff + (posI + 1) * 4).toNat = nsBv
                  generalize hglc : rd32Bv64 probBytes (poolOff + (cpoBv + c) * 4).toNat = lcBv
                  rw [hgc] at hcsEq; rw [hgs] at hnsEq; rw [hglc] at hlcEq; clear hgc hgs hglc
                  obtain ⟨ln, hln, lna0, lna1, lnop, lnar, _⟩ := hv.node_get lcBv.toNat (by omega)
                  have hpiN : (posI + 2 + nsBv).toNat =
                      posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat := by bv_omega
                  have hcN : (c + 1).toNat = c.toNat + 1 := by bv_omega
                  have hnext' : decodeDtCtorsAux prob.dtRaw
                      (prob.dtRaw[pos.toNat + 1].toNat - (c + 1).toNat)
                      (posI + 2 + nsBv).toNat
                      (⟨prob.dtRaw[posI.toNat], prob.dtRaw.extract (posI.toNat + 2)
                        (posI.toNat + 2 + prob.dtRaw[posI.toNat + 1].toNat)⟩ :: accI) =
                      some (ctors, pos') := by
                    rw [hcN, hpiN, show prob.dtRaw[pos.toNat + 1].toNat - (c.toNat + 1) =
                      prob.dtRaw[pos.toNat + 1].toNat - c.toNat - 1 by omega]
                    exact hnextI
                  have hstep0 : DtSplitOkInv prob cn t0n.a0 ctors pos'
                      prob.dtRaw[pos.toNat + 1].toNat ml2 (posI + 2 + nsBv, 0#64, c + 1, ()) ml2 :=
                    ⟨rfl, by omega, by omega, fun h => absurd h (by decide), _,
                      by simp only [List.length_cons, haccL, hcN], hnext'⟩
                fsteps_nogrp; fcall hRd32
                ftactic =>
                  have hlop := rd32Bv64_u16_of_off (nodeOff + lcBv * 16 + 8) (by bv_omega) lnop
                  have hlar := rd32Bv64_hi16_u16_of_off (nodeOff + lcBv * 16 + 8) (by bv_omega) lnar
                  generalize hglw : rd32Bv64 probBytes (nodeOff + lcBv * 16 + 8).toNat = lw2Bv
                  rw [hglw] at hlop hlar; clear hglw
                  refine wp_join_grp_mem (fun (okN, ()) => DtSplitOkInv prob cn t0n.a0 ctors pos'
                      prob.dtRaw[pos.toNat + 1].toNat ml2 (posI + 2 + nsBv, okN, c + 1, ()) ml2)
                    ?_ ?_
                · ftactic => rintro ⟨okN, ⟨⟩⟩ hokN
                  fsteps_nogrp
                  · tactic => bv_omega
                  · tactic => exact hokN
                · ftactic => rintro Jok hJok
                  fsteps_nogrp
                  · tactic => exact hstep0
                  · tactic => exact hstep0
                  · fcall hRd32
                    ftactic =>
                      have hla0 := rd32Bv64_u32_of_off (nodeOff + lcBv * 16) (by bv_omega) lna0
                      generalize hga0 : rd32Bv64 probBytes (nodeOff + lcBv * 16).toNat = la0Bv
                      rw [hga0] at hla0; clear hga0
                    fsteps_nogrp
                    · tactic => exact hstep0
                    · fcall hRd32
                      ftactic =>
                        have hla1 :=
                          rd32Bv64_u32_of_off (nodeOff + lcBv * 16 + 4) (by bv_omega) lna1
                        generalize hga1 :
                          rd32Bv64 probBytes (nodeOff + lcBv * 16 + 4).toNat = la1Bv
                        rw [hga1] at hla1; clear hga1
                      fsteps_nogrp
                      · tactic => exact hstep0
                      · tactic =>
                          exact ⟨rfl, by omega, by omega,
                            fun h1 => dtSplit_step_extend hnextI haccL hcN (hokF h1) hplc hlcEq hln
                              hlop hlar (by assumption) (by assumption) hla0 hla1
                              (by assumption) (by assumption) hxEq hcsEq,
                            _, by simp only [List.length_cons, haccL, hcN], hnext'⟩
              · tactic =>
                  have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                  rw [hcEq, Nat.sub_self] at hdecI
                  rw [hcEq] at haccL hokF
                  exact hQ 1#64 (Or.inr rfl) fun _ => dtSplit_finish hwf htyp hconcl hnnLt hcn hcoO
                    hcaP hxn hdwMem hdsM hsr hdtS hncClen haccL hdecI (hokF (by bv_omega))
              · tactic =>
                  have hcEq : c.toNat = prob.dtRaw[pos.toNat + 1].toNat := by bv_omega
                  rw [hcEq, Nat.sub_self] at hdecI
                  have hpEq := decodeDtCtorsAux_zero_pos hdecI
                  exact ⟨hpEq, hlt', by omega⟩
          · tactic => exact trivial
          · tactic => exact trivial
      · tactic => exact hret0

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
