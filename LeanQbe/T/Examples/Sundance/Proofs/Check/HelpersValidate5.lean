/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate1
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate2
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate3
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate4
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate4b
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireView
import LeanQbe.T.Examples.Sundance.Proofs.Check.FastWp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: `sc_validate_prob`, `sc_validate_cert` & `validate_tableImpl`

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the two top-level
validators in `Sundance/Check/Validate.lean` against their frozen contracts in
`Sundance.Spec.Check`:
- `sc_validate_prob` (`scValidateProbSpec`)
- `sc_validate_cert` (`scValidateCertSpec`)

and assembles the 19-function segment certificate `validate_tableImpl`.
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
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem wp_let_cmp_ugt_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m) (hF : ¬ b.toNat < a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

private theorem wp_let_cmp_ult_var_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a.toNat < b.toNat → wp Γ Q X eT m) (hF : ¬ a.toNat < b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

private theorem wp_let_cmp_eq_var_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

private theorem wp_let_add_imm_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem u32_eq_of_bv64 {bs : List UInt8} {off : Nat} {v : UInt32}
    (h : rd32Bv64 bs off = BitVec.ofNat 64 v.toNat) : rd32Bs bs off = v := by
  have ht := congrArg BitVec.toNat h
  rw [rd32Bv64_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (UInt32.toNat_lt_size v) (by decide))] at ht
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact ht

private theorem decodeDtCtorsAux_le (ws : Array UInt32) :
    ∀ k pos acc ctors pos', pos ≤ ws.size →
      decodeDtCtorsAux ws k pos acc = some (ctors, pos') → pos' ≤ ws.size
  | 0, _, _, _, _, hle, h => by unfold decodeDtCtorsAux at h; cases h; exact hle
  | k + 1, pos, acc, ctors, pos', _, h => by
      unfold decodeDtCtorsAux at h
      split at h
      · dsimp only at h
        cases hs : decodeSymSlice? ws (pos + 2) ws[pos + 1].toNat with
        | none => rw [hs] at h; cases h
        | some p =>
          rw [hs] at h
          unfold decodeSymSlice? at hs
          split at hs
          · cases hs; exact decodeDtCtorsAux_le ws k _ _ _ _ (by omega) h
          · cases hs
      · cases h

private theorem dtValidFrom_of_decodeDtTableAux (ws : Array UInt32) :
    ∀ fuel pos acc dts, pos ≤ ws.size →
      decodeDtTableAux ws fuel pos acc = some dts → DtValidFrom ws fuel pos
  | 0, pos, acc, dts, _, h => by
      unfold decodeDtTableAux at h
      by_cases heq : pos = ws.size
      · exact heq
      · simp [heq] at h
  | fuel + 1, pos, acc, dts, _, h => by
      unfold decodeDtTableAux at h
      by_cases heq : pos = ws.size
      · exact Or.inl heq
      · have hne : (pos == ws.size) = false := by simp [heq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i h1
          cases hc : decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2) [] with
          | none => rw [hc] at h; cases h
          | some p =>
            rw [hc] at h
            rcases p with ⟨ctors, pos'⟩
            dsimp only at h
            split at h
            · rename_i hlt
              have hpos' : pos' ≤ ws.size := decodeDtCtorsAux_le ws _ _ _ _ _ (by omega) hc
              have hget : ws.getD (pos + 1) 0 = ws[pos + 1] := by simp [h1]
              exact Or.inr ⟨by omega, pos', hlt, hpos', ⟨ctors, by rwa [hget]⟩,
                dtValidFrom_of_decodeDtTableAux ws fuel pos' _ dts hpos' h⟩
            · cases h
        · cases h

private theorem dtValidFrom_of_decodeDtTable? {ws : Array UInt32} {dts : Array DtDeclWire}
    (h : decodeDtTable? ws = some dts) : DtValidFrom ws ws.size 0 :=
  dtValidFrom_of_decodeDtTableAux ws ws.size 0 [] dts (Nat.zero_le _) h

private theorem probLayout_totalBytes_lt (ph : ProbHeader) : ph.layout.totalBytes < 2 ^ 64 := by
  have hlt : ∀ x : UInt32, x.toNat < 2 ^ 32 := UInt32.toNat_lt_size
  have := hlt ph.nSorts; have := hlt ph.nSyms; have := hlt ph.nNodes; have := hlt ph.nPool
  have := hlt ph.nLit; have := hlt ph.nAsserts; have := hlt ph.nLemmas; have := hlt ph.nDt
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  let x1 := Cpc.Wire.align8 (64 + ph.nSorts.toNat * 16)
  let x2 := Cpc.Wire.align8 (x1 + ph.nSyms.toNat * 16)
  let x3 := Cpc.Wire.align8 (x2 + ph.nNodes.toNat * 16)
  let x4 := Cpc.Wire.align8 (x3 + ph.nPool.toNat * 4)
  let x5 := Cpc.Wire.align8 (x4 + ph.nLit.toNat * 8)
  let x6 := Cpc.Wire.align8 (x5 + ph.nAsserts.toNat * 4)
  let x7 := Cpc.Wire.align8 (x6 + ph.nLemmas.toNat * 4)
  have := Cpc.Wire.align8_lt (64 + ph.nSorts.toNat * 16)
  have := Cpc.Wire.align8_lt (x1 + ph.nSyms.toNat * 16)
  have := Cpc.Wire.align8_lt (x2 + ph.nNodes.toNat * 16)
  have := Cpc.Wire.align8_lt (x3 + ph.nPool.toNat * 4)
  have := Cpc.Wire.align8_lt (x4 + ph.nLit.toNat * 8)
  have := Cpc.Wire.align8_lt (x5 + ph.nAsserts.toNat * 4)
  have := Cpc.Wire.align8_lt (x6 + ph.nLemmas.toNat * 4)
  have := Cpc.Wire.align8_lt (x7 + ph.nDt.toNat * 4)
  change Cpc.Wire.align8 (x7 + ph.nDt.toNat * 4) < 2 ^ 64
  omega

private theorem certLayout_totalBytes_lt (ch : CertHeader) : ch.layout.totalBytes < 2 ^ 64 := by
  have hlt : ∀ x : UInt32, x.toNat < 2 ^ 32 := UInt32.toNat_lt_size
  have := hlt ch.nSortsX; have := hlt ch.nSymsX; have := hlt ch.nNodesX; have := hlt ch.nPoolX
  have := hlt ch.nLitX; have := hlt ch.stepWords; have := hlt ch.auxBytes
  dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
  let x1 := Cpc.Wire.align8 (64 + ch.nSortsX.toNat * 16)
  let x2 := Cpc.Wire.align8 (x1 + ch.nSymsX.toNat * 16)
  let x3 := Cpc.Wire.align8 (x2 + ch.nNodesX.toNat * 16)
  let x4 := Cpc.Wire.align8 (x3 + ch.nPoolX.toNat * 4)
  let x5 := Cpc.Wire.align8 (x4 + ch.nLitX.toNat * 8)
  let x6 := Cpc.Wire.align8 (x5 + ch.stepWords.toNat * 4)
  have := Cpc.Wire.align8_lt (64 + ch.nSortsX.toNat * 16)
  have := Cpc.Wire.align8_lt (x1 + ch.nSymsX.toNat * 16)
  have := Cpc.Wire.align8_lt (x2 + ch.nNodesX.toNat * 16)
  have := Cpc.Wire.align8_lt (x3 + ch.nPoolX.toNat * 4)
  have := Cpc.Wire.align8_lt (x4 + ch.nLitX.toNat * 8)
  have := Cpc.Wire.align8_lt (x5 + ch.stepWords.toNat * 4)
  have := Cpc.Wire.align8_lt (x6 + ch.auxBytes.toNat)
  change Cpc.Wire.align8 (x6 + ch.auxBytes.toNat) < 2 ^ 64
  omega

private theorem probHdrFromBs_eq_of_decode {probBytes : List UInt8} {prob : SundanceProb}
    (hprob : decodeProbBytes? probBytes = some prob) : probHdrFromBs probBytes = prob.hdr := by
  have he := decodeProbBytes?_elim hprob
  obtain ⟨hdrWs, hhw, hhd⟩ := probHeader_ofWords?_of_bs probBytes he.2.2.2.1
  unfold decodeProbBytes? at hprob
  simp only [Option.bind_eq_bind, hhw, Option.bind_some, hhd] at hprob
  split at hprob; · cases hprob
  split at hprob; · cases hprob
  split at hprob; · cases hprob
  cases h1 : decodeSortRecs? probBytes (probHdrFromBs probBytes).layout.sortOff
      (probHdrFromBs probBytes).nSorts.toNat <;> rw [h1] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h2 : decodeSymRecs? probBytes (probHdrFromBs probBytes).layout.symOff
      (probHdrFromBs probBytes).nSyms.toNat <;> rw [h2] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h3 : decodeNodeRecs? probBytes (probHdrFromBs probBytes).layout.nodeOff
      (probHdrFromBs probBytes).nNodes.toNat <;> rw [h3] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h4 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.poolOff
      (probHdrFromBs probBytes).nPool.toNat <;> rw [h4] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h5 : decodeU64Array? probBytes (probHdrFromBs probBytes).layout.litOff
      (probHdrFromBs probBytes).nLit.toNat <;> rw [h5] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h6 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.assertOff
      (probHdrFromBs probBytes).nAsserts.toNat <;> rw [h6] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h7 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.lemmaOff
      (probHdrFromBs probBytes).nLemmas.toNat <;> rw [h7] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h8 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.dtOff
      (probHdrFromBs probBytes).nDt.toNat <;> rw [h8] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h9 : decodeDtTable? _ <;> rw [h9] at hprob
  · cases hprob
  simp only [Option.bind_some, Option.some.injEq] at hprob
  subst hprob; rfl

private theorem list_count_append_v5 {α : Type} [BEq α] (xs ys : List α) (a : α) :
    (xs ++ ys).count a = xs.count a + ys.count a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.count_cons, ih]; omega

private theorem count_allCtorSel_eq_allDtSyms (dts : List DtDeclWire) (x : Nat) :
    ((dts.flatMap fun dw => dw.ctors.toList.map fun cw => cw.ctorSym.toNat) ++
      (dts.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
        cw.selSyms.toList.map UInt32.toNat)).count x =
    (dts.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
      cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count x := by
  rw [list_count_append_v5]
  induction dts with
  | nil => simp
  | cons dw rest ih =>
    simp only [List.flatMap_cons, list_count_append_v5]
    suffices h : (dw.ctors.toList.map fun cw => cw.ctorSym.toNat).count x +
        (dw.ctors.toList.flatMap fun cw => cw.selSyms.toList.map UInt32.toNat).count x =
        (dw.ctors.toList.flatMap fun cw =>
          cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count x by omega
    induction dw.ctors.toList with
    | nil => simp
    | cons cw crest ihc =>
      simp only [List.map_cons, List.flatMap_cons, List.count_cons, list_count_append_v5]
      omega

private theorem u32_ofNat_eq_of_toNat {u : UInt32} {n : Nat} (h : u.toNat = n) :
    u = UInt32.ofNat n := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [show (UInt32.ofNat n).toBitVec.toNat = n % 2 ^ 32 from by simp [UInt32.toNat_ofNat']]
  have hlt : n < 2 ^ 32 := h ▸ u.toNat_lt
  rw [Nat.mod_eq_of_lt hlt]; exact h

private theorem mapM_validateDtCtorSorts?_of_all (prob : SundanceProb) (dsid : SortId)
    (dtId : Nat) :
    ∀ (cs : List DtCtorWire),
      (∀ cw ∈ cs, ∃ argSorts, validateDtCtorSorts? prob dsid dtId cw = some argSorts) →
      ∃ ctorArgLists : List (List SmtSort),
        cs.mapM (validateDtCtorSorts? prob dsid dtId) = some ctorArgLists ∧
        ∃ (hlen : ctorArgLists.length = cs.length),
        ∀ c (hc : c < cs.length),
          validateDtCtorSorts? prob dsid dtId (cs[c]'hc) =
            some (ctorArgLists[c]'(hlen.symm ▸ hc))
  | [], _ => ⟨[], rfl, rfl, fun _ hc => absurd hc (Nat.not_lt_zero _)⟩
  | cw :: rest, hall => by
    obtain ⟨as0, has0⟩ := hall cw List.mem_cons_self
    obtain ⟨restAs, hrest, hlen, hget⟩ :=
      mapM_validateDtCtorSorts?_of_all prob dsid dtId rest
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine ⟨as0 :: restAs, ?_, by simp [hlen], fun c hc => ?_⟩
    · simp only [List.mapM_cons, bind, has0, hrest, Option.bind_some, pure]
    · cases c with
      | zero => exact has0
      | succ c' => exact hget c' (by simp at hc; omega)

private theorem extractValidatedDts?_of_all (prob : SundanceProb) :
    ∀ (ds : List DtDeclWire),
      (∀ dw ∈ ds, 0 < dw.ctors.size ∧
        ∃ sr, prob.sorts[dw.sortId.toNat]? = some sr ∧ sr.kind = .dt ∧
        ∀ cw ∈ dw.ctors.toList,
          ∃ argSorts, validateDtCtorSorts? prob dw.sortId sr.a.toNat cw = some argSorts) →
      ∃ specs : List (Nat × List (List SmtSort)),
        extractValidatedDts? prob ds = some specs ∧
        ∃ (hlen : specs.length = ds.length),
        ∀ d (hd : d < ds.length),
          ∃ sr, prob.sorts[(ds[d]'hd).sortId.toNat]? = some sr ∧ sr.kind = .dt ∧
            (specs[d]'(hlen.symm ▸ hd)).1 = sr.a.toNat ∧
            ∃ (hclen : (specs[d]'(hlen.symm ▸ hd)).2.length = (ds[d]'hd).ctors.size),
            ∀ c (hc : c < (ds[d]'hd).ctors.size),
              validateDtCtorSorts? prob (ds[d]'hd).sortId sr.a.toNat ((ds[d]'hd).ctors[c]'hc) =
                some ((specs[d]'(hlen.symm ▸ hd)).2[c]'(hclen.symm ▸ hc))
  | [], _ => ⟨[], rfl, rfl, fun _ hd => absurd hd (Nat.not_lt_zero _)⟩
  | dw :: rest, hall => by
    obtain ⟨hpos, sr, hsr, hsrDt, hctors⟩ := hall dw List.mem_cons_self
    have hne : dw.ctors.isEmpty = false := by
      cases h : dw.ctors.isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff_size_eq_zero] at h; omega
    obtain ⟨ctorArgLists, hmap, hclen, hcget⟩ :=
      mapM_validateDtCtorSorts?_of_all prob dw.sortId sr.a.toNat dw.ctors.toList hctors
    obtain ⟨tail, htail, htlen, htget⟩ :=
      extractValidatedDts?_of_all prob rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    refine ⟨(sr.a.toNat, ctorArgLists) :: tail, ?_, by simp [htlen], fun d hd => ?_⟩
    · unfold extractValidatedDts?
      simp only [hne, Bool.false_eq_true, ↓reduceIte, resolveSort_kind_dt hsr hsrDt,
        bind, hmap, htail, Option.bind_some]
    · cases d with
      | zero =>
        refine ⟨sr, hsr, hsrDt, rfl, by simpa using hclen, fun c hc => ?_⟩
        have h1 := hcget c (by simpa using hc)
        simpa only [List.getElem_cons_zero, Array.getElem_toList] using h1
      | succ d' => exact htget d' (by simp at hd; omega)

private theorem bit_get_eq_one_iff (m : BitVec 64) {k : Nat} (hk : k < 64) :
    ((m >>> BitVec.ofNat 64 k) &&& 1#64) = 1#64 ↔ m.toNat.testBit k = true := by
  have h1 : ((m >>> BitVec.ofNat 64 k) &&& 1#64).toNat = (m.toNat >>> k) % 2 := by
    rw [BitVec.toNat_and, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro heq
    have h2 : (m.toNat >>> k) % 2 = 1 := by
      rw [← h1, heq]; rfl
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, h2]; rfl
  · intro htb
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod] at htb
    have h2 : (m.toNat >>> k) % 2 = 1 := by
      cases hc : (m.toNat >>> k) % 2 with
      | zero => rw [hc] at htb; cases htb
      | succ n =>
        have : (m.toNat >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
        omega
    apply BitVec.eq_of_toNat_eq
    rw [h1, h2]; rfl

private theorem bit_or_shl_elim (m : BitVec 64) {d k : Nat} (hd : d < 64) (hk : k < 64)
    (h : (((m ||| (1#64 <<< (d % 64))) >>> BitVec.ofNat 64 k) &&& 1#64) = 1#64) :
    ((m >>> BitVec.ofNat 64 k) &&& 1#64) = 1#64 ∨ k = d := by
  rw [bit_get_eq_one_iff _ hk] at h ⊢
  rw [BitVec.toNat_or, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact Or.inl h1
  · right
    rw [Nat.mod_eq_of_lt hd, BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 by decide,
      Nat.mod_eq_of_lt (by
        have := Nat.pow_lt_pow_right (by omega : 1 < 2) hd
        rw [Nat.shiftLeft_eq]; omega),
      Nat.testBit_shiftLeft] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have h1tb : (1 : Nat).testBit (k - d) = true := h2.2
    cases hkd : k - d with
    | zero => omega
    | succ n =>
      rw [hkd] at h1tb
      simp [Nat.testBit, Nat.shiftRight_succ] at h1tb
      rw [Nat.shiftRight_eq_div_pow] at h1tb
      have h0 : 1 / 2 ^ n / 2 = 0 := Nat.div_eq_of_lt (by have := Nat.div_le_self 1 (2 ^ n); omega)
      rw [h0] at h1tb; omega

private theorem validateDtCtorSorts?_sym_valid {prob : SundanceProb} {dsid : SortId} {dtId : Nat}
    {cw : DtCtorWire} {argSorts : List SmtSort}
    (hval : validateDtCtorSorts? prob dsid dtId cw = some argSorts) :
    ∃ sr : SymRec, prob.syms[cw.ctorSym.toNat]? = some sr ∧
      sr.argPoolOff.toNat + sr.arity.toNat ≤ prob.pool.size ∧
      resolveSortList prob.sorts prob.pool sr.argPoolOff.toNat sr.arity.toNat = some argSorts ∧
      ∀ j < sr.arity.toNat, ∃ asid, prob.pool[sr.argPoolOff.toNat + j]? = some asid ∧
        asid.toNat < prob.sorts.size := by
  unfold validateDtCtorSorts? at hval
  cases hsym : prob.syms[cw.ctorSym.toNat]? with
  | none => rw [hsym] at hval; cases hval
  | some sr =>
    rw [hsym] at hval; simp only [bind, Option.bind_some] at hval
    split at hval
    · cases hval
    · rename_i hcond
      have hpl : sr.argPoolOff.toNat + sr.arity.toNat ≤ prob.pool.size := by
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hcond; omega
      cases hrl : resolveSortList prob.sorts prob.pool sr.argPoolOff.toNat sr.arity.toNat with
      | none => rw [hrl] at hval; cases hval
      | some as' =>
        rw [hrl] at hval; simp only [Option.bind_some] at hval
        split at hval
        · simp only [Option.some.injEq] at hval; subst hval
          refine ⟨sr, rfl, hpl, hrl, ?_⟩
          have hall : ∀ (off k : Nat) (ss : List SmtSort),
              resolveSortList prob.sorts prob.pool off k = some ss →
              ∀ j < k, ∃ asid, prob.pool[off + j]? = some asid ∧ asid.toNat < prob.sorts.size := by
            intro off k
            induction k generalizing off with
            | zero => intro _ _ _ hj; omega
            | succ k ih =>
              intro ss hres j hj
              unfold resolveSortList at hres
              cases hp : prob.pool[off]? with
              | none => rw [hp] at hres; cases hres
              | some sid =>
                rw [hp] at hres; simp only [bind, Option.bind_some] at hres
                cases hrs : resolveSort prob.sorts sid.toNat with
                | none => rw [hrs] at hres; cases hres
                | some σ =>
                  rw [hrs] at hres; simp only [Option.bind_some] at hres
                  cases hrt : resolveSortList prob.sorts prob.pool (off + 1) k with
                  | none => rw [hrt] at hres; cases hres
                  | some tail =>
                    cases j with
                    | zero =>
                      refine ⟨sid, by simpa using hp, ?_⟩
                      cases Nat.lt_or_ge sid.toNat prob.sorts.size with
                      | inl h => exact h
                      | inr h =>
                        unfold resolveSort at hrs
                        rw [Array.getElem?_eq_none h] at hrs; cases hrs
                    | succ j' =>
                      have := ih (off + 1) tail hrt j' (by omega)
                      rwa [show off + 1 + j' = off + (j' + 1) by omega] at this
          exact hall sr.argPoolOff.toNat sr.arity.toNat as' hrl
        · cases hval

private theorem dtDeclsWf_of_loops (prob : SundanceProb)
    (specs : List (Nat × List (List SmtSort)))
    (hspecs : extractValidatedDts? prob prob.dts.toList = some specs)
    (hspLen : specs.length = prob.dts.toList.length)
    (hspGet : ∀ d (hd : d < prob.dts.toList.length),
      ∃ sr, prob.sorts[(prob.dts.toList[d]'hd).sortId.toNat]? = some sr ∧
        sr.kind = .dt ∧ (specs[d]'(by omega)).1 = sr.a.toNat ∧
        ∃ hclen : (specs[d]'(by omega)).2.length = (prob.dts.toList[d]'hd).ctors.size,
          ∀ c (hc : c < (prob.dts.toList[d]'hd).ctors.size),
            validateDtCtorSorts? prob (prob.dts.toList[d]'hd).sortId sr.a.toNat
              ((prob.dts.toList[d]'hd).ctors[c]'hc) =
            some ((specs[d]'(by omega)).2[c]'(by omega)))
    (hprevSorts : ∀ k < prob.sorts.size, ∀ sr, prob.sorts[k]? = some sr → sr.kind = .dt →
      ∃ d < prob.dts.size, ∃ dw srD, prob.dts[d]? = some dw ∧
        prob.sorts[dw.sortId.toNat]? = some srD ∧ srD.kind = .dt ∧ srD.a.toNat = sr.a.toNat)
    (hprevDecls : ∀ d < prob.dts.size, ∃ dw sr, prob.dts[d]? = some dw ∧
      0 < dw.ctors.size ∧ prob.sorts[dw.sortId.toNat]? = some sr ∧ sr.kind = .dt ∧
      (∀ j < d, ∀ dw' sr', prob.dts[j]? = some dw' →
        prob.sorts[dw'.sortId.toNat]? = some sr' → sr'.kind = .dt → sr'.a.toNat ≠ sr.a.toNat) ∧
      ∀ c < dw.ctors.size, ∀ cw, dw.ctors[c]? = some cw →
        (∃ argSorts, validateDtCtorSorts? prob dw.sortId sr.a.toNat cw = some argSorts) ∧
        (allDtSyms prob).count cw.ctorSym.toNat = 1 ∧
        ∀ sel ∈ cw.selSyms.toList, (allDtSyms prob).count sel.toNat = 1)
    (hprevK : ∀ d < prob.dts.size, ∃ dw sr, prob.dts[d]? = some dw ∧
      prob.sorts[dw.sortId.toNat]? = some sr ∧ sr.kind = .dt ∧
      sr.a.toNat ∈ computeInhabitedDts (specs.map Prod.fst) specs specs.length []) :
    DtDeclsWf prob := by
  let declaredDts := specs.map Prod.fst
  have hspSz : specs.length = prob.dts.size := by simpa using hspLen
  have hdeclOfDt : ∀ d < prob.dts.size, ∀ dw sr, prob.dts[d]? = some dw →
      prob.sorts[dw.sortId.toNat]? = some sr → sr.kind = .dt →
      sr.a.toNat ∈ declaredDts := by
    intro d hd dw sr hdw hsr _
    obtain ⟨sr', hsr', _, hfst, _, _⟩ := hspGet d (by simpa using hd)
    have hdwAt : prob.dts.toList[d]'(by simpa using hd) = dw := by
      rw [Array.getElem?_eq_getElem hd, Option.some.injEq] at hdw; simpa using hdw
    rw [hdwAt, hsr, Option.some.injEq] at hsr'; subst hsr'
    rw [← hfst]
    exact List.mem_map.mpr ⟨specs[d]'(by omega), List.getElem_mem (by omega), rfl⟩
  unfold DtDeclsWf checkDtDeclsWf
  rw [hspecs]
  have hallDecl : prob.sorts.toList.all (fun sr =>
      if decide (sr.kind = .dt) then declaredDts.contains sr.a.toNat
      else true) = true := by
    rw [List.all_eq_true]
    intro sr hsrMem
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hsrMem)
    by_cases hkDt : (prob.sorts[idx]'hidx).kind = .dt
    · simp only [hkDt, decide_true, ↓reduceIte, List.contains_iff_mem]
      obtain ⟨d, hdLt, dw, srD, hdwGet, hsrD, hsrDK, hsrDA⟩ :=
        hprevSorts idx hidx _ (Array.getElem?_eq_getElem hidx) hkDt
      rw [← hsrDA]
      exact hdeclOfDt d hdLt dw srD hdwGet hsrD hsrDK
    · simp [hkDt]
  have hnodupDecl : natListNodupB declaredDts = true := by
    apply natListNodupB_of_nodup
    apply nodup_of_getElem_ne
    intro d hd j hj
    have hdLt : d < prob.dts.size := by simp only [declaredDts, List.length_map] at hd; omega
    have hjLt : j < prob.dts.size := Nat.lt_trans hj hdLt
    obtain ⟨dw, sr, hdwGet, _, hsr, hsrDt, hprevNe, _⟩ := hprevDecls d hdLt
    obtain ⟨sr', hsr', _, hfstD, _, _⟩ := hspGet d (by simpa using hdLt)
    have hdwAt : prob.dts.toList[d]'(by simpa using hdLt) = dw := by
      rw [Array.getElem?_eq_getElem hdLt, Option.some.injEq] at hdwGet; simpa using hdwGet
    rw [hdwAt, hsr, Option.some.injEq] at hsr'; subst hsr'
    obtain ⟨dwJ, srJ, hdwJGet, _, hsrJ, hsrJDt, _, _⟩ := hprevDecls j hjLt
    obtain ⟨srJ', hsrJ', _, hfstJ, _, _⟩ := hspGet j (by simpa using hjLt)
    have hdwJAt : prob.dts.toList[j]'(by simpa using hjLt) = dwJ := by
      rw [Array.getElem?_eq_getElem hjLt, Option.some.injEq] at hdwJGet; simpa using hdwJGet
    rw [hdwJAt, hsrJ, Option.some.injEq] at hsrJ'; subst hsrJ'
    simp only [declaredDts, List.getElem_map, hfstD, hfstJ]
    exact hprevNe j hj dwJ srJ hdwJGet hsrJ hsrJDt
  have hnodupSyms : natListNodupB
      ((prob.dts.toList.flatMap fun dw =>
          dw.ctors.toList.map fun cw => cw.ctorSym.toNat) ++
        (prob.dts.toList.flatMap fun dw =>
          dw.ctors.toList.flatMap fun cw =>
            cw.selSyms.toList.map UInt32.toNat)) = true := by
    apply natListNodupB_of_nodup
    apply nodup_of_count_le_one
    intro x hx
    rw [count_allCtorSel_eq_allDtSyms]
    change (allDtSyms prob).count x ≤ 1
    rw [List.mem_append] at hx
    rcases hx with hc | hs
    · rw [List.mem_flatMap] at hc
      obtain ⟨dw, hdwM, hcwM⟩ := hc
      rw [List.mem_map] at hcwM
      obtain ⟨cw, hcwM', rfl⟩ := hcwM
      obtain ⟨d, hd, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hdwM)
      obtain ⟨c, hc, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hcwM')
      obtain ⟨dw', _, hdwGet, _, _, _, _, hctAll⟩ := hprevDecls d hd
      rw [Array.getElem?_eq_getElem hd, Option.some.injEq] at hdwGet; subst hdwGet
      have h1 := (hctAll c hc _ (Array.getElem?_eq_getElem hc)).2.1
      omega
    · rw [List.mem_flatMap] at hs
      obtain ⟨dw, hdwM, hcwM⟩ := hs
      rw [List.mem_flatMap] at hcwM
      obtain ⟨cw, hcwM', hselM⟩ := hcwM
      rw [List.mem_map] at hselM
      obtain ⟨sel, hselM', rfl⟩ := hselM
      obtain ⟨d, hd, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hdwM)
      obtain ⟨c, hc, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hcwM')
      obtain ⟨dw', _, hdwGet, _, _, _, _, hctAll⟩ := hprevDecls d hd
      rw [Array.getElem?_eq_getElem hd, Option.some.injEq] at hdwGet; subst hdwGet
      have h1 := (hctAll c hc _ (Array.getElem?_eq_getElem hc)).2.2 sel hselM'
      omega
  have hallInhab : declaredDts.all
      (computeInhabitedDts declaredDts specs specs.length []).contains = true := by
    rw [List.all_eq_true]
    intro dtId hmem
    rw [List.contains_iff_mem]
    obtain ⟨d, hd, hget⟩ := List.getElem_of_mem hmem
    have hdLt : d < prob.dts.size := by simp only [declaredDts, List.length_map] at hd; omega
    obtain ⟨dw, sr, hdwGet, hsr, _, hin⟩ := hprevK d hdLt
    obtain ⟨sr', hsr', _, hfst, _, _⟩ := hspGet d (by simpa using hdLt)
    have hdwAt : prob.dts.toList[d]'(by simpa using hdLt) = dw := by
      rw [Array.getElem?_eq_getElem hdLt, Option.some.injEq] at hdwGet; simpa using hdwGet
    rw [hdwAt, hsr, Option.some.injEq] at hsr'; subst hsr'
    simp only [declaredDts, List.getElem_map, hfst] at hget
    rwa [← hget]
  simp only [declaredDts, hallDecl, hnodupDecl, hnodupSyms, hallInhab, Bool.and_self]

private theorem wp_dt_decls_check_mask_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inhabMask nDecls : BitVec 64} {n : Nat} {P : Nat → Prop}
    (hnLe : n ≤ 64) (hndEq : nDecls.toNat = n)
    (hinhabAll : ∀ d < n, ((inhabMask >>> BitVec.ofNat 64 d) &&& 1#64) = 1#64 → P d)
    (hret0 : Q (0#64, ()) m) (hret1 : (∀ d < n, P d) → Q (1#64, ()) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Js =>
          .cons
            (fun p =>
              .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var p.fst, Arg.var nDecls, ()))
                fun p_1 =>
                .jnz (Arg.var p_1.fst)
                  (.let_ (Op.mk (.lshr i64) (Arg.var inhabMask, Arg.var p.fst, ())) fun p_2 =>
                   .let_ (Op.mk (.and i64) (Arg.var p_2.fst, Arg.imm 1, ())) fun p_3 =>
                   .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p_3.fst, Arg.imm 0, ()))
                     fun p_4 =>
                   .jnz (Arg.var p_4.fst) (.ret (Arg.imm 0, ()))
                     (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                       .jump Js.fst (Arg.var p.fst, ())))
                  (.ret (Arg.imm 1, ())))
            .nil)
        fun Js => .jump Js.fst (Arg.imm 0, ())) m := by
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) ml => ml = m ∧ k.toNat ≤ n ∧ ∀ d < k.toNat, P d)
    (fun (k, ()) _ => n - k.toNat)
    (fun J hJ => hJ (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ hd => absurd hd (Nat.not_lt_zero _)⟩)
    (fun J (k, ()) ml ⟨hml, hkle, hprev⟩ ih => ?_)
  subst ml
  refine wp_let_cmp_ult_var_split (fun hkLtBv => ?_) (fun hkGe => ?_)
  · dsimp only at hkLtBv
    have hkLt : k.toNat < n := by omega
    sym =>
      fsteps_nogrp
      · tactic => exact hret0
      · tactic => bv_omega
      · tactic =>
          have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
          refine ⟨rfl, by omega, fun d hd => ?_⟩
          rw [hk1] at hd
          by_cases hdk : d < k.toNat
          · exact hprev d hdk
          · have hdeq : d = k.toNat := by omega
            subst hdeq
            have hbit : ((inhabMask >>> BitVec.ofNat 64 k.toNat) &&& 1#64) = 1#64 := by
              have hne0 : ¬ (inhabMask >>> (k.toNat % 64) &&& 1#64) = 0#64 := by assumption
              have hlt2 : (inhabMask >>> (k.toNat % 64) &&& 1#64).toNat < 2 := by
                rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
                  Nat.and_two_pow_sub_one_eq_mod]; omega
              have h1 : (inhabMask >>> (k.toNat % 64) &&& 1#64) = 1#64 := by
                cases hv0 : (inhabMask >>> (k.toNat % 64) &&& 1#64).toNat with
                | zero => exfalso; apply hne0; apply BitVec.eq_of_toNat_eq; exact hv0
                | succ m0 =>
                  apply BitVec.eq_of_toNat_eq
                  have : m0 = 0 := by omega
                  subst this; exact hv0
              have hsh : inhabMask >>> BitVec.ofNat 64 k.toNat = inhabMask >>> (k.toNat % 64) := by
                rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              rwa [hsh]
            exact hinhabAll k.toNat hkLt hbit
  · dsimp only at hkGe
    have hkEq : k.toNat = n := by omega
    rw [hkEq] at hprev
    exact hret1 hprev

private theorem dt_decls_build_specs (prob : SundanceProb)
    (hprevDecls : ∀ d < prob.dts.size, ∃ dw sr, prob.dts[d]? = some dw ∧
      0 < dw.ctors.size ∧ prob.sorts[dw.sortId.toNat]? = some sr ∧ sr.kind = .dt ∧
      (∀ j < d, ∀ dw' sr', prob.dts[j]? = some dw' →
        prob.sorts[dw'.sortId.toNat]? = some sr' → sr'.kind = .dt → sr'.a.toNat ≠ sr.a.toNat) ∧
      ∀ c < dw.ctors.size, ∀ cw, dw.ctors[c]? = some cw →
        (∃ argSorts, validateDtCtorSorts? prob dw.sortId sr.a.toNat cw = some argSorts) ∧
        (allDtSyms prob).count cw.ctorSym.toNat = 1 ∧
        ∀ sel ∈ cw.selSyms.toList, (allDtSyms prob).count sel.toNat = 1) :
    ∃ (specs : List (Nat × List (List SmtSort)))
      (hspLen : specs.length = prob.dts.toList.length),
      extractValidatedDts? prob prob.dts.toList = some specs ∧
      (∀ d (hd : d < prob.dts.toList.length),
        ∃ sr, prob.sorts[(prob.dts.toList[d]'hd).sortId.toNat]? = some sr ∧
          sr.kind = .dt ∧ (specs[d]'(by omega)).1 = sr.a.toNat ∧
          ∃ hclen : (specs[d]'(by omega)).2.length = (prob.dts.toList[d]'hd).ctors.size,
            ∀ c (hc : c < (prob.dts.toList[d]'hd).ctors.size),
              validateDtCtorSorts? prob (prob.dts.toList[d]'hd).sortId sr.a.toNat
                ((prob.dts.toList[d]'hd).ctors[c]'hc) =
              some ((specs[d]'(by omega)).2[c]'(by omega))) ∧
      (∀ d < prob.dts.size, ∀ dw sr, prob.dts[d]? = some dw →
        prob.sorts[dw.sortId.toNat]? = some sr → sr.kind = .dt →
        sr.a.toNat ∈ specs.map Prod.fst) := by
  obtain ⟨specs, hspecs, hspLen, hspGet⟩ :=
    extractValidatedDts?_of_all prob prob.dts.toList (fun dw hdwMem => by
      obtain ⟨d, hd, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hdwMem)
      obtain ⟨dw', sr, hdwGet, hncPos, hsr, hsrDt, _, hctAll⟩ := hprevDecls d hd
      rw [Array.getElem?_eq_getElem hd, Option.some.injEq] at hdwGet
      subst hdwGet
      refine ⟨hncPos, sr, hsr, hsrDt, fun cw hcwMem => ?_⟩
      obtain ⟨c, hc, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hcwMem)
      exact (hctAll c hc _ (Array.getElem?_eq_getElem hc)).1)
  have hspSz : specs.length = prob.dts.size := by simpa using hspLen
  refine ⟨specs, hspLen, hspecs, hspGet, fun d hd dw sr hdwGet hsr _ => ?_⟩
  obtain ⟨sr', hsr', _, hfst, _, _⟩ := hspGet d (by simpa using hd)
  have hdwAt : prob.dts.toList[d]'(by simpa using hd) = dw := by
    rw [Array.getElem?_eq_getElem hd, Option.some.injEq] at hdwGet; simpa using hdwGet
  rw [hdwAt, hsr, Option.some.injEq] at hsr'; subst hsr'
  rw [← hfst]
  exact List.mem_map_of_mem (List.getElem_mem (by omega))

private theorem wp_dt_decls_ctor_val_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml2 : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hValCtor : Γ.Has "sc_dt_validate_ctor" scDtValidateCtorSpec)
    {prob : SundanceProb} {probBytes : List UInt8} {R : Mem 64 → Prop}
    {dw : DtDeclWire} {sr : SortRec} {pos' : Nat}
    {probPtr dtOffBv dsidBv pos ncBv : BitVec 64}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) ml2) (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : DagWf (probToDag prob)) (hdtOff : dtOffBv.toNat = prob.hdr.layout.dtOff)
    (hdsidEq : dsidBv.toNat = dw.sortId.toNat) (hncEq : ncBv.toNat = dw.ctors.size)
    (hsr : prob.sorts[dw.sortId.toNat]? = some sr) (hsrDt : sr.kind = .dt)
    (hpos2 : (pos + 2#64).toNat = pos.toNat + 2)
    (hcc : DtCtorCursor prob.dtRaw dw.ctors pos' (pos.toNat + 2) 0)
    (hret0 : Q (0#64, ()) ml2)
    (hk : ∀ pos2 c : BitVec 64, pos2.toNat = pos' →
      (∀ idx < dw.ctors.size, ∀ cw, dw.ctors[idx]? = some cw →
        (∃ argSorts, validateDtCtorSorts? prob dw.sortId sr.a.toNat cw = some argSorts) ∧
        (allDtSyms prob).count cw.ctorSym.toNat = 1 ∧
        ∀ sel ∈ cw.selSyms.toList, (allDtSyms prob).count sel.toNat = 1) →
      wp Γ Q X (k (pos2, c, ())) ml2) :
    wp Γ Q X
      (.group (sig := [[i64, i64]])
        (fun Js => .cons (fun p =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var p.snd.fst, Arg.var ncBv, ()))
            fun c0 =>
          .jnz (Arg.var c0.fst)
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_dt_validate_ctor"
              (Arg.var probPtr, Arg.var dtOffBv, Arg.var dsidBv, Arg.var p.fst, ()) fun rc =>
             .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rc.fst, Arg.imm 0, ()))
               fun c1 =>
             .jnz (Arg.var c1.fst) (.ret (Arg.imm 0, ()))
               (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun o1 =>
                .let_ (Op.mk (.mul i64) (Arg.var o1.fst, Arg.imm 4, ())) fun o2 =>
                .let_ (Op.mk (.add i64) (Arg.var dtOffBv, Arg.var o2.fst, ())) fun o3 =>
                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                  (Arg.var probPtr, Arg.var o3.fst, ()) fun ns =>
                .let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 2, ())) fun p2a =>
                .let_ (Op.mk (.add i64) (Arg.var p2a.fst, Arg.var ns.fst, ())) fun p2b =>
                .let_ (Op.mk (.add i64) (Arg.var p.snd.fst, Arg.imm 1, ())) fun c1' =>
                .jump Js.fst (Arg.var p2b.fst, Arg.var c1'.fst, ())))
            (k p)) .nil)
        (fun Js => .jump Js.fst (Arg.var (pos + 2#64), Arg.imm 0, ()))) ml2 := by
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hdb := hv.dt_bound
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pos2, c, ()) ml3 =>
      ml3 = ml2 ∧ DtCtorCursor prob.dtRaw dw.ctors pos' pos2.toNat c.toNat ∧
      ∀ idx < c.toNat, ∀ cw, dw.ctors[idx]? = some cw →
        (∃ argSorts, validateDtCtorSorts? prob dw.sortId sr.a.toNat cw = some argSorts) ∧
        (allDtSyms prob).count cw.ctorSym.toNat = 1 ∧
        ∀ sel ∈ cw.selSyms.toList, (allDtSyms prob).count sel.toNat = 1)
    (fun (_, c, ()) _ => dw.ctors.size - c.toNat)
    (fun Jc hJc => hJc (pos + 2#64, 0#64, ()) ml2
      ⟨rfl, by rwa [hpos2], fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Jc (pos2, c, ()) ml3 ⟨hml3, hcc2, hprevCt⟩ ihc => ?_)
  subst ml3
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcLt : c.toNat < dw.ctors.size := by bv_omega
        obtain ⟨hc1, cw, hcwGet, hcwSym, hcwNs, hcwLe, hcwSels, hccNext⟩ :=
          dtCtorCursor_step hcc2 hcLt
        have hpos2Lt : pos2.toNat < prob.dtRaw.size := by omega
        have hdt0 : prob.dtRaw[pos2.toNat]? = some cw.ctorSym := by
          rw [Array.getElem?_eq_getElem hpos2Lt, hcwSym]
        have hdt1 : prob.dtRaw[pos2.toNat + 1]? = some (UInt32.ofNat cw.selSyms.size) := by
          rw [Array.getElem?_eq_getElem hc1, hcwNs]; congr 1
          exact u32_ofNat_eq_of_toNat rfl
        have hcpLe : pos2.toNat + 2 + cw.selSyms.size ≤ prob.dtRaw.size := by
          have := hcc2.2.2.1; omega
        have hsrDs : prob.sorts[dsidBv.toNat]? = some sr := by rwa [hdsidEq]
      fcall hValCtor
      rename_i rcVc hVc01 hVcOk
      fsteps_nogrp
      fcall hRd32
      fsteps
      · tactic => bv_omega
      · tactic =>
          have hVc1 : rcVc = 1#64 := by
            rcases hVc01 with h0 | h1
            · exfalso
              have hne : ¬ rcVc = 0#64 := by assumption
              exact hne h0
            · exact h1
          have hres := hVcOk hVc1
          have hdsU32 : UInt32.ofNat dsidBv.toNat = dw.sortId := by
            rw [hdsidEq]; exact (u32_ofNat_eq_of_toNat rfl).symm
          rw [hdsU32] at hres
          have hnsEq : (rd32Bv64 probBytes (dtOffBv + (pos2 + 1) * 4).toNat).toNat =
              cw.selSyms.size := by
            have ho : (dtOffBv + (pos2 + 1) * 4).toNat =
                prob.hdr.layout.dtOff + 4 * (pos2.toNat + 1) := by bv_omega
            have hdt := hv.dt_get (pos2.toNat + 1) hc1
            rw [Array.getElem?_eq_getElem hc1, Option.some.injEq] at hdt
            rw [rd32Bv64_toNat, ho, ← hdt, hcwNs]
          have hpN : (pos2 + 2 + rd32Bv64 probBytes (dtOffBv + (pos2 + 1) * 4).toNat).toNat =
              pos2.toNat + 2 + cw.selSyms.size := by bv_omega
          have hc1' : (c + 1).toNat = c.toNat + 1 := by bv_omega
          refine ⟨rfl, by rwa [hpN, hc1'], fun idx hidx cw' hcw' => ?_⟩
          rw [hc1'] at hidx
          by_cases hkc : idx < c.toNat
          · exact hprevCt idx hkc cw' hcw'
          · have hkeq : idx = c.toNat := by omega
            subst hkeq; rw [hcwGet, Option.some.injEq] at hcw'; subst hcw'; exact hres
    · ftactic =>
        have hcle := hcc2.1
        have hcEq : c.toNat = dw.ctors.size := by bv_omega
        rw [hcEq] at hcc2 hprevCt
        exact hk pos2 c (dtCtorCursor_done hcc2) hprevCt

private theorem wp_dt_decls_ctor_inhab_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml4 : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hCtorInhab : Γ.Has "sc_dt_ctor_inhab" scDtCtorInhabSpec)
    {prob : SundanceProb} {probBytes : List UInt8} {R : Mem 64 → Prop}
    {specs : List (Nat × List (List SmtSort))} {f pos' : Nat}
    {dw : DtDeclWire} {sr : SortRec}
    {probPtr sortOffBv dtOffBv nDtBv inhabMask d p2 ncBv : BitVec 64}
    {k : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) ml4) (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : DagWf (probToDag prob))
    (hsortOff : sortOffBv.toNat = prob.hdr.layout.sortOff)
    (hdtOff : dtOffBv.toNat = prob.hdr.layout.dtOff)
    (hnDt : nDtBv.toNat = prob.dtRaw.size)
    (hndLe : prob.dts.size ≤ 64) (hdLt : d.toNat < prob.dts.size)
    (hspSz : specs.length = prob.dts.size)
    (hdwAt : prob.dts.toList[d.toNat]'(by simpa using hdLt) = dw)
    (hspFst : (specs[d.toNat]'(by omega)).1 = sr.a.toNat)
    (hspCLen : (specs[d.toNat]'(by omega)).2.length =
      (prob.dts.toList[d.toNat]'(by simpa using hdLt)).ctors.size)
    (hspCGet : ∀ c (hc : c < (prob.dts.toList[d.toNat]'(by simpa using hdLt)).ctors.size),
      validateDtCtorSorts? prob (prob.dts.toList[d.toNat]'(by simpa using hdLt)).sortId sr.a.toNat
        ((prob.dts.toList[d.toNat]'(by simpa using hdLt)).ctors[c]'hc) =
      some ((specs[d.toNat]'(by omega)).2[c]'(by omega)))
    (hdeclOfDt : ∀ j < prob.dts.size, ∀ dw0 sr0, prob.dts[j]? = some dw0 →
      prob.sorts[dw0.sortId.toNat]? = some sr0 → sr0.kind = .dt →
      sr0.a.toNat ∈ specs.map Prod.fst)
    (hinhabF : ∀ j < prob.dts.size, ((inhabMask >>> BitVec.ofNat 64 j) &&& 1#64) = 1#64 →
      ∃ dw0 sr0, prob.dts[j]? = some dw0 ∧ prob.sorts[dw0.sortId.toNat]? = some sr0 ∧
        sr0.kind = .dt ∧ sr0.a.toNat ∈ computeInhabitedDts (specs.map Prod.fst) specs f [])
    (hncEq : ncBv.toNat = dw.ctors.size) (hp2' : (p2 + 2#64).toNat = p2.toNat + 2)
    (hcc : DtCtorCursor prob.dtRaw dw.ctors pos' (p2.toNat + 2) 0)
    (hk : ∀ p3 anyOk c : BitVec 64, p3.toNat = pos' →
      (anyOk = 1#64 → sr.a.toNat ∈ computeInhabitedDts (specs.map Prod.fst) specs (f + 1) []) →
      wp Γ Q X (k (p3, anyOk, c, ())) ml4) :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64]])
        (fun Js => .cons (fun p =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
            (Arg.var p.snd.snd.fst, Arg.var ncBv, ())) fun c0 =>
          .jnz (Arg.var c0.fst)
            (.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun o0 =>
             .let_ (Op.mk (.add i64) (Arg.var dtOffBv, Arg.var o0.fst, ())) fun o1 =>
             .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
               (Arg.var probPtr, Arg.var o1.fst, ()) fun csym =>
             .let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun o2 =>
             .let_ (Op.mk (.mul i64) (Arg.var o2.fst, Arg.imm 4, ())) fun o3 =>
             .let_ (Op.mk (.add i64) (Arg.var dtOffBv, Arg.var o3.fst, ())) fun o4 =>
             .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
               (Arg.var probPtr, Arg.var o4.fst, ()) fun ns =>
             .group (sig := [[i64]])
               (fun _ => .cons (fun a =>
                 .let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 2, ())) fun p3a =>
                 .let_ (Op.mk (.add i64) (Arg.var p3a.fst, Arg.var ns.fst, ())) fun p3b =>
                 .let_ (Op.mk (.add i64) (Arg.var p.snd.snd.fst, Arg.imm 1, ())) fun c1 =>
                 .jump Js.fst (Arg.var p3b.fst, Arg.var a.fst, Arg.var c1.fst, ())) .nil)
               (fun Ja =>
                 .let_ (Op.mk (.lshr i64) (Arg.var inhabMask, Arg.var d, ())) fun sh =>
                 .let_ (Op.mk (.and i64) (Arg.var sh.fst, Arg.imm 1, ())) fun bit =>
                 .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var bit.fst, Arg.imm 0, ()))
                   fun cb =>
                 .jnz (Arg.var cb.fst)
                   (.let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                      (Arg.var p.snd.fst, Arg.imm 0, ())) fun ca =>
                    .jnz (Arg.var ca.fst)
                      (.group (sig := [[i64]])
                        (fun _ => .cons (fun a => .jump Ja.fst (Arg.var a.fst, ())) .nil)
                        (fun Jb =>
                          .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                            "sc_dt_ctor_inhab"
                            (Arg.var probPtr, Arg.var sortOffBv, Arg.var dtOffBv, Arg.var nDtBv,
                              Arg.var csym.fst, Arg.var inhabMask, ()) fun rc =>
                          .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                            (Arg.var rc.fst, Arg.imm 1, ())) fun cr =>
                          .jnz (Arg.var cr.fst) (.jump Jb.fst (Arg.imm 1, ()))
                            (.jump Jb.fst (Arg.var p.snd.fst, ()))))
                      (.jump Ja.fst (Arg.var p.snd.fst, ())))
                   (.jump Ja.fst (Arg.var p.snd.fst, ()))))
            (k p)) .nil)
        (fun Js => .jump Js.fst (Arg.var (p2 + 2#64), Arg.imm 0, Arg.imm 0, ()))) ml4 := by
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hdb := hv.dt_bound
  let declaredDts := specs.map Prod.fst
  let curInhab := computeInhabitedDts declaredDts specs f []
  let nextInhab := computeInhabitedDts declaredDts specs (f + 1) []
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p3, anyOk, c, ()) ml5 =>
      ml5 = ml4 ∧ DtCtorCursor prob.dtRaw dw.ctors pos' p3.toNat c.toNat ∧
      (anyOk = 1#64 → sr.a.toNat ∈ nextInhab))
    (fun (_, _, c, ()) _ => dw.ctors.size - c.toNat)
    (fun J5 hJ5 => hJ5 (p2 + 2#64, 0#64, 0#64, ()) ml4
      ⟨rfl, by rwa [hp2'], fun h => absurd h (by decide)⟩)
    (fun J5 (p3, anyOk, c, ()) ml5 ⟨hml5, hcc3, hanyOk⟩ ih5 => ?_)
  subst ml5
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcLt : c.toNat < dw.ctors.size := by bv_omega
        obtain ⟨hc1, cw, hcwGet, hcwSym, hcwNs, hcwLe, _, hccNext⟩ := dtCtorCursor_step hcc3 hcLt
        have hp3Lt : p3.toNat < prob.dtRaw.size := by omega
      fcall hRd32
      fsteps_nogrp
      fcall hRd32
      ftactic =>
        have hcsymEq : (rd32Bv64 probBytes (dtOffBv + p3 * 4).toNat).toNat = cw.ctorSym.toNat := by
          have ho : (dtOffBv + p3 * 4).toNat = prob.hdr.layout.dtOff + 4 * p3.toNat := by bv_omega
          have hdt := hv.dt_get p3.toNat hp3Lt
          rw [Array.getElem?_eq_getElem hp3Lt, Option.some.injEq] at hdt
          rw [rd32Bv64_toNat, ho, ← hdt, hcwSym]
        have hnsEq : (rd32Bv64 probBytes (dtOffBv + (p3 + 1) * 4).toNat).toNat =
            cw.selSyms.size := by
          have ho : (dtOffBv + (p3 + 1) * 4).toNat =
              prob.hdr.layout.dtOff + 4 * (p3.toNat + 1) := by bv_omega
          have hdt := hv.dt_get (p3.toNat + 1) hc1
          rw [Array.getElem?_eq_getElem hc1, Option.some.injEq] at hdt
          rw [rd32Bv64_toNat, ho, ← hdt, hcwNs]
        generalize gcs : rd32Bv64 probBytes (dtOffBv + p3 * 4).toNat = csymBv
        generalize gns' : rd32Bv64 probBytes (dtOffBv + (p3 + 1) * 4).toNat = nsBv
        rw [gcs] at hcsymEq; rw [gns'] at hnsEq; clear gcs gns'
        refine wp_join_group (ts := [i64])
          (fun (anyOk', ()) m' => m' = ml4 ∧ (anyOk' = 1#64 → sr.a.toNat ∈ nextInhab))
          (fun _ (anyOk', ()) m' ⟨hm', hany'⟩ => ?_) (fun Ja hJa => ?_)
        · subst m'
          sym =>
            fsteps_nogrp
            · tactic => bv_omega
            · tactic =>
                have hpos'Le : pos' ≤ prob.dtRaw.size := hcc3.2.2.1
                have hpN : (p3 + 2 + nsBv).toNat = p3.toNat + 2 + cw.selSyms.size := by bv_omega
                have hc1' : (c + 1).toNat = c.toNat + 1 := by bv_omega
                exact ⟨rfl, by rwa [hpN, hc1'], hany'⟩
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have hvalCw := hspCGet c.toNat (by simpa [hdwAt] using hcLt)
                have hcwAt : dw.ctors[c.toNat]'hcLt = cw := by
                  rw [Array.getElem?_eq_getElem hcLt, Option.some.injEq] at hcwGet; exact hcwGet
                simp only [hdwAt, hcwAt] at hvalCw
                obtain ⟨csymRec, hcsymGet, hcpl, hresList, hallArgs⟩ :=
                  validateDtCtorSorts?_sym_valid hvalCw
                have hcsymGet' : prob.syms[csymBv.toNat]? = some csymRec := by rwa [hcsymEq]
                refine wp_join_group (ts := [i64])
                  (fun (anyOk', ()) m' => m' = ml4 ∧ (anyOk' = 1#64 → sr.a.toNat ∈ nextInhab))
                  (fun _ (anyOk', ()) m' ⟨hm', h⟩ => by
                    subst m'; exact hJa (anyOk', ()) ml4 ⟨rfl, h⟩)
                  (fun Jb hJb => ?_)
                refine ⟨_, X, hCtorInhab _ ml4 _ X
                  ⟨prob, probBytes, csymRec, declaredDts, curInhab, R, hm, hprob, hwf, hsortOff,
                    hdtOff, hnDt, hcsymGet', hcpl, hallArgs, hndLe, hdeclOfDt, hinhabF,
                    fun rcCi hCi01 hCiOk => ?_⟩,
                  fun _ _ h => h, fun _ _ _ _ h => h⟩
                refine wp_let_cmp_eq_imm_split (fun h1 => ?_) (fun _ => ?_)
                · refine hJb (1#64, ()) ml4 ⟨rfl, fun _ => ?_⟩
                  have hallInhab := hCiOk h1 _ hresList
                  have hspMem : (sr.a.toNat, (specs[d.toNat]'(by omega)).2) ∈ specs := by
                    rw [← hspFst]; exact List.getElem_mem (by omega)
                  have hcLtSp : c.toNat < (specs[d.toNat]'(by omega)).2.length := by
                    rw [hspCLen, hdwAt]; exact hcLt
                  exact (computeInhabitedDts_step declaredDts specs f []).2 sr.a.toNat _ hspMem
                    ⟨_, List.getElem_mem hcLtSp, List.all_eq_true.mp hallInhab⟩
                · exact hJb (anyOk, ()) ml4 ⟨rfl, hanyOk⟩
            · tactic => exact ⟨rfl, hanyOk⟩
            · tactic => exact ⟨rfl, hanyOk⟩
    · ftactic =>
        have hcle := hcc3.1
        have hcEq : c.toNat = dw.ctors.size := by bv_omega
        rw [hcEq] at hcc3
        exact hk p3 anyOk c (dtCtorCursor_done hcc3) hanyOk

/-- `sc_validate_dt_decls` satisfies `scValidateDtDeclsSpec`. -/
theorem sc_validate_dt_decls_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hHas : Γ.Has "sc_dt_has_dtid" scDtHasDtidSpec)
    (hValCtor : Γ.Has "sc_dt_validate_ctor" scDtValidateCtorSpec)
    (hCtorInhab : Γ.Has "sc_dt_ctor_inhab" scDtCtorInhabSpec) :
    ∀ xs m Q X, scValidateDtDeclsSpec xs m Q X → Func.wp Γ sc_validate_dt_decls_body xs m Q X := by
  rintro ⟨probPtr, ⟨⟩⟩ mem Q X ⟨prob, probBytes, R, hm, hprob, hwf, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsb := hv.sort_bound; have hdb := hv.dt_bound
  unfold Func.wp sc_validate_dt_decls_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hProbSec
    fsteps_nogrp
    fcall hProbSec
    ftactic =>
      have hnSorts : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
        rw [rd32Bv64_toNat]; exact hv.nSorts_eq
      have hnDt : (rd32Bv64 probBytes (36 : BitVec 64).toNat).toNat = prob.dtRaw.size := by
        rw [rd32Bv64_toNat]; exact hv.nDt_eq
      have hsortOff : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (0 : BitVec 64).toNat)).toNat = prob.hdr.layout.sortOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.sortOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hdtOff : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (7 : BitVec 64).toNat)).toNat = prob.hdr.layout.dtOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.dtOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      generalize gns : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      generalize gnd : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
      generalize gso : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (0 : BitVec 64).toNat) = sortOffBv
      generalize gdo : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (7 : BitVec 64).toNat) = dtOffBv
      rw [gns] at hnSorts; rw [gnd] at hnDt; rw [gso] at hsortOff; rw [gdo] at hdtOff
      clear gns gnd gso gdo
      sym =>
        fsteps_nogrp
        ftactic =>
          -- Loop 1: every `.dt` sort in `prob.sorts` is declared in `prob.dts`
          refine wp_loop_inv (ts := [i64])
            (fun (i, ()) ml =>
              ml = mem ∧ i.toNat ≤ prob.sorts.size ∧
              ∀ k < i.toNat, ∀ sr, prob.sorts[k]? = some sr → sr.kind = .dt →
                ∃ d < prob.dts.size, ∃ dw srD, prob.dts[d]? = some dw ∧
                  prob.sorts[dw.sortId.toNat]? = some srD ∧ srD.kind = .dt ∧
                  srD.a.toNat = sr.a.toNat)
            (fun (i, ()) _ => prob.sorts.size - i.toNat)
            (fun J1 hJ1 => ?_) (fun J1 (i, ()) ml hi1 ih1 => ?_)
          · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => by bv_omega⟩
          · rcases hi1 with ⟨rfl, hile, hprevSorts⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hiLt : i.toNat < prob.sorts.size := by bv_omega
                  obtain ⟨sr, hsr, hsrK, hsrA⟩ := hv.sort_get i.toNat hiLt
                  refine wp_join_grp_mem
                    (fun _ => sr.kind = .dt →
                      ∃ d < prob.dts.size, ∃ dw srD, prob.dts[d]? = some dw ∧
                        prob.sorts[dw.sortId.toNat]? = some srD ∧ srD.kind = .dt ∧
                        srD.a.toNat = sr.a.toNat)
                    (fun _ hcurDt => ?_) (fun Jsi hJsi => ?_)
                  · sym =>
                      fsteps
                      · tactic => bv_omega
                      · tactic =>
                          have hi1' : (i + 1).toNat = i.toNat + 1 := by bv_omega
                          refine ⟨rfl, by omega, fun k hk sr' hsr' hkDt => ?_⟩
                          rw [hi1'] at hk
                          by_cases hki : k < i.toNat
                          · exact hprevSorts k hki sr' hsr' hkDt
                          · have hkeq : k = i.toNat := by omega
                            subst hkeq; rw [hsr, Option.some.injEq] at hsr'; subst hsr'
                            exact hcurDt hkDt
                  · sym =>
                      fsteps_nogrp
                      fcall hRd32
                      ftactic =>
                        have hskEq : (rd32Bv64 probBytes (sortOffBv + i * 16 + 4).toNat).toNat =
                            sr.kind.toUInt32.toNat := by
                          have ho : (sortOffBv + i * 16 + 4).toNat =
                              prob.hdr.layout.sortOff + 16 * i.toNat + 4 := by bv_omega
                          rw [rd32Bv64_toNat, ho, ← hsrK]
                        generalize gsk : rd32Bv64 probBytes (sortOffBv + i * 16 + 4).toNat = skBv
                        rw [gsk] at hskEq; clear gsk
                        sym =>
                          fsteps_nogrp
                          · fcall hRd32
                            fsteps_nogrp
                            fcall hHas
                            rename_i rHas hHasZ hHasP
                            fsteps
                            · tactic => exact hret0
                            · tactic =>
                                intro _
                                have hrNe : rHas ≠ 0#64 := by assumption
                                obtain ⟨d, hdLt, _, dw, srD, hdwGet, hsrD, hsrDK, hsrDA, _⟩ :=
                                  hHasP hrNe
                                have haEq :
                                    (rd32Bv64 probBytes (sortOffBv + i * 16 + 8).toNat).toNat =
                                    sr.a.toNat := by
                                  have ho : (sortOffBv + i * 16 + 8).toNat =
                                      prob.hdr.layout.sortOff + 16 * i.toNat + 8 := by bv_omega
                                  rw [rd32Bv64_toNat, ho, ← hsrA]
                                rw [haEq] at hsrDA
                                exact ⟨d, hdLt, dw, srD, hdwGet, hsrD, hsrDK, hsrDA⟩
                          · tactic =>
                              intro hkDt
                              have hne : ¬ skBv = 9#64 := by assumption
                              exfalso; apply hne; apply BitVec.eq_of_toNat_eq
                              rw [hskEq, hkDt]; rfl
              · tactic =>
                  apply hQ 1#64 (Or.inr rfl); intro _
                  have hiEq : i.toNat = prob.sorts.size := by bv_omega
                  rw [hiEq] at hprevSorts
                  have hdt0 : prob.dtRaw.size = 0 := by bv_omega
                  have hcur0 : DtTableCursor prob.dtRaw prob.dts prob.dtRaw.size 0 := by
                    rw [hdt0]; exact dtTableCursor_init hprob
                  have hdts0 : prob.dts.size = 0 := (dtTableCursor_done hcur0).symm
                  have hdtsNil : prob.dts.toList = [] := by
                    rw [← List.length_eq_zero_iff, Array.length_toList]; exact hdts0
                  unfold DtDeclsWf checkDtDeclsWf
                  rw [hdtsNil]; simp only [extractValidatedDts?, List.map_nil, List.flatMap_nil,
                    List.append_nil, natListNodupB, List.all_nil, Bool.and_true]
                  rw [List.all_eq_true]
                  intro sr hsrMem
                  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hsrMem)
                  by_cases hkDt : (prob.sorts[k]'hk).kind = .dt
                  · obtain ⟨d, hdLt, _⟩ := hprevSorts k hk _ (Array.getElem?_eq_getElem hk) hkDt
                    omega
                  · simp [hkDt]
              · ftactic =>
                  have hiEq : i.toNat = prob.sorts.size := by bv_omega
                  rw [hiEq] at hprevSorts
                  -- Loop 2: validate all datatype decls, distinct dtIds, and all ctors/sels
                  refine wp_loop_inv (ts := [i64, i64])
                    (fun (pos, nDecls, ()) ml2 =>
                      ml2 = ml ∧ DtTableCursor prob.dtRaw prob.dts pos.toNat nDecls.toNat ∧
                      nDecls.toNat ≤ 64 ∧
                      ∀ d < nDecls.toNat, ∃ dw sr, prob.dts[d]? = some dw ∧
                        0 < dw.ctors.size ∧ prob.sorts[dw.sortId.toNat]? = some sr ∧
                        sr.kind = .dt ∧
                        (∀ j < d, ∀ dw' sr', prob.dts[j]? = some dw' →
                          prob.sorts[dw'.sortId.toNat]? = some sr' → sr'.kind = .dt →
                          sr'.a.toNat ≠ sr.a.toNat) ∧
                        (∀ c < dw.ctors.size, ∀ cw, dw.ctors[c]? = some cw →
                          (∃ argSorts,
                            validateDtCtorSorts? prob dw.sortId sr.a.toNat cw = some argSorts) ∧
                          (allDtSyms prob).count cw.ctorSym.toNat = 1 ∧
                          ∀ sel ∈ cw.selSyms.toList, (allDtSyms prob).count sel.toNat = 1))
                    (fun (pos, _, ()) _ => prob.dtRaw.size - pos.toNat)
                    (fun J2 hJ2 => ?_) (fun J2 (pos, nDecls, ()) ml2 h2 ih2 => ?_)
                  · sym =>
                      fsteps
                      tactic =>
                        exact ⟨rfl, dtTableCursor_init hprob, by bv_omega, fun _ hd => by bv_omega⟩
                  · rcases h2 with ⟨rfl, hcur, hndLe, hprevDecls⟩
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hret0
                      · ftactic =>
                          have hposLt : pos.toNat < prob.dtRaw.size := by bv_omega
                          have hndLt64 : nDecls.toNat < 64 := by bv_omega
                          obtain ⟨h1, dw, pos', hdLt, hdwGet, hdwSid, hdwNc, hge2, hpos'Le,
                            hcc, hnextCur⟩ := dtTableCursor_step hcur hposLt
                        fcall hRd32
                        fsteps_nogrp
                        fcall hRd32
                        ftactic =>
                          have hdsidEq : (rd32Bv64 probBytes (dtOffBv + pos * 4).toNat).toNat =
                              dw.sortId.toNat := by
                            have ho : (dtOffBv + pos * 4).toNat =
                                prob.hdr.layout.dtOff + 4 * pos.toNat := by bv_omega
                            have hdt := hv.dt_get pos.toNat hposLt
                            rw [Array.getElem?_eq_getElem hposLt, Option.some.injEq] at hdt
                            rw [rd32Bv64_toNat, ho, ← hdt, hdwSid]
                          have hncEq :
                              (rd32Bv64 probBytes (dtOffBv + (pos + 1) * 4).toNat).toNat =
                              dw.ctors.size := by
                            have ho : (dtOffBv + (pos + 1) * 4).toNat =
                                prob.hdr.layout.dtOff + 4 * (pos.toNat + 1) := by bv_omega
                            have hdt := hv.dt_get (pos.toNat + 1) h1
                            rw [Array.getElem?_eq_getElem h1, Option.some.injEq] at hdt
                            rw [rd32Bv64_toNat, ho, ← hdt, hdwNc]
                          generalize gds : rd32Bv64 probBytes (dtOffBv + pos * 4).toNat = dsidBv
                          generalize gnc :
                            rd32Bv64 probBytes (dtOffBv + (pos + 1) * 4).toNat = ncBv
                          rw [gds] at hdsidEq; rw [gnc] at hncEq; clear gds gnc
                        fsteps_nogrp
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · ftactic =>
                            have hsidLt : dw.sortId.toNat < prob.sorts.size := by bv_omega
                            have hncPos : 0 < dw.ctors.size := by bv_omega
                            obtain ⟨sr, hsr, hsrK, hsrA⟩ := hv.sort_get dw.sortId.toNat hsidLt
                          fcall hRd32
                          ftactic =>
                            have hskEq :
                                (rd32Bv64 probBytes (sortOffBv + dsidBv * 16 + 4).toNat).toNat =
                                sr.kind.toUInt32.toNat := by
                              have ho : (sortOffBv + dsidBv * 16 + 4).toNat =
                                  prob.hdr.layout.sortOff + 16 * dw.sortId.toNat + 4 := by
                                bv_omega
                              rw [rd32Bv64_toNat, ho, ← hsrK]
                            generalize gsk :
                              rd32Bv64 probBytes (sortOffBv + dsidBv * 16 + 4).toNat = skBv
                            rw [gsk] at hskEq; clear gsk
                          fsteps_nogrp
                          · tactic => exact hret0
                          · fcall hRd32
                            fsteps_nogrp
                            fcall hHas
                            rename_i rHas hHasZ hHasP
                            fsteps_nogrp
                            · tactic => exact hret0
                            · ftactic =>
                                have hsrDt : sr.kind = .dt := sortKind_eq_dt (by bv_omega)
                                have hdtidEq : (rd32Bv64 probBytes
                                    (sortOffBv + dsidBv * 16 + 8).toNat).toNat = sr.a.toNat := by
                                  have ho : (sortOffBv + dsidBv * 16 + 8).toNat =
                                      prob.hdr.layout.sortOff +
                                        16 * dw.sortId.toNat + 8 := by bv_omega
                                  rw [rd32Bv64_toNat, ho, ← hsrA]
                                have hrEq : rHas = nDecls + 1 := by assumption
                                have hrNe : rHas ≠ 0#64 := by bv_omega
                                obtain ⟨d0, _, hd0Eq, _, _, _, _, _, _, hprevNe⟩ := hHasP hrNe
                                have hd0Is : d0 = nDecls.toNat := by bv_omega
                                subst hd0Is
                                rw [hdtidEq] at hprevNe
                                refine wp_dt_decls_ctor_val_loop hRd32 hValCtor hm hprob hwf
                                  hdtOff hdsidEq hncEq hsr hsrDt (by bv_omega) hcc hret0
                                  (fun pos2 c hpEq hprevCt => ?_)
                                sym =>
                                  fsteps
                                  · tactic => bv_omega
                                  · tactic =>
                                      have hnd1 : (nDecls + 1).toNat = nDecls.toNat + 1 := by
                                        bv_omega
                                      refine ⟨rfl, by rwa [hpEq, hnd1], by omega, fun d' hd' => ?_⟩
                                      rw [hnd1] at hd'
                                      by_cases hdd : d' < nDecls.toNat
                                      · exact hprevDecls d' hdd
                                      · have hdeq : d' = nDecls.toNat := by omega
                                        subst hdeq
                                        exact ⟨dw, sr, hdwGet, hncPos, hsr, hsrDt,
                                          hprevNe, hprevCt⟩
                      · ftactic =>
                          -- Loop 2 exit: build `specs` and run Loop 3 (inhabitation fixed point)
                          have hple := hcur.2.1
                          have hpEq : pos.toNat = prob.dtRaw.size := by bv_omega
                          rw [hpEq] at hcur
                          have hndEq : nDecls.toNat = prob.dts.size := dtTableCursor_done hcur
                          rw [hndEq] at hprevDecls hndLe
                          obtain ⟨specs, hspLen, hspecs, hspGet, hdeclOfDt⟩ :=
                            dt_decls_build_specs prob hprevDecls
                          have hspSz : specs.length = prob.dts.size := by simpa using hspLen
                          let declaredDts := specs.map Prod.fst
                          clear hHas hValCtor hProbSec ih1 ih2 hcur hple hpEq hile hsb hlen64
                          refine wp_loop_inv (ts := [i64, i64])
                            (fun (inhabMask, round, ()) ml3 =>
                              ml3 = ml2 ∧ round.toNat ≤ prob.dts.size ∧
                              ∃ f ≤ round.toNat,
                                ∀ d < prob.dts.size,
                                  ((inhabMask >>> BitVec.ofNat 64 d) &&& 1#64) = 1#64 →
                                  ∃ dw sr, prob.dts[d]? = some dw ∧
                                    prob.sorts[dw.sortId.toNat]? = some sr ∧ sr.kind = .dt ∧
                                    sr.a.toNat ∈ computeInhabitedDts declaredDts specs f [])
                            (fun (_, round, ()) _ => prob.dts.size - round.toNat)
                            (fun J3 hJ3 => ?_) (fun J3 (inhabMask, round, ()) ml3 h3 ih3 => ?_)
                          · exact hJ3 (0#64, 0#64, ()) ml2
                              ⟨rfl, Nat.zero_le _, 0, Nat.le_refl _, fun d hd hbit => by
                                change ((0#64 >>> BitVec.ofNat 64 d) &&& 1#64) = 1#64 at hbit
                                rw [bit_get_eq_one_iff 0#64 (by omega)] at hbit
                                simp at hbit⟩
                          · rcases h3 with ⟨rfl, hroundLe, f, hfLe, hinhabF⟩
                            refine wp_let_cmp_ult_var_split (fun hrLtBv => ?_) (fun hge => ?_)
                            · have hrLt : round.toNat < prob.dts.size := by
                                dsimp only at hrLtBv; omega
                              let curInhab := computeInhabitedDts declaredDts specs f []
                              let nextInhab := computeInhabitedDts declaredDts specs (f + 1) []
                              -- Middle loop over `prob.dts`: `(new_mask, p2, d)`
                              refine wp_loop_inv (ts := [i64, i64, i64])
                                (fun (newMask, p2, d, ()) ml4 =>
                                  ml4 = ml3 ∧ DtTableCursor prob.dtRaw prob.dts p2.toNat d.toNat ∧
                                  ∀ k < prob.dts.size,
                                    ((newMask >>> BitVec.ofNat 64 k) &&& 1#64) = 1#64 →
                                    ∃ dw sr, prob.dts[k]? = some dw ∧
                                      prob.sorts[dw.sortId.toNat]? = some sr ∧ sr.kind = .dt ∧
                                      sr.a.toNat ∈ nextInhab)
                                (fun (_, p2, _, ()) _ => prob.dtRaw.size - p2.toNat)
                                (fun J4 hJ4 => ?_) (fun J4 (newMask, p2, d, ()) ml4 h4 ih4 => ?_)
                              · exact hJ4 (inhabMask, 0#64, 0#64, ()) ml3
                                  ⟨rfl, dtTableCursor_init hprob, fun k hk hbit => by
                                    obtain ⟨dw, sr, hdw, hsr, hsrDt, hin⟩ := hinhabF k hk hbit
                                    exact ⟨dw, sr, hdw, hsr, hsrDt,
                                      (computeInhabitedDts_step declaredDts specs f []).1 _ hin⟩⟩
                              · rcases h4 with ⟨rfl, hcur2, hnewOk⟩
                                refine wp_let_cmp_ult_var_split (fun hp2LtBv => ?_) (fun _ => ?_)
                                · have hp2Lt : p2.toNat < prob.dtRaw.size := by
                                    dsimp only at hp2LtBv; omega
                                  obtain ⟨h1, dw, pos', hdLt, hdwGet, _, hdwNc, hge2, hpos'Le,
                                    hcc, hnextCur⟩ := dtTableCursor_step hcur2 hp2Lt
                                  obtain ⟨dw', sr, hdwGet', _, hsr, hsrDt, _, hctAll⟩ :=
                                    hprevDecls d.toNat hdLt
                                  rw [hdwGet, Option.some.injEq] at hdwGet'; subst hdwGet'
                                  obtain ⟨sr', hsr', _, hspFst, hspCLen, hspCGet⟩ :=
                                    hspGet d.toNat (by simpa using hdLt)
                                  have hdwAt :
                                      prob.dts.toList[d.toNat]'(by simpa using hdLt) = dw := by
                                    rw [Array.getElem?_eq_getElem hdLt, Option.some.injEq] at hdwGet
                                    simpa using hdwGet
                                  rw [hdwAt, hsr, Option.some.injEq] at hsr'; subst hsr'
                                  sym =>
                                    fsteps_nogrp
                                    fcall hRd32
                                    ftactic =>
                                      have hncEq : (rd32Bv64 probBytes
                                          (dtOffBv + (p2 + 1) * 4).toNat).toNat =
                                          dw.ctors.size := by
                                        have ho : (dtOffBv + (p2 + 1) * 4).toNat =
                                            prob.hdr.layout.dtOff + 4 * (p2.toNat + 1) := by
                                          bv_omega
                                        have hdt := hv.dt_get (p2.toNat + 1) h1
                                        rw [Array.getElem?_eq_getElem h1, Option.some.injEq] at hdt
                                        rw [rd32Bv64_toNat, ho, ← hdt, hdwNc]
                                      generalize gnc : rd32Bv64 probBytes
                                        (dtOffBv + (p2 + 1) * 4).toNat = ncBv
                                      rw [gnc] at hncEq; clear gnc
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_dt_decls_ctor_inhab_loop hRd32 hCtorInhab hm hprob
                                        hwf hsortOff hdtOff hnDt hndLe hdLt hspSz hdwAt hspFst
                                        hspCLen hspCGet hdeclOfDt hinhabF hncEq (by bv_omega) hcc
                                        (fun p3 anyOk c hpEq hanyOk => ?_)
                                      refine wp_join_group (ts := [i64])
                                        (fun (nm', ()) m' => m' = ml4 ∧
                                          ∀ k < prob.dts.size,
                                            ((nm' >>> BitVec.ofNat 64 k) &&& 1#64) = 1#64 →
                                            ∃ dw0 sr0, prob.dts[k]? = some dw0 ∧
                                              prob.sorts[dw0.sortId.toNat]? = some sr0 ∧
                                              sr0.kind = .dt ∧ sr0.a.toNat ∈ nextInhab)
                                        (fun _ (nm', ()) m' ⟨hm', hnm'⟩ => ?_)
                                        (fun Jm hJm => ?_)
                                      · subst m'
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => omega
                                          · tactic =>
                                              have hd1 : (d + 1).toNat = d.toNat + 1 := by bv_omega
                                              exact ⟨rfl, by rwa [hpEq, hd1], hnm'⟩
                                      · sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              refine ⟨rfl, fun k hk hbit => ?_⟩
                                              have h1 : anyOk = 1#64 := by assumption
                                              rcases bit_or_shl_elim newMask
                                                (by omega : d.toNat < 64)
                                                (by omega : k < 64) hbit with h0 | rfl
                                              · exact hnewOk k hk h0
                                              · exact ⟨dw, sr, hdwGet, hsr, hsrDt, hanyOk h1⟩
                                          · tactic => exact ⟨rfl, hnewOk⟩
                                · refine wp_join_group (ts := [i64, i64])
                                    (fun (im', r', ()) m' => m' = ml4 ∧ r'.toNat ≤ prob.dts.size ∧
                                      prob.dts.size - r'.toNat < prob.dts.size - round.toNat ∧
                                      ∃ f', f' ≤ r'.toNat ∧
                                        ∀ d < prob.dts.size,
                                          ((im' >>> BitVec.ofNat 64 d) &&& 1#64) = 1#64 →
                                          ∃ dw sr, prob.dts[d]? = some dw ∧
                                            prob.sorts[dw.sortId.toNat]? = some sr ∧ sr.kind = .dt ∧
                                            sr.a.toNat ∈
                                              computeInhabitedDts declaredDts specs f' [])
                                    (fun _ (im', r', ()) m' ⟨hm', hr', hmeas, hinv'⟩ => by
                                      subst m'
                                      exact ih3 (im', r', ()) ml4 hmeas ⟨rfl, hr', hinv'⟩)
                                    (fun Jg hJg => ?_)
                                  refine wp_let_cmp_eq_var_split (fun _ => ?_) (fun _ => ?_)
                                  · exact hJg (inhabMask, nDecls, ()) ml4
                                      ⟨rfl, by omega, by omega, f, by omega, hinhabF⟩
                                  · refine wp_let_add_imm_step ?_
                                    exact hJg (newMask, round + 1#64, ()) ml4
                                      ⟨rfl, by bv_omega, by bv_omega, f + 1, by bv_omega, hnewOk⟩
                            · -- Loop 3 exit -> Loop 4 (`k < n_decls`)
                              exact wp_dt_decls_check_mask_loop hndLe hndEq
                                (fun d hd hbit => by
                                  obtain ⟨dw, sr, hdw, hsr, hsrDt, hin⟩ := hinhabF d hd hbit
                                  exact ⟨dw, sr, hdw, hsr, hsrDt,
                                    computeInhabitedDts_mono declaredDts specs (by omega) _ hin⟩)
                                hret0 (fun hprevK => hQ 1#64 (Or.inr rfl) fun _ =>
                                  dtDeclsWf_of_loops prob specs hspecs hspLen hspGet
                                    hprevSorts hprevDecls hprevK)

/-- `sc_validate_prob` satisfies the frozen `scValidateProbSpec`. -/
theorem sc_validate_prob_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hSorts : Γ.Has "sc_validate_sorts" scValidateSortsSpec)
    (hSyms : Γ.Has "sc_validate_syms" scValidateSymsSpec)
    (hNodes : Γ.Has "sc_validate_prob_nodes" scValidateProbNodesSpec)
    (hIds : Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec)
    (hDt : Γ.Has "sc_validate_dt" scValidateDtSpec)
    (hDtDecls : Γ.Has "sc_validate_dt_decls" scValidateDtDeclsSpec) :
    ∀ xs m Q X, scValidateProbSpec xs m Q X →
      Func.wp Γ sc_validate_prob_body xs m Q X := by
  rintro ⟨statePtr, probPtr, probLen, ⟨⟩⟩ mem Q X
    ⟨st, probBytes, R, hlenEq, _hptrFit, hm, hQ⟩
  unfold Func.wp sc_validate_prob_body
  have hret0 : Q (0, ()) mem :=
    hQ 0#64 st mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · ftactic =>
        have hlen64 : 64 ≤ probBytes.length := by bv_omega
        have hlen60 : probBytes.length < 2 ^ 60 := by bv_omega
        sym =>
          fcall hRd32
          fsteps_nogrp
          · tactic => exact hret0
          · fcall hRd32
            fsteps_nogrp
            · tactic => exact hret0
            · fcall hRd32
              fsteps_nogrp
              · tactic => exact hret0
              · fcall hRd32
                fsteps_nogrp
                · tactic => exact hret0
                · fcall hRd32
                  fsteps_nogrp
                  · tactic => exact hret0
                  · fcall hRd32
                    fsteps_nogrp
                    · tactic => exact hret0
                    · ftactic =>
                        have hmag : rd32Bs probBytes 0 = probMagic := by
                          apply u32_eq_of_bv64
                          have h1 : rd32Bv64 probBytes (0 : BitVec 64).toNat = 0x31435043 :=
                            by assumption
                          exact h1
                        have hver : rd32Bs probBytes 4 = formatVersion := by
                          apply u32_eq_of_bv64
                          have h1 : rd32Bv64 probBytes (4 : BitVec 64).toNat = 1 := by assumption
                          exact h1
                        have hres : rd32Bs probBytes 48 = 0 ∧ rd32Bs probBytes 52 = 0 ∧
                            rd32Bs probBytes 56 = 0 ∧ rd32Bs probBytes 60 = 0 := by
                          refine ⟨u32_eq_of_bv64 (by assumption), u32_eq_of_bv64 (by assumption),
                            u32_eq_of_bv64 (by assumption), u32_eq_of_bv64 (by assumption)⟩
                        sym =>
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · ftactic =>
                              let ph := probHdrFromBs probBytes
                              have hSortsLe : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hSymsLe : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hNodesLe : (rd32Bv64 probBytes (16 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hPoolLe : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hAssertsLe : (rd32Bv64 probBytes (28 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hLemmasLe : (rd32Bv64 probBytes (32 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hDtLe : (rd32Bv64 probBytes (36 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              generalize hg8 : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
                              generalize hg12 : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
                              generalize hg16 : rd32Bv64 probBytes (16 : BitVec 64).toNat = nNodesBv
                              generalize hg20 : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
                              generalize hg28 :
                                rd32Bv64 probBytes (28 : BitVec 64).toNat = nAssertsBv
                              generalize hg32 :
                                rd32Bv64 probBytes (32 : BitVec 64).toNat = nLemmasBv
                              generalize hg36 : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
                              generalize hg40 : rd32Bv64 probBytes (40 : BitVec 64).toNat = pBytesBv
                              have h8e : nSortsBv.toNat = (rd32Bs probBytes 8).toNat := by
                                rw [← hg8, rd32Bv64_toNat]; rfl
                              have h12e : nSymsBv.toNat = (rd32Bs probBytes 12).toNat := by
                                rw [← hg12, rd32Bv64_toNat]; rfl
                              have h16e : nNodesBv.toNat = (rd32Bs probBytes 16).toNat := by
                                rw [← hg16, rd32Bv64_toNat]; rfl
                              have h20e : nPoolBv.toNat = (rd32Bs probBytes 20).toNat := by
                                rw [← hg20, rd32Bv64_toNat]; rfl
                              have h28e : nAssertsBv.toNat = (rd32Bs probBytes 28).toNat := by
                                rw [← hg28, rd32Bv64_toNat]; rfl
                              have h32e : nLemmasBv.toNat = (rd32Bs probBytes 32).toNat := by
                                rw [← hg32, rd32Bv64_toNat]; rfl
                              have h36e : nDtBv.toNat = (rd32Bs probBytes 36).toNat := by
                                rw [← hg36, rd32Bv64_toNat]; rfl
                              have h40e : pBytesBv.toNat = (rd32Bs probBytes 40).toNat := by
                                rw [← hg40, rd32Bv64_toNat]; rfl
                              rw [hg8] at hSortsLe; rw [hg12] at hSymsLe; rw [hg16] at hNodesLe
                              rw [hg20] at hPoolLe; rw [hg28] at hAssertsLe
                              rw [hg32] at hLemmasLe; rw [hg36] at hDtLe
                              clear hg8 hg12 hg16 hg20 hg28 hg32 hg36 hg40
                              sym =>
                                fcall hProbSec
                                fsteps_nogrp
                                · tactic => exact hret0
                                · tactic => exact hret0
                                · ftactic =>
                                    have htotMod : (BitVec.ofNat 64
                                        (probSecOff ph.layout (8 : BitVec 64).toNat)).toNat =
                                        ph.layout.totalBytes := by
                                      change (BitVec.ofNat 64 ph.layout.totalBytes).toNat = _
                                      have hle : ph.layout.totalBytes < 2 ^ 64 :=
                                        probLayout_totalBytes_lt ph
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle]
                                    have hlenTot : probBytes.length = ph.layout.totalBytes := by
                                      have h1 : probLen = BitVec.ofNat 64
                                          (probSecOff ph.layout (8 : BitVec 64).toNat) :=
                                        by assumption
                                      have h2 := congrArg BitVec.toNat h1
                                      rw [hlenEq, htotMod] at h2; exact h2
                                    have hpbTot : (rd32Bs probBytes 40).toNat =
                                        ph.layout.totalBytes := by
                                      have h1 : pBytesBv = BitVec.ofNat 64
                                          (probSecOff ph.layout (8 : BitVec 64).toNat) :=
                                        by assumption
                                      have h2 := congrArg BitVec.toNat h1
                                      rw [h40e, htotMod] at h2; exact h2
                                    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ :=
                                      probLayout_bounds ph
                                    sym =>
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      ftactic =>
                                        have hso : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (0 : BitVec 64).toNat)).toNat = ph.layout.sortOff := by
                                          change (BitVec.ofNat 64 ph.layout.sortOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hsy : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (1 : BitVec 64).toNat)).toNat = ph.layout.symOff := by
                                          change (BitVec.ofNat 64 ph.layout.symOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hno : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (2 : BitVec 64).toNat)).toNat = ph.layout.nodeOff := by
                                          change (BitVec.ofNat 64 ph.layout.nodeOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hpo : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (3 : BitVec 64).toNat)).toNat = ph.layout.poolOff := by
                                          change (BitVec.ofNat 64 ph.layout.poolOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have haso : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (5 : BitVec 64).toNat)).toNat =
                                            ph.layout.assertOff := by
                                          change (BitVec.ofNat 64 ph.layout.assertOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hleo : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (6 : BitVec 64).toNat)).toNat = ph.layout.lemmaOff := by
                                          change (BitVec.ofNat 64 ph.layout.lemmaOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hdto : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (7 : BitVec 64).toNat)).toNat = ph.layout.dtOff := by
                                          change (BitVec.ofNat 64 ph.layout.dtOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        generalize gs0 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (0 : BitVec 64).toNat) = sortOff
                                        generalize gs1 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (1 : BitVec 64).toNat) = symOff
                                        generalize gs2 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (2 : BitVec 64).toNat) = nodeOff
                                        generalize gs3 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (3 : BitVec 64).toNat) = poolOff
                                        generalize gs5 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (5 : BitVec 64).toNat) = assertOff
                                        generalize gs6 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (6 : BitVec 64).toNat) = lemmaOff
                                        generalize gs7 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (7 : BitVec 64).toNat) = dtOff
                                        rw [gs0] at hso; rw [gs1] at hsy; rw [gs2] at hno
                                        rw [gs3] at hpo; rw [gs5] at haso; rw [gs6] at hleo
                                        rw [gs7] at hdto
                                        clear gs0 gs1 gs2 gs3 gs5 gs6 gs7
                                        have hph8 : ph.nSorts.toNat = nSortsBv.toNat := h8e.symm
                                        have hph12 : ph.nSyms.toNat = nSymsBv.toNat := h12e.symm
                                        have hph16 : ph.nNodes.toNat = nNodesBv.toNat := h16e.symm
                                        have hph20 : ph.nPool.toNat = nPoolBv.toNat := h20e.symm
                                        have hph28 : ph.nAsserts.toNat = nAssertsBv.toNat :=
                                          h28e.symm
                                        have hph32 : ph.nLemmas.toNat = nLemmasBv.toNat := h32e.symm
                                        have hph36 : ph.nDt.toNat = nDtBv.toNat := h36e.symm
                                        have hdtDec := decodeU32Array?_of_le probBytes
                                          dtOff.toNat nDtBv.toNat (by omega)
                                        sym =>
                                          fcall hSorts
                                          rename_i rcSo hSo01 hSoOk
                                          fsteps_nogrp
                                          · tactic => exact hret0
                                          · fcall hSyms
                                            rename_i rcSy hSy01 hSyOk
                                            fsteps_nogrp
                                            · tactic => exact hret0
                                            · fcall hNodes
                                              rename_i rcNo hNo01 hNoOk
                                              fsteps_nogrp
                                              · tactic => exact hret0
                                              · fcall hIds
                                                rename_i rcAs hAs01 hAsOk
                                                fsteps_nogrp
                                                · tactic => exact hret0
                                                · fcall hIds
                                                  rename_i rcLe hLe01 hLeOk
                                                  fsteps_nogrp
                                                  · tactic => exact hret0
                                                  · fcall hDt
                                                    rename_i rcDt hDt01 hDtOk
                                                    fsteps_nogrp
                                                    · tactic => exact hret0
                                                    · ftactic =>
                                                        have hSo1 : rcSo = 1#64 := by
                                                          rcases hSo01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hSy1 : rcSy = 1#64 := by
                                                          rcases hSy01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hNo1 : rcNo = 1#64 := by
                                                          rcases hNo01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hAs1 : rcAs = 1#64 := by
                                                          rcases hAs01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hLe1 : rcLe = 1#64 := by
                                                          rcases hLe01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hDt1 : rcDt = 1#64 := by
                                                          rcases hDt01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hSortsOk := hSoOk hSo1
                                                        have hSymsOk := hSyOk hSy1
                                                        have hNodesOk := hNoOk hNo1
                                                        have hAssertsOk := hAsOk hAs1
                                                        have hLemmasOk := hLeOk hLe1
                                                        obtain ⟨dts, hdts⟩ := hDtOk hDt1
                                                        have hdtVal : DtValidFrom
                                                            (((List.range
                                                              (rd32Bs probBytes 36).toNat).map
                                                              (fun i => rd32Bs probBytes
                                                                (ph.layout.dtOff + 4 * i))).toArray)
                                                            (rd32Bs probBytes 36).toNat 0 := by
                                                          have hvf :=
                                                            dtValidFrom_of_decodeDtTable? hdts
                                                          simpa [hdto, h36e] using hvf
                                                        obtain ⟨prob, hprobDec, hdagWf, hassertsWf,
                                                            hlemmasWf, hprobSz⟩ :=
                                                          decodeProbBytes?_of_checks hlen64 hmag
                                                            hver hres hpbTot hlenTot
                                                            (fun i hi => by
                                                              have h := hSortsOk i (by omega)
                                                              simpa [hso] using h)
                                                            (fun i hi => by
                                                              have h := (hSymsOk i (by omega)).1
                                                              rw [hsy] at h
                                                              rwa [UInt32.toNat_toUInt8])
                                                            (by
                                                              simpa [hno, hpo, h8e, h16e, h20e]
                                                                using hNodesOk)
                                                            (fun i hi => by
                                                              have h := hAssertsOk i (by omega)
                                                              simpa [haso, h16e] using h)
                                                            (fun i hi => by
                                                              have h := hLemmasOk i (by omega)
                                                              simpa [hleo, h16e] using h)
                                                            hdtVal
                                                        sym =>
                                                          fcall hDtDecls
                                                          rename_i rcDd hDd01 hDdOk
                                                          fsteps_nogrp
                                                          · tactic => exact hret0
                                                          · ftactic =>
                                                              have hDd1 : rcDd = 1#64 := by
                                                                rcases hDd01 with rfl | rfl
                                                                · exact absurd rfl (by assumption)
                                                                · rfl
                                                              have hdtWf := hDdOk hDd1
                                                              have hprobWf : ProbDagWf prob :=
                                                                ⟨hdagWf, hassertsWf, hlemmasWf,
                                                                  hdtWf⟩
                                                              rw [SundanceStateAt_eq_array64,
                                                                array64_eq_array] at hm
                                                              dsimp only
                                                                [SundanceStateView.toWords64] at hm
                                                              sym =>
                                                                fsteps
                                                                tactic =>
                                                                  let st' : SundanceStateView :=
                                                                    { st with
                                                                      probPtr := probPtr
                                                                      probLen := probLen
                                                                      nProbNodes := nNodesBv }
                                                                  refine hQ 1#64 st' _ (Or.inr rfl)
                                                                    ?_ (fun _ => ⟨prob, hprobDec,
                                                                      hprobWf, rfl, rfl, by
                                                                        change
                                                                          nNodesBv.toNat =
                                                                            prob.nodes.size
                                                                        omega⟩)
                                                                  rw [SundanceStateAt_eq_array64]
                                                                  dsimp only
                                                                    [SundanceStateView.toWords64,
                                                                     st']
                                                                  framecalc

/-- `sc_validate_cert` satisfies the frozen `scValidateCertSpec`. -/
theorem sc_validate_cert_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hSorts : Γ.Has "sc_validate_sorts" scValidateSortsSpec)
    (hSyms : Γ.Has "sc_validate_syms" scValidateSymsSpec)
    (hExtClosed : Γ.Has "sc_validate_prob_ext_closed" scValidateProbExtClosedSpec)
    (hCNodes : Γ.Has "sc_validate_cert_nodes" scValidateCertNodesSpec)
    (hSteps : Γ.Has "sc_validate_steps" scValidateStepsSpec) :
    ∀ xs m Q X, scValidateCertSpec xs m Q X →
      Func.wp Γ sc_validate_cert_body xs m Q X := by
  rintro ⟨statePtr, certPtr, certLen, ⟨⟩⟩ mem Q X
    ⟨st, prob, probBytes, certBytes, R, hprob, hprobWf, hlenEq, _hptrFit, hm, hQ⟩
  unfold Func.wp sc_validate_cert_body
  have hret0 : Q (0, ()) mem :=
    hQ 0#64 st mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hpE := decodeProbBytes?_elim hprob
  have hp64 : 64 ≤ probBytes.length := hpE.2.2.2.1
  have hp60 : probBytes.length < 2 ^ 60 := by
    have hlt : prob.hdr.probBytes.toNat < 2 ^ 32 := UInt32.toNat_lt_size prob.hdr.probBytes
    have heq := hpE.2.1; omega
  have hphEq : probHdrFromBs probBytes = prob.hdr := probHdrFromBs_eq_of_decode hprob
  sym =>
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · ftactic =>
        have hc64 : 64 ≤ certBytes.length := by bv_omega
        have hc60 : certBytes.length < 2 ^ 60 := by bv_omega
        sym =>
          fcall hRd32
          fsteps_nogrp
          · tactic => exact hret0
          · fcall hRd32
            fsteps_nogrp
            · tactic => exact hret0
            · fcall hRd32
              fsteps_nogrp
              · tactic => exact hret0
              · fcall hRd32
                fsteps_nogrp
                · tactic => exact hret0
                · fcall hRd32
                  fsteps_nogrp
                  · tactic => exact hret0
                  · fcall hRd32
                    fsteps_nogrp
                    · tactic => exact hret0
                    · ftactic =>
                        have hmag : rd32Bs certBytes 0 = certMagic :=
                          u32_eq_of_bv64 (by assumption)
                        have hver : rd32Bs certBytes 4 = formatVersion :=
                          u32_eq_of_bv64 (by assumption)
                        have hres : rd32Bs certBytes 48 = 0 ∧ rd32Bs certBytes 52 = 0 ∧
                            rd32Bs certBytes 56 = 0 ∧ rd32Bs certBytes 60 = 0 :=
                          ⟨u32_eq_of_bv64 (by assumption), u32_eq_of_bv64 (by assumption),
                           u32_eq_of_bv64 (by assumption), u32_eq_of_bv64 (by assumption)⟩
                        sym =>
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · ftactic =>
                              let ch := certHdrFromBs certBytes
                              have hSxLe : (rd32Bv64 certBytes (8 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hYmxLe : (rd32Bv64 certBytes (12 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hNxLe : (rd32Bv64 certBytes (16 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hPxLe : (rd32Bv64 certBytes (20 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hLxLe : (rd32Bv64 certBytes (24 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hStepsLe : (rd32Bv64 certBytes (28 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hSwLe : (rd32Bv64 certBytes (32 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              generalize hg8 : rd32Bv64 certBytes (8 : BitVec 64).toNat = nSxBv
                              generalize hg12 : rd32Bv64 certBytes (12 : BitVec 64).toNat = nYmxBv
                              generalize hg16 : rd32Bv64 certBytes (16 : BitVec 64).toNat = nNxBv
                              generalize hg20 : rd32Bv64 certBytes (20 : BitVec 64).toNat = nPxBv
                              generalize hg24 : rd32Bv64 certBytes (24 : BitVec 64).toNat = nLxBv
                              generalize hg28 : rd32Bv64 certBytes (28 : BitVec 64).toNat = nStepsBv
                              generalize hg32 : rd32Bv64 certBytes (32 : BitVec 64).toNat = swBv
                              generalize hg36 : rd32Bv64 certBytes (36 : BitVec 64).toNat = mdBv
                              have h8e : nSxBv.toNat = (rd32Bs certBytes 8).toNat := by
                                rw [← hg8, rd32Bv64_toNat]; rfl
                              have h12e : nYmxBv.toNat = (rd32Bs certBytes 12).toNat := by
                                rw [← hg12, rd32Bv64_toNat]; rfl
                              have h16e : nNxBv.toNat = (rd32Bs certBytes 16).toNat := by
                                rw [← hg16, rd32Bv64_toNat]; rfl
                              have h20e : nPxBv.toNat = (rd32Bs certBytes 20).toNat := by
                                rw [← hg20, rd32Bv64_toNat]; rfl
                              have h24e : nLxBv.toNat = (rd32Bs certBytes 24).toNat := by
                                rw [← hg24, rd32Bv64_toNat]; rfl
                              have h28e : nStepsBv.toNat = (rd32Bs certBytes 28).toNat := by
                                rw [← hg28, rd32Bv64_toNat]; rfl
                              have h32e : swBv.toNat = (rd32Bs certBytes 32).toNat := by
                                rw [← hg32, rd32Bv64_toNat]; rfl
                              rw [hg8] at hSxLe; rw [hg12] at hYmxLe; rw [hg16] at hNxLe
                              rw [hg20] at hPxLe; rw [hg24] at hLxLe
                              rw [hg28] at hStepsLe; rw [hg32] at hSwLe
                              clear hg8 hg12 hg16 hg20 hg24 hg28 hg32 hg36
                              sym =>
                                fcall hCertSec
                                fsteps_nogrp
                                · tactic => exact hret0
                                · ftactic =>
                                    have htotMod : (BitVec.ofNat 64
                                        (certSecOff ch.layout (7 : BitVec 64).toNat)).toNat =
                                        ch.layout.totalBytes := by
                                      change (BitVec.ofNat 64 ch.layout.totalBytes).toNat = _
                                      have hle : ch.layout.totalBytes < 2 ^ 64 :=
                                        certLayout_totalBytes_lt ch
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle]
                                    have hlenTot : certBytes.length = ch.layout.totalBytes := by
                                      have h1 : certLen = BitVec.ofNat 64
                                          (certSecOff ch.layout (7 : BitVec 64).toNat) :=
                                        by assumption
                                      have h2 := congrArg BitVec.toNat h1
                                      rw [hlenEq, htotMod] at h2; exact h2
                                    obtain ⟨cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7⟩ :=
                                      certLayout_bounds ch
                                    have hm0 : (cell64 statePtr st.probPtr ⋆
                                        array64 (statePtr + 8) st.toWords64.tail ⋆
                                        bytes st.probPtr probBytes ⋆ bytes certPtr certBytes ⋆
                                        R) mem := by
                                      rw [SundanceStateAt_eq_array64,
                                        show st.toWords64 = st.probPtr :: st.toWords64.tail from
                                          rfl,
                                        array64_cons] at hm
                                      framecalc using hm
                                    clear hm
                                    sym =>
                                      fsteps_nogrp
                                      fcall hRd32
                                      fsteps_nogrp
                                      fcall hRd32
                                      fsteps_nogrp
                                      fcall hRd32
                                      fsteps_nogrp
                                      fcall hRd32
                                      fsteps_nogrp
                                      · tactic => exact hret0
                                      · tactic => exact hret0
                                      · tactic => exact hret0
                                      · tactic => exact hret0
                                      · ftactic =>
                                          have hpsLe : (rd32Bv64 probBytes
                                              (8 : BitVec 64).toNat).toNat ≤ 0x4000000 := by
                                            bv_omega
                                          have hpnLe : (rd32Bv64 probBytes
                                              (16 : BitVec 64).toNat).toNat ≤ 0x4000000 := by
                                            bv_omega
                                          have hppLe : (rd32Bv64 probBytes
                                              (20 : BitVec 64).toNat).toNat ≤ 0x4000000 := by
                                            bv_omega
                                          have hplLe : (rd32Bv64 probBytes
                                              (24 : BitVec 64).toNat).toNat ≤ 0x4000000 := by
                                            bv_omega
                                          generalize gp8 : rd32Bv64 probBytes
                                            (8 : BitVec 64).toNat = nPsortsBv
                                          generalize gp16 : rd32Bv64 probBytes
                                            (16 : BitVec 64).toNat = nPnodesBv
                                          generalize gp20 : rd32Bv64 probBytes
                                            (20 : BitVec 64).toNat = nPpoolBv
                                          generalize gp24 : rd32Bv64 probBytes
                                            (24 : BitVec 64).toNat = nPlitBv
                                          have hp8e : nPsortsBv.toNat = prob.sorts.size := by
                                            rw [← gp8, rd32Bv64_toNat,
                                              show (8 : BitVec 64).toNat = 8 from rfl,
                                              hpE.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                          have hp16e : nPnodesBv.toNat = prob.nodes.size := by
                                            rw [← gp16, rd32Bv64_toNat,
                                              show (16 : BitVec 64).toNat = 16 from rfl,
                                              hpE.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                          have hp20e : nPpoolBv.toNat = prob.pool.size := by
                                            rw [← gp20, rd32Bv64_toNat,
                                              show (20 : BitVec 64).toNat = 20 from rfl,
                                              hpE.2.2.2.2.2.2.2.1,
                                              hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                          have hp24e : nPlitBv.toNat = prob.lits.size := by
                                            rw [← gp24, rd32Bv64_toNat,
                                              show (24 : BitVec 64).toNat = 24 from rfl,
                                              hpE.2.2.2.2.2.2.2.2.1,
                                              hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                          rw [gp8] at hpsLe; rw [gp16] at hpnLe
                                          rw [gp20] at hppLe; rw [gp24] at hplLe
                                          clear gp8 gp16 gp20 gp24
                                          sym =>
                                            fcall hCertSec
                                            fsteps_nogrp
                                            fcall hCertSec
                                            fsteps_nogrp
                                            fcall hCertSec
                                            fsteps_nogrp
                                            ftactic =>
                                              have hsxo : (BitVec.ofNat 64 (certSecOff ch.layout
                                                  (0 : BitVec 64).toNat)).toNat =
                                                  ch.layout.sortXOff := by
                                                change
                                                  (BitVec.ofNat 64 ch.layout.sortXOff).toNat = _
                                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                              have hymxo : (BitVec.ofNat 64 (certSecOff ch.layout
                                                  (1 : BitVec 64).toNat)).toNat =
                                                  ch.layout.symXOff := by
                                                change (BitVec.ofNat 64 ch.layout.symXOff).toNat = _
                                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                              have hsto : (BitVec.ofNat 64 (certSecOff ch.layout
                                                  (5 : BitVec 64).toNat)).toNat =
                                                  ch.layout.stepOff := by
                                                change (BitVec.ofNat 64 ch.layout.stepOff).toNat = _
                                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                              generalize gc0 : BitVec.ofNat 64 (certSecOff ch.layout
                                                (0 : BitVec 64).toNat) = sxOff
                                              generalize gc1 : BitVec.ofNat 64 (certSecOff ch.layout
                                                (1 : BitVec 64).toNat) = ymxOff
                                              generalize gc5 : BitVec.ofNat 64 (certSecOff ch.layout
                                                (5 : BitVec 64).toNat) = stepOff
                                              rw [gc0] at hsxo; rw [gc1] at hymxo; rw [gc5] at hsto
                                              clear gc0 gc1 gc5
                                              have hch8 : ch.nSortsX.toNat = nSxBv.toNat :=
                                                h8e.symm
                                              have hch12 : ch.nSymsX.toNat = nYmxBv.toNat :=
                                                h12e.symm
                                              have hch16 : ch.nNodesX.toNat = nNxBv.toNat :=
                                                h16e.symm
                                              have hch20 : ch.nPoolX.toNat = nPxBv.toNat :=
                                                h20e.symm
                                              have hch24 : ch.nLitX.toNat = nLxBv.toNat :=
                                                h24e.symm
                                              have hch32 : ch.stepWords.toNat = swBv.toNat :=
                                                h32e.symm
                                              sym =>
                                                fcall hSorts
                                                rename_i rcSx hSx01 hSxOk
                                                fsteps_nogrp
                                                · tactic => exact hret0
                                                · fcall hSyms
                                                  rename_i rcYm hYm01 hYmOk
                                                  fsteps_nogrp
                                                  · tactic => exact hret0
                                                  · ftactic =>
                                                      have hSx1 : rcSx = 1#64 := by
                                                        rcases hSx01 with rfl | rfl
                                                        · exact absurd rfl (by assumption)
                                                        · rfl
                                                      have hYm1 : rcYm = 1#64 := by
                                                        rcases hYm01 with rfl | rfl
                                                        · exact absurd rfl (by assumption)
                                                        · rfl
                                                      have hSortsXOk := hSxOk hSx1
                                                      have hSymsXOk := hYmOk hYm1
                                                      refine wp_join_grp_mem
                                                        (fun _ =>
                                                          (0 < (rd32Bs certBytes 8).toNat ∨
                                                           0 < (rd32Bs certBytes 12).toNat ∨
                                                           0 < (rd32Bs certBytes 16).toNat ∨
                                                           0 < (rd32Bs certBytes 20).toNat ∨
                                                           0 < (rd32Bs certBytes 24).toNat) →
                                                          ProbExtClosed prob)
                                                        (fun _ hextClosed => ?_)
                                                        (fun Jp hJp => ?_)
                                                      · have hstepDec := decodeU32Array?_of_le
                                                          certBytes stepOff.toNat swBv.toNat
                                                          (by omega)
                                                        sym =>
                                                          fsteps_nogrp
                                                          fcall hCNodes
                                                          rename_i rcCn hCn01 hCnOk
                                                          fsteps_nogrp
                                                          · tactic => exact hret0
                                                          · fcall hSteps
                                                            rename_i rcSt hSt01 hStOk
                                                            fsteps_nogrp
                                                            · tactic => exact hret0
                                                            · ftactic =>
                                                                have hCn1 : rcCn = 1#64 := by
                                                                  rcases hCn01 with rfl | rfl
                                                                  · exact absurd rfl (by assumption)
                                                                  · rfl
                                                                have hSt1 : rcSt = 1#64 := by
                                                                  rcases hSt01 with rfl | rfl
                                                                  · exact absurd rfl (by assumption)
                                                                  · rfl
                                                                have hCNodesOk := hCnOk hCn1
                                                                have hStepsOk := hStOk hSt1
                                                                have htotS :
                                                                    (nPsortsBv + nSxBv).toNat =
                                                                    prob.sorts.size +
                                                                      (rd32Bs certBytes 8).toNat :=
                                                                  by bv_omega
                                                                have htotN :
                                                                    (nPnodesBv + nNxBv).toNat =
                                                                    prob.nodes.size +
                                                                      (rd32Bs certBytes 16).toNat :=
                                                                  by bv_omega
                                                                obtain ⟨cert, hcertDec, hcertWf,
                                                                    hcertLift, hcertSz⟩ :=
                                                                  decodeCertBytes?_of_checks hprob
                                                                    hprobWf hc64 hmag hver hres
                                                                    hlenTot (by omega) (by omega)
                                                                    (fun i hi => by
                                                                      have h :=
                                                                        hSortsXOk i (by omega)
                                                                      simpa [hsxo, hp8e] using h)
                                                                    (fun i hi => by
                                                                      have h :=
                                                                        hSymsXOk i (by omega)
                                                                      rw [hymxo, h20e] at h
                                                                      exact ⟨by
                                                                        rw [UInt32.toNat_toUInt8]
                                                                        exact h.1, h.2⟩)
                                                                    hextClosed
                                                                    (by
                                                                      rw [hp16e, htotS] at hCNodesOk
                                                                      exact hCNodesOk)
                                                                    (by simpa [hsto, h32e, h28e,
                                                                      htotN] using hStepsOk)
                                                                dsimp only
                                                                  [SundanceStateView.toWords64,
                                                                   List.tail] at hm0
                                                                sym =>
                                                                  fsteps
                                                                  tactic =>
                                                                    let st' : SundanceStateView :=
                                                                      { st with
                                                                        certPtr := certPtr
                                                                        certLen := certLen
                                                                        nCertNodes := nNxBv
                                                                        nSteps := nStepsBv
                                                                        maxDepth := mdBv }
                                                                    refine hQ 1#64 st' _
                                                                      (Or.inr rfl)
                                                                      ?_ (fun _ => ⟨cert, hcertDec,
                                                                        hcertWf, hcertLift, rfl,
                                                                        rfl, by
                                                                          change nStepsBv.toNat =
                                                                            cert.steps.size
                                                                          omega⟩)
                                                                    rw [SundanceStateAt_eq_array64]
                                                                    dsimp only
                                                                      [SundanceStateView.toWords64,
                                                                       st']
                                                                    framecalc
                                                      · refine wp_join_grp_mem (fun _ => True)
                                                          (fun _ _ => by
                                                            sym =>
                                                              fcall hExtClosed
                                                              rename_i rcEc hEc01 hEcOk
                                                              fsteps_nogrp
                                                              · tactic => exact hret0
                                                              · tactic =>
                                                                  intro _
                                                                  have hEc1 : rcEc = 1#64 := by
                                                                    rcases hEc01 with rfl | rfl
                                                                    · exact absurd rfl
                                                                        (by assumption)
                                                                    · rfl
                                                                  exact hEcOk hEc1)
                                                          (fun Jb hJb => ?_)
                                                        clear hSortsXOk hSymsXOk hSorts hSyms
                                                          hCNodes hSteps hRd32 hCertSec hExtClosed
                                                          hSx01 hSxOk hYm01 hYmOk hSx1 hYm1
                                                          hprobWf hmag hver hres hlenTot hm0 hQ
                                                          hret0 cb0 cb1 cb2 cb3 cb4 cb5 cb6 cb7
                                                          hsxo hymxo hsto hch8 hch12 hch16 hch20
                                                          hch24 hch32 hpsLe hpnLe hppLe hplLe hp8e
                                                          hp16e hp20e hp24e h28e h32e hStepsLe
                                                          hSwLe hSxLe hYmxLe hNxLe hPxLe hLxLe hpE
                                                          hp64 hp60 hc64 hc60 hphEq
                                                        refine wp_let_cmp_ugt_imm_split
                                                          (fun _ => hJb () trivial) fun h0 =>
                                                          wp_let_cmp_ugt_imm_split
                                                            (fun _ => hJb () trivial) fun h1 =>
                                                          wp_let_cmp_ugt_imm_split
                                                            (fun _ => hJb () trivial) fun h2 =>
                                                          wp_let_cmp_ugt_imm_split
                                                            (fun _ => hJb () trivial) fun h3 =>
                                                          wp_let_cmp_ugt_imm_split
                                                            (fun _ => hJb () trivial) fun h4 =>
                                                          hJp () (fun hpos => by bv_omega)

/-- Segment certificate for all `36` functions in `Sundance/Check/Validate.lean`. -/
theorem validate_tableImpl (Γ : Env) (hSat : Γ.Sat validateSpecs) :
    TableImpl Γ Validate.fns validateSpecs := by
  have hAlign8 := has_sc_align8 hSat
  have hRd32 := has_sc_rd32 hSat
  have hRd64 := has_sc_rd64 hSat
  have hNodeOp := has_sc_is_valid_node_op hSat
  have hStepOp := has_sc_is_valid_step_op hSat
  have hProbSec := has_sc_prob_section_off hSat
  have hCertSec := has_sc_cert_section_off hSat
  have hSorts := has_sc_validate_sorts hSat
  have hSyms := has_sc_validate_syms hSat
  have hIds := has_sc_validate_ids_lt hSat
  have hPNodes := has_sc_validate_prob_nodes hSat
  have hDt := has_sc_validate_dt hSat
  have hHas := has_sc_dt_has_dtid hSat
  have hSymCnt := has_sc_dt_sym_count hSat
  have hValCtor := has_sc_dt_validate_ctor hSat
  have hSortInhab := has_sc_dt_sort_inhab hSat
  have hCtorInhab := has_sc_dt_ctor_inhab hSat
  have hDtDecls := has_sc_validate_dt_decls hSat
  have hExtClosed := has_sc_validate_prob_ext_closed hSat
  have hCNodes := has_sc_validate_cert_nodes hSat
  have hSteps := has_sc_validate_steps hSat
  have hLit := has_sc_check_lit_typed hSat
  have hNatLit := has_sc_read_nat_lit hSat
  have hPoolK := has_sc_check_pool_kinds_eq hSat
  have hPoolS := has_sc_check_pool_sorts_eq hSat
  have hPoolBv := has_sc_check_pool_bv_concat hSat
  have hBinder := has_sc_check_binder_pool hSat
  have hDtSym := has_sc_check_dt_tester_sym hSat
  have hInl1 := has_sc_check_inline1_typed hSat
  have hInl2 := has_sc_check_inline2_typed hSat
  have hPool := has_sc_check_pooled_typed hSat
  have hOne := has_sc_check_node_typed_one hSat
  dsimp only [TableImpl, Validate.fns, validateSpecs]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, sc_align8_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_rd32_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_rd64_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_is_valid_node_op_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_is_valid_step_op_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_prob_section_off_wp Γ hAlign8 hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_cert_section_off_wp Γ hAlign8 hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_find_step_off_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_sorts_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_syms_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_ids_lt_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_prob_nodes_wp Γ hRd32 hNodeOp hIds⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_dt_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_dt_has_dtid_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_dt_sym_count_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_dt_validate_ctor_wp Γ hRd32 hProbSec hSymCnt⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_dt_sort_inhab_wp Γ hRd32 hHas⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_dt_ctor_inhab_wp Γ hRd32 hProbSec hSortInhab⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_dt_decls_wp Γ hRd32 hProbSec hHas hValCtor hCtorInhab⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_prob_ext_closed_wp Γ hRd32 hProbSec hIds⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_cert_nodes_wp Γ hRd32 hNodeOp hCertSec hIds⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_steps_wp Γ hRd32 hStepOp hIds⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_lit_typed_wp Γ hRd32 hRd64 hProbSec⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_read_nat_lit_wp Γ hRd32 hRd64⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_pool_kinds_eq_wp Γ hRd32 hProbSec⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_pool_sorts_eq_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_pool_bv_concat_wp Γ hRd32 hProbSec⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_binder_pool_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_dt_tester_sym_wp Γ hRd32 hIds⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_inline1_typed_wp Γ hRd32 hDtSym⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_inline2_typed_wp Γ hRd32 hProbSec hNatLit⟩,
     ⟨⟨rfl, rfl, rfl⟩,
      sc_check_pooled_typed_wp Γ hRd32 hProbSec hBinder hNatLit hPoolK hPoolS hPoolBv⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_node_typed_one_wp Γ hRd32 hLit hInl1 hInl2 hPool⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_prob_typed_wp Γ hRd32 hProbSec hOne⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_prob_wp Γ hRd32 hProbSec hSorts hSyms hPNodes hIds hDt hDtDecls⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_cert_wp Γ hRd32 hCertSec hSorts hSyms hExtClosed hCNodes hSteps⟩,
     trivial⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
