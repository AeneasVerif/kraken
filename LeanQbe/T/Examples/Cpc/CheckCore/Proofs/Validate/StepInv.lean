/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.Dag.Typing
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve

/-!
# Pure `RawStepLoopInv`, Fact/Scope Array, & Step-Header Invariant Bridges (`StepInv`)

Pure algebraic lemmas (`<= std3`) shared by `OneStep.lean` and `Steps.lean`:
1. `decodeRawFacts`, `decodeRawScopes`, `clearPoppedFacts`, and `cpcWork_unfocus3_mem`.
2. Step-header field projections, `StepOp` non-control reduction, `PROB` `assert`/`lemma`
   and `CERT` `step_base` 64-bit pointer offset equations, and `u32` array address lemmas.
3. Pure `RawStepLoopInv` transition theorems for `factOnly`, `PUSH`, and `POP` steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. `decodeRawFacts`, `decodeRawScopes`, `clearPoppedFacts`, & `StateLens` Unfocus -/

private theorem list_getD_of_lt {α : Type _} (xs : List α) {i : Nat} (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

public theorem decodeRawFacts_zero (fw : List (BitVec 32)) :
    decodeRawFacts fw 0 = #[] := by
  apply Array.ext (by rw [decodeRawFacts, Array.size_ofFn]; rfl)
  intro i h1 _; exact absurd h1 (Nat.not_lt_zero _)

public theorem decodeRawFacts_getElem? (fw : List (BitVec 32)) (k pf : Nat) (hpf : pf < k) :
    (decodeRawFacts fw k)[pf]? =
      some (if fw.getD pf 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then none
            else some (UInt32.ofBitVec (fw.getD pf 0xFFFFFFFF#32))) := by
  have hsz : pf < (decodeRawFacts fw k).size := by rw [decodeRawFacts, Array.size_ofFn]; exact hpf
  rw [Array.getElem?_eq_getElem hsz]
  simp only [decodeRawFacts, Array.getElem_ofFn]

public theorem decodeRawFacts_push {fw : List (BitVec 32)} {k : Nat} {concl : BitVec 32}
    (hk : k < fw.length) (hconcl : concl ≠ 0xFFFFFFFF#32) :
    decodeRawFacts (fw.set k concl) (k + 1) =
      (decodeRawFacts fw k).push (some (UInt32.ofBitVec concl)) := by
  have hsz : (decodeRawFacts fw k).size = k := Array.size_ofFn
  apply Array.ext (by rw [Array.size_push, decodeRawFacts, Array.size_ofFn, hsz])
  intro i hi1 hi2
  rw [decodeRawFacts, Array.size_ofFn] at hi1
  rw [Array.getElem_push]
  by_cases hlt : i < k
  · rw [dite_eq_left (by rw [hsz]; exact hlt)]
    simp only [decodeRawFacts, Array.getElem_ofFn]
    rw [cpc_list_getD_set_ne fw concl 0xFFFFFFFF#32 (Nat.ne_of_gt hlt)]
  · rw [dite_eq_right (by rw [hsz]; exact hlt)]
    have heq : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi1) (Nat.le_of_not_lt hlt)
    subst heq
    simp only [decodeRawFacts, Array.getElem_ofFn]
    rw [cpc_list_getD_set_self fw concl 0xFFFFFFFF#32 hk, ite_eq_right hconcl]

private theorem clearPoppedFacts_loop_spec (i : Nat) (cur : Array (Option TermId)) :
    (clearPoppedFacts.loop i cur).size = cur.size ∧
    ∀ k, k < cur.size →
      (clearPoppedFacts.loop i cur)[k]? =
        some (if i ≤ k then none else cur[k]!) := by
  by_cases hlt : i < cur.size
  · unfold clearPoppedFacts.loop
    rw [ite_eq_left hlt]
    have hsetEq : cur.set! i none = cur.set i none hlt := by
      rw [Array.set!, Array.setIfInBounds, dite_eq_left hlt]
    rw [hsetEq]
    have hszSet : (cur.set i none hlt).size = cur.size := Array.size_set hlt
    rcases clearPoppedFacts_loop_spec (i + 1) (cur.set i none hlt) with ⟨hsz, hget⟩
    refine ⟨hsz.trans hszSet, fun k hk => ?_⟩
    rw [hget k (hszSet.symm ▸ hk)]
    congr 1
    by_cases hki : k = i
    · rw [hki, ite_eq_right (Nat.not_succ_le_self i), ite_eq_left (Nat.le_refl i),
        getElem!_pos _ i (hszSet.symm ▸ hlt), Array.getElem_set_self]
    · by_cases hle : i ≤ k
      · rw [ite_eq_left (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm hki))), ite_eq_left hle]
      · have hnot1 : ¬ (i + 1 ≤ k) := fun h => hle (Nat.le_of_succ_le h)
        rw [ite_eq_right hnot1, ite_eq_right hle,
          getElem!_pos _ k (hszSet.symm ▸ hk), getElem!_pos cur k hk,
          Array.getElem_set_ne (pj := hk) (h := Ne.symm hki)]
  · unfold clearPoppedFacts.loop
    rw [ite_eq_right hlt]
    refine ⟨rfl, fun k hk => ?_⟩
    have hnot : ¬ (i ≤ k) := Nat.not_le.mpr (Nat.lt_of_lt_of_le hk (Nat.le_of_not_lt hlt))
    rw [Array.getElem?_eq_getElem hk, getElem!_pos cur k hk, ite_eq_right hnot]
termination_by cur.size - i

private theorem decodeRawFacts_clear_push {fw : List (BitVec 32)} {pushIdx k : Nat}
    {concl : BitVec 32} (_hpush : pushIdx ≤ k) (hk : k < fw.length)
    (hconcl : concl ≠ 0xFFFFFFFF#32) :
    decodeRawFacts ((clearFactsRange fw pushIdx k).set k concl) (k + 1) =
      (clearPoppedFacts (decodeRawFacts fw k) pushIdx).push (some (UInt32.ofBitVec concl)) := by
  have hcfLen : (clearFactsRange fw pushIdx k).length = fw.length := List.length_ofFn
  rw [decodeRawFacts_push (hcfLen.symm ▸ hk) hconcl]
  congr 1
  unfold clearPoppedFacts
  rcases clearPoppedFacts_loop_spec pushIdx (decodeRawFacts fw k) with ⟨hsz, hget⟩
  have hszK : (decodeRawFacts fw k).size = k := Array.size_ofFn
  apply Array.ext (by rw [hsz, hszK, decodeRawFacts, Array.size_ofFn])
  intro j hj1 hj2
  rw [decodeRawFacts, Array.size_ofFn] at hj1
  have hjK : j < (decodeRawFacts fw k).size := hszK.symm ▸ hj1
  have hopt := hget j hjK
  rw [Array.getElem?_eq_getElem hj2, getElem!_pos _ j hjK] at hopt
  rw [Option.some.inj hopt]
  simp only [decodeRawFacts, Array.getElem_ofFn]
  have hjFw : j < fw.length := Nat.lt_trans hj1 hk
  have hgdCf : (clearFactsRange fw pushIdx k).getD j 0xFFFFFFFF#32 =
      if pushIdx ≤ j then 0xFFFFFFFF#32 else fw[j] := by
    rw [list_getD_of_lt _ _ (hcfLen.symm ▸ hjFw)]
    simp only [clearFactsRange, List.getElem_ofFn]
    by_cases hle : pushIdx ≤ j
    · rw [ite_eq_left ⟨hle, hj1⟩, ite_eq_left hle]
    · rw [ite_eq_right (fun h => hle h.1), ite_eq_right hle]
  rw [hgdCf, list_getD_of_lt fw 0xFFFFFFFF#32 hjFw]
  by_cases hle : pushIdx ≤ j
  · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left rfl]
  · rw [ite_eq_right hle, ite_eq_right hle]

private theorem decodeRawScopes_length (sw : List (BitVec 32)) :
    ∀ d : Nat, (decodeRawScopes sw d).length = d
  | 0 => rfl
  | d + 1 => by dsimp only [decodeRawScopes]; rw [List.length_cons, decodeRawScopes_length sw d]

private theorem decodeRawScopes_succ (sw : List (BitVec 32)) (d : Nat) :
    decodeRawScopes sw (d + 1) =
      ((sw.getD (2 * d + 1) 0#32).toNat, UInt32.ofBitVec (sw.getD (2 * d) 0#32)) ::
        decodeRawScopes sw d := rfl

private theorem decodeRawScopes_set_above (sw : List (BitVec 32)) {idx : Nat} (v : BitVec 32) :
    ∀ d : Nat, 2 * d ≤ idx → decodeRawScopes (sw.set idx v) d = decodeRawScopes sw d
  | 0, _ => rfl
  | d + 1, hle => by
    have h2 : 2 * d + 2 ≤ idx := hle
    have hne1 : idx ≠ 2 * d + 1 := Nat.ne_of_gt (Nat.lt_of_succ_le h2)
    have hne0 : idx ≠ 2 * d :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) h2)
    rw [decodeRawScopes_succ, decodeRawScopes_succ,
      cpc_list_getD_set_ne sw v 0#32 hne1,
      cpc_list_getD_set_ne sw v 0#32 hne0,
      decodeRawScopes_set_above sw v d (Nat.le_trans (Nat.le_add_right _ 2) h2)]

public theorem decodeRawScopes_push {sw : List (BitVec 32)} {d : Nat}
    {concl stepIdx : BitVec 32} (hbnd : 2 * d + 1 < sw.length) :
    decodeRawScopes ((sw.set (2 * d) concl).set (2 * d + 1) stepIdx) (d + 1) =
      (stepIdx.toNat, UInt32.ofBitVec concl) :: decodeRawScopes sw d := by
  have hlen1 : (sw.set (2 * d) concl).length = sw.length := List.length_set
  rw [decodeRawScopes_succ,
    cpc_list_getD_set_self (sw.set (2 * d) concl) stepIdx 0#32 (hlen1.symm ▸ hbnd),
    cpc_list_getD_set_ne (sw.set (2 * d) concl) stepIdx 0#32 (Nat.succ_ne_self (2 * d)),
    cpc_list_getD_set_self sw concl 0#32 (Nat.lt_of_succ_lt hbnd),
    decodeRawScopes_set_above (sw.set (2 * d) concl) stepIdx d (Nat.le_succ _),
    decodeRawScopes_set_above sw concl d (Nat.le_refl _)]

public theorem decodeRawScopes_pop {sw : List (BitVec 32)} {topD : Nat}
    (hbnd : 2 * topD + 1 < sw.length) :
    decodeRawScopes sw (topD + 1) =
      ((sw[2 * topD + 1]'hbnd).toNat,
       UInt32.ofBitVec (sw[2 * topD]'(Nat.lt_of_succ_lt hbnd))) :: decodeRawScopes sw topD := by
  rw [decodeRawScopes_succ, list_getD_of_lt sw 0#32 hbnd,
    list_getD_of_lt sw 0#32 (Nat.lt_of_succ_lt hbnd)]

public theorem cpcWork_unfocus3_mem {workPtr : BitVec 64} {wl : WorkLayout} {remScr : Nat}
    {ws ws' : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (ha : Ws.AgreeOutside (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens
      [.state, .fact, .scope] ws ws')
    (hm : (bytes workPtr ws'.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws'.fact ⋆
       (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws'.scope ⋆
        (Ws.Rest (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens ws
          [.state, .fact, .scope] ⋆ F)))) m) :
    (CpcWork.At workPtr wl remScr ws' ⋆ F) m :=
  let L := (cpcWorkSchema workPtr wl remScr).toSetLens.toStateLens
  Ws.unfocus3_mem (L := L) (i := .state) (j := .fact) (k := .scope)
    (by dsimp only [L, cpcWorkSchema, Ws.Schema.toSetLens, SetLens.toStateLens]; decide)
    (by dsimp only [L, cpcWorkSchema, Ws.Schema.toSetLens, SetLens.toStateLens]; decide)
    (by dsimp only [L, cpcWorkSchema, Ws.Schema.toSetLens, SetLens.toStateLens]; decide)
    (by decide) (by decide) (by decide) ha hm

/-! ## 2. Step Header, Opcode, Offset, and Array-Address Helpers -/

public theorem rawCertTablesValid_node_sortId_lt {in0 cert : List UInt8}
    (hv : RawCertTablesValid in0 cert) {nid : Nat} (hnid : nid < rawNodeBound true in0 cert) :
    (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert := by
  unfold rawNodeBound at hnid
  unfold rawSortBound
  rw [ite_eq_left rfl] at hnid ⊢
  by_cases hlt : nid < (probHdrAt in0).toWire.nNodes.toNat
  · rw [rawNodeRec_cert_irrel hlt]
    have h1 := (hv.1.2.2.2.1 nid hlt).1
    dsimp only [rawSortBound] at h1
    rw [ite_eq_right Bool.false_ne_true, Nat.zero_add] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · have hge : (probHdrAt in0).toWire.nNodes.toNat ≤ nid := Nat.le_of_not_lt hlt
    have hk : nid - (probHdrAt in0).toWire.nNodes.toNat <
        (certHdrAt cert).toWire.nNodesX.toNat := Nat.sub_lt_left_of_lt_add hge hnid
    have h1 := (hv.2.2.2.2.2.2.2 (nid - (probHdrAt in0).toWire.nNodes.toNat) hk).1
    dsimp only [rawSortBound] at h1
    rw [ite_eq_left rfl, Nat.add_sub_of_le hge] at h1
    exact h1

public theorem stepHdr_fields_of_toWire {sh : CpcStepHdr} {h : StepHeader}
    (heq : sh.toWire = h) :
    h.opc = UInt16.ofNat (sh.opc_flags &&& 0xFFFF#32).toNat ∧
    h.opc.toNat = (sh.opc_flags &&& 0xFFFF#32).toNat ∧
    ((sh.opc_flags >>> 16) = 0#32 ↔ h.flags = stepFlagNone) ∧
    h.concl = UInt32.ofBitVec sh.concl ∧
    h.nPrem = UInt32.ofBitVec sh.n_prem ∧
    h.nArg = UInt32.ofBitVec sh.n_arg := by
  rw [← heq]
  unfold CpcStepHdr.toWire StepHeader.ofRaw stepFlagNone
  dsimp only
  have h1 : (sh.opc_flags &&& 0xFFFF#32).toNat = sh.opc_flags.toNat % 65536 := by
    rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hopcU : (UInt32.ofBitVec sh.opc_flags).toUInt16 =
      UInt16.ofNat (sh.opc_flags &&& 0xFFFF#32).toNat := by
    apply UInt16.toNat_inj.mp
    rw [UInt32.toNat_toUInt16, UInt16.toNat_ofNat', h1, UInt32.toNat_ofBitVec]
    change sh.opc_flags.toNat % 65536 = (sh.opc_flags.toNat % 65536) % 65536
    exact (Nat.mod_mod _ _).symm
  have hopcN : (UInt32.ofBitVec sh.opc_flags).toUInt16.toNat =
      (sh.opc_flags &&& 0xFFFF#32).toNat := by
    rw [hopcU, UInt16.toNat_ofNat', h1]
    exact Nat.mod_mod _ _
  have hfl : (sh.opc_flags >>> 16) = 0#32 ↔
      ((UInt32.ofBitVec sh.opc_flags) >>> 16).toUInt16 = 0 := by
    have hshLt : (sh.opc_flags >>> 16).toNat < 65536 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (show sh.opc_flags.toNat < 65536 * 2 ^ 16 from sh.opc_flags.isLt)
    have hu : ((UInt32.ofBitVec sh.opc_flags) >>> 16).toUInt16.toNat =
        (sh.opc_flags >>> 16).toNat := by
      rw [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
      change (sh.opc_flags.toNat >>> 16) % 65536 = (sh.opc_flags >>> 16).toNat
      rw [BitVec.toNat_ushiftRight] at hshLt ⊢
      exact Nat.mod_eq_of_lt hshLt
    exact ⟨fun h0 => UInt16.toNat_inj.mp (by rw [hu, h0]; rfl),
      fun h0 => BitVec.eq_of_toNat_eq (by rw [← hu, h0]; rfl)⟩
  exact ⟨hopcU, hopcN, hfl, rfl, rfl, rfl⟩

public theorem stepOp_toUInt16_of_ofUInt16? {u : UInt16} {op : StepOp}
    (h : StepOp.ofUInt16? u = some op) : op.toUInt16 = u :=
  toUInt16_of_stepOpOfUInt16? h

private theorem ite_not_all_eq {α β : Type} {xs : List α} {p q : α → Bool} {a b : β}
    (hp : xs.all p = true) (h : ∀ x, p x = q x) :
    (if (!xs.all q) = true then a else b) = b := by
  have hq : xs.all q = true :=
    List.all_eq_true.mpr fun x hx => (h x).symm.trans (List.all_eq_true.mp hp x hx)
  rw [hq, Bool.not_true, ite_eq_right Bool.false_ne_true]

private theorem validateCertStepsLoop_step {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat} {facts : Array (Option TermId)}
    {scopes : List (Nat × TermId)} {s : StepRec} {rest : List StepRec} {opc : StepOp}
    (hstepOp : StepOp.ofUInt16? s.header.opc = some opc)
    (hflags : s.header.flags = stepFlagNone) (hframe : s.frameValidB = true)
    (hconclLt : s.header.concl.toNat < allNodes.size)
    (hbool : (allNodes[s.header.concl.toNat]'hconclLt).sort = .bool)
    (hpremsOk : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx &&
      match facts[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true) :
    let concl := s.header.concl
    let d : Unit → Bool := fun _ =>
      validateCertStepsLoop p c allNodes (stepIdx + 1) (facts.push (some concl)) scopes rest
    validateCertStepsLoop p c allNodes stepIdx facts scopes (s :: rest) =
      (StepOp.casesCtrl (α := Unit → Bool) opc
        (fun _ =>
          if !scopes.isEmpty || s.prems.size != 0 || s.args.size != 1 then false
          else
            let slot := s.args[0]!.toNat
            if hSlot : slot < p.asserts.size then p.asserts[slot] == concl && d ()
            else false)
        (fun _ =>
          if s.prems.size != 0 || s.args.size != 1 then false
          else
            let slot := s.args[0]!.toNat
            if hSlot : slot < p.lemmas.size then p.lemmas[slot] == concl && d ()
            else false)
        (fun _ =>
          if s.prems.size != 0 || s.args.size != 0 then false
          else
            let scopes' := (stepIdx, concl) :: scopes
            scopes'.length ≤ c.header.maxDepth.toNat &&
            validateCertStepsLoop p c allNodes (stepIdx + 1)
              (facts.push (some concl)) scopes' rest)
        (fun _ =>
          match scopes with
          | [] => false
          | (pushIdx, asmTid) :: scopesTail =>
            if s.prems.size != 1 || s.args.size != 0 then false
            else
              match facts[s.prems[0]!.toNat]? with
              | some (some bodyTid) =>
                isImpliesNodeB p c concl asmTid bodyTid &&
                validateCertStepsLoop p c allNodes (stepIdx + 1)
                  ((clearPoppedFacts facts pushIdx).push (some concl)) scopesTail rest
              | _ => false)
        d) () := by
  dsimp only [validateCertStepsLoop]
  rw [hstepOp]; dsimp only
  rw [hflags, bne_self_eq_false, ite_eq_right Bool.false_ne_true,
    hframe, Bool.not_true, ite_eq_right Bool.false_ne_true,
    dite_eq_left hconclLt, hbool, bne_self_eq_false, ite_eq_right Bool.false_ne_true]
  exact ite_not_all_eq hpremsOk (fun pf => by
    cases facts[pf.toNat]? with | none => rfl | some o => cases o <;> rfl)

public theorem validateCertStepsLoop_assume {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat} {facts : Array (Option TermId)}
    {scopes : List (Nat × TermId)} {s : StepRec} {rest : List StepRec} {slotN : Nat}
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .assume)
    (hflags : s.header.flags = stepFlagNone) (hframe : s.frameValidB = true)
    (hconclLt : s.header.concl.toNat < allNodes.size)
    (hbool : (allNodes[s.header.concl.toNat]'hconclLt).sort = .bool)
    (hpremsOk : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx &&
      match facts[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    (hscEmpty : scopes = []) (hpremsEmpty : s.prems.size = 0) (hargsOne : s.args.size = 1)
    (hslotArg : s.args[0]!.toNat = slotN) (hslotLt : slotN < p.asserts.size)
    (hassMatch : (p.asserts[slotN]'hslotLt == s.header.concl) = true) :
    validateCertStepsLoop p c allNodes stepIdx facts scopes (s :: rest) =
      validateCertStepsLoop p c allNodes (stepIdx + 1)
        (facts.push (some s.header.concl)) scopes rest := by
  rw [validateCertStepsLoop_step hstepOp hflags hframe hconclLt hbool hpremsOk]
  subst hscEmpty; dsimp only [StepOp.casesCtrl]
  rw [List.isEmpty_nil, Bool.not_true, hpremsEmpty, hargsOne, bne_self_eq_false, bne_self_eq_false,
    Bool.or_self, Bool.or_self, ite_eq_right Bool.false_ne_true, hslotArg, dite_eq_left hslotLt,
    hassMatch, Bool.true_and]

public theorem validateCertStepsLoop_lemma {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat} {facts : Array (Option TermId)}
    {scopes : List (Nat × TermId)} {s : StepRec} {rest : List StepRec} {slotN : Nat}
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .lemma)
    (hflags : s.header.flags = stepFlagNone) (hframe : s.frameValidB = true)
    (hconclLt : s.header.concl.toNat < allNodes.size)
    (hbool : (allNodes[s.header.concl.toNat]'hconclLt).sort = .bool)
    (hpremsOk : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx &&
      match facts[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    (hpremsEmpty : s.prems.size = 0) (hargsOne : s.args.size = 1)
    (hslotArg : s.args[0]!.toNat = slotN) (hslotLt : slotN < p.lemmas.size)
    (hlemMatch : (p.lemmas[slotN]'hslotLt == s.header.concl) = true) :
    validateCertStepsLoop p c allNodes stepIdx facts scopes (s :: rest) =
      validateCertStepsLoop p c allNodes (stepIdx + 1)
        (facts.push (some s.header.concl)) scopes rest := by
  rw [validateCertStepsLoop_step hstepOp hflags hframe hconclLt hbool hpremsOk]
  dsimp only [StepOp.casesCtrl]
  rw [hpremsEmpty, hargsOne, bne_self_eq_false, bne_self_eq_false, Bool.or_self,
    ite_eq_right Bool.false_ne_true, hslotArg, dite_eq_left hslotLt, hlemMatch, Bool.true_and]

private theorem stepOp_casesCtrl_nonctrl {α : Type} {op : StepOp}
    (h1 : op ≠ .assume) (h2 : op ≠ .lemma) (h3 : op ≠ .push) (h4 : op ≠ .pop)
    (fA fL fPu fPo d : α) :
    StepOp.casesCtrl op fA fL fPu fPo d = d := by
  revert h1 h2 h3 h4
  refine StepOpTag.casesOn op (fun s h l => ?_) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  cases s
  · cases h
    · cases l
      · exact fun h _ _ _ => absurd rfl h
      · exact fun _ h _ _ => absurd rfl h
      · exact fun _ _ h _ => absurd rfl h
      · exact fun _ _ _ h => absurd rfl h
      all_goals exact fun _ _ _ _ => rfl
    all_goals exact fun _ _ _ _ => rfl
  · exact fun _ _ _ _ => rfl

public theorem validateCertStepsLoop_nonctrl {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat} {facts : Array (Option TermId)}
    {scopes : List (Nat × TermId)} {s : StepRec} {rest : List StepRec} {stepOp : StepOp}
    (hstepOp : StepOp.ofUInt16? s.header.opc = some stepOp)
    (hnotCtrl : stepOp ≠ .assume ∧ stepOp ≠ .lemma ∧ stepOp ≠ .push ∧ stepOp ≠ .pop)
    (hflags : s.header.flags = stepFlagNone) (hframe : s.frameValidB = true)
    (hconclLt : s.header.concl.toNat < allNodes.size)
    (hbool : (allNodes[s.header.concl.toNat]'hconclLt).sort = .bool)
    (hpremsOk : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx &&
      match facts[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true) :
    validateCertStepsLoop p c allNodes stepIdx facts scopes (s :: rest) =
      validateCertStepsLoop p c allNodes (stepIdx + 1)
        (facts.push (some s.header.concl)) scopes rest := by
  rw [validateCertStepsLoop_step hstepOp hflags hframe hconclLt hbool hpremsOk,
    stepOp_casesCtrl_nonctrl hnotCtrl.1 hnotCtrl.2.1 hnotCtrl.2.2.1 hnotCtrl.2.2.2]

private theorem hdr_pool_lit_step_bv {nS nY nN nP nL : BitVec 32} {poolOff litOff nextOff : Nat}
    (hpool : poolOff = 64 + 16 * (nS.toNat + nY.toNat + nN.toNat))
    (hlit : litOff = Wire.align8 (poolOff + 4 * nP.toNat))
    (hnext : nextOff = litOff + 8 * nL.toNat) :
    let poolE : BitVec 64 :=
      64#64 + ((BitVec.setWidth 64 nS + BitVec.setWidth 64 nY +
        BitVec.setWidth 64 nN) <<< (4 : Nat))
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 nP <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    litE = BitVec.ofNat 64 litOff ∧
    litE + (BitVec.setWidth 64 nL <<< (3 : Nat)) = BitVec.ofNat 64 nextOff ∧
    nextOff < 2 ^ 40 := by
  have hpoolBv : (64#64 + ((BitVec.setWidth 64 nS + BitVec.setWidth 64 nY +
      BitVec.setWidth 64 nN) <<< (4 : Nat))) = BitVec.ofNat 64 poolOff := by
    change (64 : Val i64) + ((BitVec.setWidth 64 nS + BitVec.setWidth 64 nY +
      BitVec.setWidth 64 nN) <<< (4 : Val i64)) = _
    rw [bv64_hdr_off3_eq, ← hpool]
  have hpBnd : poolOff < 2 ^ 38 := by
    have h1 := Nat.add_lt_add (Nat.add_lt_add nS.isLt nY.isLt) nN.isLt
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < 16)
    exact hpool.symm ▸ Nat.lt_trans (Nat.add_lt_add_left h2 64) (by decide)
  have hlitBv : (((BitVec.ofNat 64 poolOff + (BitVec.setWidth 64 nP <<< (2 : Nat))) + 7#64) &&&
      ~~~7#64) = BitVec.ofNat 64 litOff := by
    rw [hlit]; exact bv64_align8_add_shl2 (Nat.lt_trans hpBnd (by decide))
  have hlBnd : litOff < 2 ^ 39 := by
    have h1 := Nat.add_lt_add_right
      (Nat.add_lt_add hpBnd (Nat.mul_lt_mul_of_pos_left nP.isLt (by decide : 0 < 4))) 8
    exact hlit.symm ▸ Nat.lt_trans (Wire.align8_lt _) (Nat.lt_trans h1 (by decide))
  have hn8 : 8 * nL.toNat < 8 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left nL.isLt (by decide)
  have hnextBnd : nextOff < 2 ^ 40 :=
    hnext.symm ▸ Nat.lt_trans (Nat.add_lt_add hlBnd hn8) (by decide)
  have hnextBv : BitVec.ofNat 64 litOff + (BitVec.setWidth 64 nL <<< (3 : Nat)) =
      BitVec.ofNat 64 nextOff := by
    change BitVec.ofNat 64 litOff + (BitVec.setWidth 64 nL <<< 3#64) = _
    rw [bv32_sw64_shl3_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, cpc_bv64_ofNat_lt (Nat.lt_trans hlBnd (by decide)),
      cpc_bv64_ofNat_lt (Nat.lt_trans hn8 (by decide)),
      ← hnext, cpc_bv64_ofNat_lt (Nat.lt_trans hnextBnd (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hnextBnd (by decide))]
  dsimp only; rw [hpoolBv, hlitBv]; exact ⟨rfl, hnextBv, hnextBnd⟩

public theorem prob_assert_lemma_off_bv {in0 : List UInt8} {p : Prob}
    (hpf : RawProbFramed in0) (hpHdr : p.header = (probHdrAt in0).toWire) :
    let ph := probHdrAt in0
    let poolE : BitVec 64 :=
      64#64 + ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat))
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat))
    let lemmaE : BitVec 64 :=
      ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    assertE = BitVec.ofNat 64 p.header.layout.assertOff ∧
    lemmaE = BitVec.ofNat 64 p.header.layout.lemmaOff ∧
    p.header.layout.assertOff % 4 = 0 ∧
    p.header.layout.lemmaOff % 4 = 0 ∧
    p.header.layout.assertOff + 4 * p.header.nAsserts.toNat ≤ in0.length ∧
    p.header.layout.lemmaOff + 4 * p.header.nLemmas.toNat ≤ in0.length := by
  dsimp only
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  rcases hpb with ⟨_, _, _, hpool, _, _, hlit, hass, hass4, hassLeLem, hlem, hlem4,
    hlemLeTot, _, htotLe⟩
  rcases hdr_pool_lit_step_bv (nS := (probHdrAt in0).n_sorts) (nY := (probHdrAt in0).n_syms)
      (nN := (probHdrAt in0).n_nodes) (nP := (probHdrAt in0).n_pool) (nL := (probHdrAt in0).n_lit)
      hpool hlit hass with ⟨_, hassBv, haBnd⟩
  have hlemBv : (((BitVec.ofNat 64 (probHdrAt in0).toWire.layout.assertOff +
      (BitVec.setWidth 64 (probHdrAt in0).n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (probHdrAt in0).toWire.layout.lemmaOff := by
    rw [hlem]; exact bv64_align8_add_shl2 haBnd
  have hlemIn : (probHdrAt in0).toWire.layout.lemmaOff +
      4 * (probHdrAt in0).toWire.nLemmas.toNat ≤ in0.length :=
    Nat.le_trans hlemLeTot htotLe
  have hassIn : (probHdrAt in0).toWire.layout.assertOff +
      4 * (probHdrAt in0).toWire.nAsserts.toNat ≤ in0.length :=
    Nat.le_trans hassLeLem (Nat.le_trans (Nat.le_add_right _ _) hlemIn)
  rw [hpHdr, hassBv]
  exact ⟨rfl, hlemBv, hass4, hlem4, hassIn, hlemIn⟩

public theorem cert_stepBase_off_bv {cert : List UInt8} {c : Cert}
    (hcf : RawCertFramed cert) (hcHdr : c.header = (certHdrAt cert).toWire) :
    let ch := certHdrAt cert
    let poolE : BitVec 64 :=
      64#64 + ((BitVec.setWidth 64 ch.n_sorts_x + BitVec.setWidth 64 ch.n_syms_x +
        BitVec.setWidth 64 ch.n_nodes_x) <<< (4 : Nat))
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ch.n_pool_x <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    ∀ certPtr : BitVec 64,
      (certPtr + litE) + (BitVec.setWidth 64 ch.n_lit_x <<< (3 : Nat)) =
        certPtr + BitVec.ofNat 64 c.header.layout.stepOff := by
  dsimp only
  have hcb := certLayout_bounds hcf; dsimp only at hcb
  rcases hcb with ⟨_, _, _, hpool, _, _, hlit, hstep, _, _, _, _, _, _⟩
  rcases hdr_pool_lit_step_bv (nS := (certHdrAt cert).n_sorts_x) (nY := (certHdrAt cert).n_syms_x)
      (nN := (certHdrAt cert).n_nodes_x) (nP := (certHdrAt cert).n_pool_x)
      (nL := (certHdrAt cert).n_lit_x) hpool hlit hstep with ⟨_, hstepBv, _⟩
  intro certPtr
  rw [hcHdr, BitVec.add_assoc, hstepBv]

private theorem bv32_sw64_shl1_toNat (d : BitVec 32) :
    (BitVec.setWidth 64 d <<< (1 : Val i64)).toNat = 2 * d.toNat := by
  have hlt : 2 * (BitVec.setWidth 64 d).toNat < 2 ^ 64 := by
    rw [bv32_setWidth64_toNat]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left d.isLt (by decide : 0 < 2)) (by decide)
  rw [cpc_bv64_shl1_toNat hlt, bv32_setWidth64_toNat]

public theorem u32_idx_addr (base : BitVec 64) (idx : BitVec 32) :
    base + BitVec.setWidth 64 idx * (4 : Val i64) =
      base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  have h4 : 4 * (BitVec.setWidth 64 idx).toNat < 2 ^ 64 := by
    rw [bv32_setWidth64_toNat]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left idx.isLt (by decide : 0 < 4)) (by decide)
  rw [cpc_bv64_mul4_eq_ofNat h4, bv32_setWidth64_toNat]; rfl

public theorem scope_even_addr (base : BitVec 64) (d : BitVec 32) :
    base + (BitVec.setWidth 64 d <<< (1 : Val i64)) * (4 : Val i64) =
      base + BitVec.ofNat 64 (i32.bytes * (2 * d.toNat)) := by
  have h8 : 4 * (BitVec.setWidth 64 d <<< (1 : Val i64)).toNat < 2 ^ 64 := by
    rw [bv32_sw64_shl1_toNat]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left d.isLt (by decide : 0 < 2)) (by decide : 0 < 4)) (by decide)
  rw [cpc_bv64_mul4_eq_ofNat h8, bv32_sw64_shl1_toNat]; rfl

public theorem scope_odd_addr (base : BitVec 64) (d : BitVec 32) :
    base + ((BitVec.setWidth 64 d <<< (1 : Val i64)) + (1 : Val i64)) * (4 : Val i64) =
      base + BitVec.ofNat 64 (i32.bytes * (2 * d.toNat + 1)) := by
  have h21 : 2 * d.toNat + 1 < 2 * 2 ^ 32 + 1 :=
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left d.isLt (by decide)) 1
  have hto :
      ((BitVec.setWidth 64 d <<< (1 : Val i64)) + (1 : Val i64)).toNat = 2 * d.toNat + 1 := by
    change (_ + 1#64).toNat = _
    rw [cpc_bv64_succ_toNat (by rw [bv32_sw64_shl1_toNat]; exact Nat.lt_trans h21 (by decide)),
      bv32_sw64_shl1_toNat]
  have h8 : 4 * ((BitVec.setWidth 64 d <<< (1 : Val i64)) + (1 : Val i64)).toNat < 2 ^ 64 := by
    rw [hto]; exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h21 (by decide : 0 < 4)) (by decide)
  rw [cpc_bv64_mul4_eq_ofNat h8, hto]; rfl

/-! ## 3. Pure `RawStepLoopInv` Transition Lemmas (`factOnly`, `push`, `pop`) -/

private theorem bv32_add1_toNat_of_lt {d m : BitVec 32} (h : d.toNat < m.toNat) :
    (d + 1#32).toNat = d.toNat + 1 := by
  have hlt : d.toNat + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt h m.isLt
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]

private theorem two_mul_add_one_lt_two_mul {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b :=
  Nat.lt_of_succ_le (Nat.mul_le_mul_left 2 h)

private theorem bv32_eq_sub1_succ {d : BitVec 32} (h : 1 ≤ d.toNat) :
    d.toNat = (d - 1#32).toNat + 1 := by
  have hle : (1#32 : BitVec 32) ≤ d := BitVec.le_def.mpr h
  rw [BitVec.toNat_sub_of_le hle, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.sub_add_cancel h]

private theorem factBnd_set_step {fw : List (BitVec 32)} {stepIdx bound : Nat}
    {shConcl : BitVec 32} (hstepLt : stepIdx < fw.length) (hconclLt : shConcl.toNat < bound)
    (hfactBnd : ∀ j < stepIdx, fw.getD j 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (fw.getD j 0xFFFFFFFF#32).toNat < bound) :
    ∀ j < stepIdx + 1, (fw.set stepIdx shConcl).getD j 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      ((fw.set stepIdx shConcl).getD j 0xFFFFFFFF#32).toNat < bound := by
  intro j hj hne
  by_cases hjs : j = stepIdx
  · rw [hjs, cpc_list_getD_set_self fw shConcl 0xFFFFFFFF#32 hstepLt]; exact hconclLt
  · rw [cpc_list_getD_set_ne fw shConcl 0xFFFFFFFF#32 (Ne.symm hjs)] at hne ⊢
    exact hfactBnd j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjs) hne

public theorem premsOkB_of_raw {cert : List UInt8} {stepOff pos stepIdx : Nat}
    {s : StepRec} {nPrem : BitVec 32} {fw : List (BitVec 32)}
    (hsPremSz : s.prems.size = s.header.nPrem.toNat)
    (hnPremW : s.header.nPrem = UInt32.ofBitVec nPrem)
    (hpremAt : ∀ j (hj : j < s.prems.size),
      s.prems[j] = UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos + 4 + j)))
    (hpremsRaw : ∀ j < nPrem.toNat,
      let pf := u32AtBytes cert (stepOff / 4 + pos + 4 + j)
      pf < stepIdx ∧ fw.getD pf 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx &&
      match (decodeRawFacts fw stepIdx)[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true := by
  rw [List.all_eq_true]
  intro pf hpfMem
  rcases List.getElem_of_mem hpfMem with ⟨j, hjL, hgetJ⟩
  have hjSz : j < s.prems.size := Array.length_toList ▸ hjL
  rw [Array.getElem_toList hjL] at hgetJ; subst hgetJ
  have hnEq : s.header.nPrem.toNat = nPrem.toNat := by rw [hnPremW]; rfl
  have hjN : j < nPrem.toNat := hnEq ▸ hsPremSz ▸ hjSz
  rcases hpremsRaw j hjN with ⟨hpfLt, hpfNe⟩
  have hpfEq : s.prems[j].toNat = u32AtBytes cert (stepOff / 4 + pos + 4 + j) := by
    rw [hpremAt j hjSz, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  rw [hpfEq, decodeRawFacts_getElem? fw stepIdx _ hpfLt, decide_eq_true hpfLt, ite_eq_right hpfNe]
  rfl

public theorem rawStepLoopInv_of_factOnly
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx pos nextPos : Nat} {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    (hinv : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdx pos ws)
    (hstepLt : stepIdx < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx < ws.fact.length)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1))
    (hnextPosEnc : nextPos + (encodeSteps (c.steps.toList.drop (stepIdx + 1))).length =
      c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff nextPos
      (c.header.nSteps.toNat - (stepIdx + 1)) c.header.stepWords.toNat)
    (hstepEval :
      validateCertStepsLoop p c allNodes stepIdx
        (decodeRawFacts ws.fact stepIdx)
        (decodeRawScopes ws.scope ws.state.cur_depth.toNat)
        (s :: c.steps.toList.drop (stepIdx + 1)) =
      validateCertStepsLoop p c allNodes (stepIdx + 1)
        ((decodeRawFacts ws.fact stepIdx).push (some s.header.concl))
        (decodeRawScopes ws.scope ws.state.cur_depth.toNat)
        (c.steps.toList.drop (stepIdx + 1))) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let ws' : CpcWork := Ws.Store.set (S := cpcWorkSchema workPtr wl
      (workLen.toNat - wl.scratchOff)) ws .fact (ws.fact.set stepIdx shConcl)
    RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes (stepIdx + 1) nextPos ws' := by
  intro wl ws'
  rcases hinv with ⟨_, hcurLeMax, hstEq, hfactLen, hscopeLen, hmarkLen, hmarkTake,
    hfactBnd, hscopeBnd, _, _, hloopImp⟩
  refine ⟨hstepLt, hcurLeMax, hstEq, by rw [show ws'.fact = ws.fact.set stepIdx shConcl from rfl,
      List.length_set, hfactLen],
    hscopeLen, hmarkLen, hmarkTake,
    factBnd_set_step hstepLtFact hconclLt hfactBnd,
    fun sc hsc => Nat.lt_trans (hscopeBnd sc hsc) (Nat.lt_succ_self _),
    hnextPosEnc, hwalkNext, fun hnextLoop => ?_⟩
  apply hloopImp
  rw [hdrop, hstepEval]
  rwa [show ws'.fact = ws.fact.set stepIdx shConcl from rfl,
    decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW] at hnextLoop

public theorem rawStepLoopInv_of_push
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : BitVec 32} {pos nextPos : Nat} {ws : CpcWork} {s : StepRec}
    {shConcl : BitVec 32}
    (hinv : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdx.toNat pos ws)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hdLtMax : ws.state.cur_depth.toNat < c.header.maxDepth.toNat)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hdrop : c.steps.toList.drop stepIdx.toNat =
      s :: c.steps.toList.drop (stepIdx.toNat + 1))
    (hnextPosEnc : nextPos + (encodeSteps (c.steps.toList.drop (stepIdx.toNat + 1))).length =
      c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff nextPos
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) c.header.stepWords.toNat)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .push)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    (hpremsEmpty : s.prems.size = 0) (hargsEmpty : s.args.size = 0) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let d := ws.state.cur_depth
    let st' := ws.state.set_cur_depth (d + 1#32)
    let fact' := ws.fact.set stepIdx.toNat shConcl
    let scope' := (ws.scope.set (2 * d.toNat) shConcl).set (2 * d.toNat + 1) stepIdx
    let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
    let ws' : CpcWork :=
      Ws.Store.set (S := S) (Ws.Store.set (S := S) (Ws.Store.set (S := S)
        ws .state st') .fact fact') .scope scope'
    RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes (stepIdx.toNat + 1) nextPos ws' := by
  intro wl d st' fact' scope' S ws'
  rcases hinv with ⟨_, _, hstEq, hfactLen, hscopeLen, hmarkLen, hmarkTake,
    hfactBnd, hscopeBnd, _, _, hloopImp⟩
  let d1 : BitVec 32 := d + 1#32
  have hd1Nat : d1.toNat = d.toNat + 1 := bv32_add1_toNat_of_lt hdLtMax
  have hd2Lt : 2 * d.toNat + 1 < ws.scope.length :=
    hscopeLen.symm ▸ two_mul_add_one_lt_two_mul hdLtMax
  have hst'Eq :
      st' = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c d1 := by
    dsimp only [st', d1, d]; rw [hstEq]; rfl
  have hst'Cd : st'.cur_depth = d1 := by rw [hst'Eq]; rfl
  unfold RawStepLoopInv
  rw [show ws'.state = st' from rfl, show ws'.fact = fact' from rfl,
    show ws'.scope = scope' from rfl, show ws'.mark = ws.mark from rfl, hst'Cd]
  refine ⟨hstepLt, hd1Nat.symm ▸ hdLtMax, hst'Eq,
    by dsimp only [fact']; rw [List.length_set, hfactLen],
    by dsimp only [scope']; rw [List.length_set, List.length_set, hscopeLen],
    hmarkLen, hmarkTake, factBnd_set_step hstepLtFact hconclLt hfactBnd, ?_,
    hnextPosEnc, hwalkNext, ?_⟩
  · intro sc hsc
    dsimp only [scope'] at hsc
    rw [hd1Nat, decodeRawScopes_push hd2Lt] at hsc
    rcases List.mem_cons.mp hsc with rfl | htail
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (hscopeBnd sc htail) (Nat.lt_succ_self _)
  · intro hnextLoop
    apply hloopImp
    rw [hdrop]
    dsimp only [fact', scope'] at hnextLoop
    rw [hd1Nat, decodeRawScopes_push hd2Lt,
      decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW] at hnextLoop
    have hlenSc : ((stepIdx.toNat, s.header.concl) ::
        decodeRawScopes ws.scope ws.state.cur_depth.toNat).length ≤ c.header.maxDepth.toNat := by
      rw [List.length_cons, decodeRawScopes_length]; exact hdLtMax
    rw [validateCertStepsLoop_step hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB]
    dsimp only [StepOp.casesCtrl]
    rw [hpremsEmpty, hargsEmpty, bne_self_eq_false, Bool.or_self,
      ite_eq_right Bool.false_ne_true, decide_eq_true hlenSc, Bool.true_and]
    exact hnextLoop

private theorem decodeRawFacts_bodyFact {fw : List (BitVec 32)} {stepIdx prem0N : Nat}
    (hprem0LtS : prem0N < stepIdx) (hprem0LtF : prem0N < fw.length)
    (hprem0NeNone : fw.getD prem0N 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    (decodeRawFacts fw stepIdx)[prem0N]? =
      some (some (UInt32.ofBitVec (fw[prem0N]'hprem0LtF))) := by
  rw [decodeRawFacts_getElem? fw stepIdx prem0N hprem0LtS,
    list_getD_of_lt fw 0xFFFFFFFF#32 hprem0LtF]
  have hneF : fw[prem0N]'hprem0LtF ≠ 0xFFFFFFFF#32 := by
    rwa [list_getD_of_lt fw 0xFFFFFFFF#32 hprem0LtF] at hprem0NeNone
  rw [ite_eq_right hneF]

public theorem rawStepLoopInv_of_pop
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : BitVec 32} {pos nextPos : Nat} {ws : CpcWork} {s : StepRec}
    {shConcl : BitVec 32} {prem0N : Nat}
    (hinv : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdx.toNat pos ws)
    (hstepLt : stepIdx.toNat < c.header.nSteps.toNat)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hcdPos : 1 ≤ ws.state.cur_depth.toNat)
    (hconclLt : shConcl.toNat < p.header.nNodes.toNat + c.header.nNodesX.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hdrop : c.steps.toList.drop stepIdx.toNat =
      s :: c.steps.toList.drop (stepIdx.toNat + 1))
    (hnextPosEnc : nextPos + (encodeSteps (c.steps.toList.drop (stepIdx.toNat + 1))).length =
      c.header.stepWords.toNat)
    (hwalkNext : RawStepsWalk cert c.header.layout.stepOff nextPos
      (c.header.nSteps.toNat - (stepIdx.toNat + 1)) c.header.stepWords.toNat)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .pop)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    (hpremsOne : s.prems.size = 1) (hargsEmpty : s.args.size = 0)
    (hprem0Arg : s.prems[0]!.toNat = prem0N)
    (hprem0LtS : prem0N < stepIdx.toNat)
    (hprem0NeNone : ws.fact.getD prem0N 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (htop2Lt : 2 * (ws.state.cur_depth - 1#32).toNat + 1 < ws.scope.length)
    (hprem0LtF : prem0N < ws.fact.length)
    (himpOk : isImpliesNodeB p c (UInt32.ofBitVec shConcl)
      (UInt32.ofBitVec
        (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat]'(Nat.lt_of_succ_lt htop2Lt)))
      (UInt32.ofBitVec (ws.fact[prem0N]'hprem0LtF)) = true) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let topD := ws.state.cur_depth - 1#32
    let pushIdx := ws.scope[2 * topD.toNat + 1]'htop2Lt
    let st' := ws.state.set_cur_depth topD
    let fact' := (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).set stepIdx.toNat shConcl
    let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
    let ws' : CpcWork := Ws.Store.set (S := S) (Ws.Store.set (S := S) ws .state st') .fact fact'
    RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes (stepIdx.toNat + 1) nextPos ws' := by
  intro wl topD pushIdx st' fact' S ws'
  rcases hinv with ⟨_, hcurLeMax, hstEq, hfactLen, hscopeLen, hmarkLen, hmarkTake,
    hfactBnd, hscopeBnd, _, _, hloopImp⟩
  have hcdSucc : ws.state.cur_depth.toNat = topD.toNat + 1 := bv32_eq_sub1_succ hcdPos
  have htopLeMax : topD.toNat ≤ c.header.maxDepth.toNat :=
    Nat.le_trans (Nat.le_add_right topD.toNat 1) (hcdSucc ▸ hcurLeMax)
  let asmTid := ws.scope[2 * topD.toNat]'(Nat.lt_of_succ_lt htop2Lt)
  have hscPop : decodeRawScopes ws.scope ws.state.cur_depth.toNat =
      (pushIdx.toNat, UInt32.ofBitVec asmTid) :: decodeRawScopes ws.scope topD.toNat := by
    rw [hcdSucc]; exact decodeRawScopes_pop htop2Lt
  have hpushLtStep : pushIdx.toNat < stepIdx.toNat :=
    hscopeBnd (pushIdx.toNat, UInt32.ofBitVec asmTid) (by rw [hscPop]; exact List.mem_cons_self ..)
  have hcfLen :
      (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).length = ws.fact.length :=
    List.length_ofFn
  have hst'Eq :
      st' = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c topD := by
    dsimp only [st']; rw [hstEq]; rfl
  have hst'Cd : st'.cur_depth = topD := by rw [hst'Eq]; rfl
  unfold RawStepLoopInv
  rw [show ws'.state = st' from rfl, show ws'.fact = fact' from rfl,
    show ws'.scope = ws.scope from rfl, show ws'.mark = ws.mark from rfl, hst'Cd]
  refine ⟨hstepLt, htopLeMax, hst'Eq,
    by dsimp only [fact']; rw [List.length_set, hcfLen, hfactLen],
    hscopeLen, hmarkLen, hmarkTake, ?_, ?_, hnextPosEnc, hwalkNext, ?_⟩
  · intro j hj hne
    dsimp only [fact'] at hne ⊢
    by_cases hjs : j = stepIdx.toNat
    · rw [hjs, cpc_list_getD_set_self _ shConcl 0xFFFFFFFF#32 (hcfLen.symm ▸ hstepLtFact)]
      exact hconclLt
    · have hjLtS : j < stepIdx.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjs
      have hjLtF : j < ws.fact.length := Nat.lt_trans hjLtS hstepLtFact
      rw [cpc_list_getD_set_ne _ shConcl 0xFFFFFFFF#32 (Ne.symm hjs),
        list_getD_of_lt _ 0xFFFFFFFF#32 (hcfLen.symm ▸ hjLtF)] at hne ⊢
      simp only [clearFactsRange, List.getElem_ofFn] at hne ⊢
      by_cases hle : pushIdx.toNat ≤ j
      · rw [ite_eq_left ⟨hle, hjLtS⟩] at hne; exact absurd rfl hne
      · rw [ite_eq_right (fun h => hle h.1)] at hne ⊢
        rw [← list_getD_of_lt ws.fact 0xFFFFFFFF#32 hjLtF] at hne ⊢
        exact hfactBnd j hjLtS hne
  · intro sc hsc
    exact Nat.lt_trans (hscopeBnd sc (by rw [hscPop]; exact List.mem_cons_of_mem _ hsc))
      (Nat.lt_succ_self _)
  · intro hnextLoop
    apply hloopImp
    rw [hdrop]
    dsimp only [fact'] at hnextLoop
    rw [decodeRawFacts_clear_push (Nat.le_of_lt hpushLtStep) hstepLtFact hconclNeNone,
      ← hconclW] at hnextLoop
    have hbodyFact := decodeRawFacts_bodyFact hprem0LtS hprem0LtF hprem0NeNone
    rw [← hconclW] at himpOk
    rw [validateCertStepsLoop_step hstepOp hflagsZero hsFrame hconclLtAll hconclBool hpremsOkB]
    dsimp only [StepOp.casesCtrl]
    rw [hscPop]; dsimp only
    rw [hpremsOne, hargsEmpty, bne_self_eq_false, bne_self_eq_false, Bool.or_self,
      ite_eq_right Bool.false_ne_true, hprem0Arg, hbodyFact]
    dsimp only [asmTid, topD] at himpOk ⊢
    rw [himpOk, Bool.true_and]
    exact hnextLoop

/-! ## 4. `RawOneStepTransition` Soundness Bridges (Pass-2 `Replay` Reuse) -/

public theorem rawResolvePrems?_of_premsOkB {stepIdx : Nat} {facts : Array (Option TermId)} :
    ∀ {prems : List FactId},
      (prems.all fun pf => pf.toNat < stepIdx &&
        match facts[pf.toNat]? with | some (some _) => true | _ => false) = true →
      ∃ premTerms, rawResolvePrems? stepIdx facts prems = some premTerms
  | [], _ => ⟨[], rfl⟩
  | pf :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hlt, hfac⟩, hrest⟩
    rcases rawResolvePrems?_of_premsOkB hrest with ⟨tids, htids⟩
    cases hget : facts[pf.toNat]? with
    | none => rw [hget] at hfac; cases hfac
    | some o =>
      cases o with
      | none => rw [hget] at hfac; cases hfac
      | some tid =>
        refine ⟨tid :: tids, ?_⟩
        dsimp only [rawResolvePrems?]
        rw [ite_eq_left hlt, hget, htids]

private theorem rawPopFactsUpdated_clear_push {facts : Array (Option TermId)}
    {pushIdx stepIdx : Nat} {concl : TermId}
    (hsz : facts.size = stepIdx) (hle : pushIdx ≤ stepIdx) :
    RawPopFactsUpdated facts ((clearPoppedFacts facts pushIdx).push (some concl))
      pushIdx stepIdx concl := by
  have hcl := clearPoppedFacts_loop_spec pushIdx facts
  have hszCl : (clearPoppedFacts facts pushIdx).size = stepIdx := hcl.1.trans hsz
  refine ⟨by rw [Array.size_push, hszCl], ?_, ?_, ?_⟩
  · rw [← hszCl, Array.getElem?_push_size]
  · intro j hj
    have hjS : j < stepIdx := Nat.lt_of_lt_of_le hj hle
    have hjLt : j < (clearPoppedFacts facts pushIdx).size := hszCl.symm ▸ hjS
    rw [Array.getElem?_push_lt hjLt, ← Array.getElem?_eq_getElem hjLt]
    change (clearPoppedFacts.loop pushIdx facts)[j]? = facts[j]?
    have hjF : j < facts.size := hsz.symm ▸ hjS
    rw [hcl.2 j hjF, ite_eq_right (Nat.not_le.mpr hj),
      Array.getElem?_eq_getElem hjF, getElem!_pos facts j hjF]
  · intro j hlo hhi
    have hjLt : j < (clearPoppedFacts facts pushIdx).size := hszCl.symm ▸ hhi
    rw [Array.getElem?_push_lt hjLt, ← Array.getElem?_eq_getElem hjLt]
    change (clearPoppedFacts.loop pushIdx facts)[j]? = some none
    rw [hcl.2 j (hsz.symm ▸ hhi), ite_eq_left hlo]

private theorem array_toList_singleton_of_size1 {α : Type} [Inhabited α] {a : Array α}
    (h1 : a.size = 1) : a.toList = [a[0]!] := by
  have hlen : a.toList.length = 1 := Array.length_toList.trans h1
  cases hL : a.toList with
  | nil => rw [hL] at hlen; cases hlen
  | cons x xs =>
    rw [hL, List.length_cons] at hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    subst hxs
    have h0lt : 0 < a.size := h1.symm ▸ Nat.zero_lt_one
    have h0 : a[0]! = x := by
      rw [getElem!_pos a 0 h0lt, ← Array.getElem_toList (h := h0lt)]
      simp only [hL, List.getElem_cons_zero]
    rw [h0]

public theorem rawOneStepTransition_assume {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : BitVec 32} {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {wl : WorkLayout} {workPtr workLen : BitVec 64} {slotN : Nat}
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .assume)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true | _ => false) = true)
    (hcd0 : ws.state.cur_depth.toNat = 0)
    (hpremsEmpty : s.prems.size = 0) (hargsOne : s.args.size = 1)
    (hslotArg : s.args[0]!.toNat = slotN) (hslotLtA : slotN < p.asserts.size)
    (hassMatch : p.asserts[slotN]'hslotLtA = s.header.concl) :
    let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
    let ws' : CpcWork := Ws.Store.set (S := S) ws .fact (ws.fact.set stepIdx.toNat shConcl)
    RawOneStepTransition p c allNodes stepIdx.toNat ws ws' := by
  intro S ws'
  refine ⟨s, hsAt, fun R _ => ?_⟩
  rcases rawResolvePrems?_of_premsOkB hpremsOkB with ⟨premTerms, hres⟩
  refine ⟨hflagsZero, hsFrame, ⟨hconclLtAll, hconclBool⟩, .assume, premTerms, hstepOp, hres, ?_⟩
  have hscNil : decodeRawScopes ws.scope ws.state.cur_depth.toNat = [] := by rw [hcd0]; rfl
  refine ⟨hscNil, hpremsEmpty, ⟨s.args[0]!, array_toList_singleton_of_size1 hargsOne,
    hslotArg ▸ hslotLtA, by simpa only [hslotArg] using hassMatch⟩, ?_, rfl⟩
  show decodeRawFacts (ws.fact.set stepIdx.toNat shConcl) (stepIdx.toNat + 1) = _
  rw [decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW]

public theorem rawOneStepTransition_lemma {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : BitVec 32} {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {wl : WorkLayout} {workPtr workLen : BitVec 64} {slotN : Nat}
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .lemma)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true | _ => false) = true)
    (hpremsEmpty : s.prems.size = 0) (hargsOne : s.args.size = 1)
    (hslotArg : s.args[0]!.toNat = slotN) (hslotLtL : slotN < p.lemmas.size)
    (hlemMatch : p.lemmas[slotN]'hslotLtL = s.header.concl) :
    let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
    let ws' : CpcWork := Ws.Store.set (S := S) ws .fact (ws.fact.set stepIdx.toNat shConcl)
    RawOneStepTransition p c allNodes stepIdx.toNat ws ws' := by
  intro S ws'
  refine ⟨s, hsAt, fun R _ => ?_⟩
  rcases rawResolvePrems?_of_premsOkB hpremsOkB with ⟨premTerms, hres⟩
  refine ⟨hflagsZero, hsFrame, ⟨hconclLtAll, hconclBool⟩, .lemma, premTerms, hstepOp, hres, ?_⟩
  refine ⟨hpremsEmpty, ⟨s.args[0]!, array_toList_singleton_of_size1 hargsOne,
    hslotArg ▸ hslotLtL, by simpa only [hslotArg] using hlemMatch⟩, ?_, rfl⟩
  show decodeRawFacts (ws.fact.set stepIdx.toNat shConcl) (stepIdx.toNat + 1) = _
  rw [decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW]

private theorem rawStepOk_of_nonctrl {R : RawStepRulePred} {p : Prob} {c : Cert}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat} {facts : Array (Option TermId)}
    {scopes : List (Nat × TermId)} {s : StepRec} {premTerms : List TermId} {stepOp : StepOp}
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some stepOp)
    (hres : rawResolvePrems? stepIdx facts s.prems.toList = some premTerms)
    (hnotCtrl : stepOp ≠ .assume ∧ stepOp ≠ .lemma ∧ stepOp ≠ .push ∧ stepOp ≠ .pop)
    (hRf : R p c s premTerms) :
    RawStepOk R p c allNodes stepIdx facts scopes s
      (facts.push (some s.header.concl)) scopes := by
  refine ⟨hflagsZero, hsFrame, ⟨hconclLtAll, hconclBool⟩, stepOp, premTerms, hstepOp, hres, ?_⟩
  have hQ : R p c s premTerms ∧
      facts.push (some s.header.concl) = facts.push (some s.header.concl) ∧ scopes = scopes :=
    ⟨hRf, rfl, rfl⟩
  revert hnotCtrl
  refine StepOpTag.casesOn stepOp (fun b h l => ?_) (fun _ _ _ => hQ) (fun _ => hQ)
  cases b
  · cases h
    · cases l
      · exact fun h => absurd rfl h.1
      · exact fun h => absurd rfl h.2.1
      · exact fun h => absurd rfl h.2.2.1
      · exact fun h => absurd rfl h.2.2.2
      all_goals exact fun _ => hQ
    all_goals exact fun _ => hQ
  · exact fun _ => hQ

public theorem rawOneStepTransition_nonctrl {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : BitVec 32} {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {wl : WorkLayout} {workPtr workLen : BitVec 64} {stepOp : StepOp}
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some stepOp)
    (hnotCtrl : stepOp ≠ .assume ∧ stepOp ≠ .lemma ∧ stepOp ≠ .push ∧ stepOp ≠ .pop)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true | _ => false) = true) :
    let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
    let ws' : CpcWork := Ws.Store.set (S := S) ws .fact (ws.fact.set stepIdx.toNat shConcl)
    RawOneStepTransition p c allNodes stepIdx.toNat ws ws' := by
  intro S ws'
  refine ⟨s, hsAt, fun R hR => ?_⟩
  rcases rawResolvePrems?_of_premsOkB hpremsOkB with ⟨premTerms, hres⟩
  have hRf := hR stepOp premTerms hstepOp hnotCtrl.1 hnotCtrl.2.1 hnotCtrl.2.2.1 hnotCtrl.2.2.2 hres
  show RawStepOk R p c allNodes stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat) _ s
    (decodeRawFacts (ws.fact.set stepIdx.toNat shConcl) (stepIdx.toNat + 1)) _
  rw [decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW]
  exact rawStepOk_of_nonctrl hflagsZero hsFrame hconclLtAll hconclBool hstepOp hres hnotCtrl hRf

public theorem rawOneStepTransition_push {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : BitVec 32} {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {wl : WorkLayout} {workPtr workLen : BitVec 64}
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hscopeLen : ws.scope.length = 2 * c.header.maxDepth.toNat)
    (hdLtMax : ws.state.cur_depth.toNat < c.header.maxDepth.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .push)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true | _ => false) = true)
    (hpremsEmpty : s.prems.size = 0) (hargsEmpty : s.args.size = 0) :
    let d := ws.state.cur_depth
    let st' := ws.state.set_cur_depth (d + 1#32)
    let fact' := ws.fact.set stepIdx.toNat shConcl
    let scope' := (ws.scope.set (2 * d.toNat) shConcl).set (2 * d.toNat + 1) stepIdx
    let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
    let ws' : CpcWork := Ws.Store.set (S := S) (Ws.Store.set (S := S)
      (Ws.Store.set (S := S) ws .state st') .fact fact') .scope scope'
    RawOneStepTransition p c allNodes stepIdx.toNat ws ws' := by
  intro d st' fact' scope' S ws'
  refine ⟨s, hsAt, fun R _ => ?_⟩
  rcases rawResolvePrems?_of_premsOkB hpremsOkB with ⟨premTerms, hres⟩
  have hd1Nat : (d + 1#32).toNat = d.toNat + 1 := bv32_add1_toNat_of_lt hdLtMax
  have hd2Lt : 2 * d.toNat + 1 < ws.scope.length :=
    hscopeLen.symm ▸ two_mul_add_one_lt_two_mul hdLtMax
  refine ⟨hflagsZero, hsFrame, ⟨hconclLtAll, hconclBool⟩, .push, premTerms, hstepOp, hres, ?_⟩
  refine ⟨hpremsEmpty, hargsEmpty, by rw [decodeRawScopes_length]; exact hdLtMax, ?_, ?_⟩
  · show decodeRawFacts fact' (stepIdx.toNat + 1) = _
    dsimp only [fact']; rw [decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW]
  · show decodeRawScopes scope' st'.cur_depth.toNat = _
    have hcd' : st'.cur_depth = d + 1#32 := rfl
    rw [hcd', hd1Nat]
    dsimp only [scope']
    rw [decodeRawScopes_push hd2Lt, ← hconclW]

public theorem rawOneStepTransition_pop {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx : BitVec 32} {ws : CpcWork} {s : StepRec} {shConcl : BitVec 32}
    {wl : WorkLayout} {workPtr workLen : BitVec 64} {prem0N : Nat}
    (hsAt : c.steps[stepIdx.toNat]? = some s)
    (hstepLtFact : stepIdx.toNat < ws.fact.length)
    (hcdPos : 1 ≤ ws.state.cur_depth.toNat)
    (hscopeBnd : ∀ sc ∈ decodeRawScopes ws.scope ws.state.cur_depth.toNat, sc.1 < stepIdx.toNat)
    (hconclNeNone : shConcl ≠ 0xFFFFFFFF#32)
    (hconclW : s.header.concl = UInt32.ofBitVec shConcl)
    (hstepOp : StepOp.ofUInt16? s.header.opc = some .pop)
    (hflagsZero : s.header.flags = stepFlagNone) (hsFrame : s.frameValidB = true)
    (hconclLtAll : s.header.concl.toNat < allNodes.size)
    (hconclBool : (allNodes[s.header.concl.toNat]'hconclLtAll).sort = .bool)
    (_hpremsOkB : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx.toNat &&
      match (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
      | some (some _) => true | _ => false) = true)
    (hpremsOne : s.prems.size = 1) (hargsEmpty : s.args.size = 0)
    (hprem0Arg : s.prems[0]!.toNat = prem0N)
    (hprem0LtS : prem0N < stepIdx.toNat)
    (hprem0NeNone : ws.fact.getD prem0N 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (htop2Lt : 2 * (ws.state.cur_depth - 1#32).toNat + 1 < ws.scope.length)
    (hprem0LtF : prem0N < ws.fact.length)
    (himpOk : isImpliesNodeB p c (UInt32.ofBitVec shConcl)
      (UInt32.ofBitVec
        (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat]'(Nat.lt_of_succ_lt htop2Lt)))
      (UInt32.ofBitVec (ws.fact[prem0N]'hprem0LtF)) = true) :
    let topD := ws.state.cur_depth - 1#32
    let pushIdx := ws.scope[2 * topD.toNat + 1]'htop2Lt
    let st' := ws.state.set_cur_depth topD
    let fact' := (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).set stepIdx.toNat shConcl
    let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
    let ws' : CpcWork := Ws.Store.set (S := S) (Ws.Store.set (S := S) ws .state st') .fact fact'
    RawOneStepTransition p c allNodes stepIdx.toNat ws ws' := by
  intro topD pushIdx st' fact' S ws'
  refine ⟨s, hsAt, fun R _ => ?_⟩
  have hcdSucc : ws.state.cur_depth.toNat = topD.toNat + 1 := bv32_eq_sub1_succ hcdPos
  let asmTid := ws.scope[2 * topD.toNat]'(Nat.lt_of_succ_lt htop2Lt)
  have hscPop : decodeRawScopes ws.scope ws.state.cur_depth.toNat =
      (pushIdx.toNat, UInt32.ofBitVec asmTid) :: decodeRawScopes ws.scope topD.toNat := by
    rw [hcdSucc]; exact decodeRawScopes_pop htop2Lt
  have hpushLtStep : pushIdx.toNat < stepIdx.toNat :=
    hscopeBnd (pushIdx.toNat, UInt32.ofBitVec asmTid) (by rw [hscPop]; exact List.mem_cons_self ..)
  let bodyTid : TermId := UInt32.ofBitVec (ws.fact[prem0N]'hprem0LtF)
  have hbodyFact : (decodeRawFacts ws.fact stepIdx.toNat)[prem0N]? = some (some bodyTid) :=
    decodeRawFacts_bodyFact hprem0LtS hprem0LtF hprem0NeNone
  have hres : rawResolvePrems? stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat)
      s.prems.toList = some [bodyTid] := by
    rw [array_toList_singleton_of_size1 hpremsOne]
    dsimp only [rawResolvePrems?]
    rw [hprem0Arg, ite_eq_left hprem0LtS, hbodyFact]
  refine ⟨hflagsZero, hsFrame, ⟨hconclLtAll, hconclBool⟩, .pop, [bodyTid], hstepOp, hres, ?_⟩
  refine ⟨pushIdx.toNat, UInt32.ofBitVec asmTid, decodeRawScopes ws.scope topD.toNat, bodyTid,
    hscPop, hpremsOne, hargsEmpty, rfl, by rwa [hconclW], rfl, ?_⟩
  show RawPopFactsUpdated (decodeRawFacts ws.fact stepIdx.toNat)
    (decodeRawFacts fact' (stepIdx.toNat + 1)) pushIdx.toNat stepIdx.toNat s.header.concl
  dsimp only [fact']
  rw [decodeRawFacts_clear_push (Nat.le_of_lt hpushLtStep) hstepLtFact hconclNeNone, ← hconclW]
  exact rawPopFactsUpdated_clear_push (by rw [decodeRawFacts, Array.size_ofFn])
    (Nat.le_of_lt hpushLtStep)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
