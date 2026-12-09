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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Pure `RawStepLoopInv`, Fact/Scope Array, & Step-Header Invariant Bridges (`StepInv`)

Pure algebraic lemmas (`<= std3`, `0` `maxHeartbeats` bumps) shared by `OneStep.lean` and
`Steps.lean`:
1. `decodeRawFacts`, `decodeRawScopes`, `clearPoppedFacts`, and `cpcWork_unfocus3_mem`.
2. Step-header field projections, `StepOp` non-control reduction, `PROB` `assert`/`lemma`
   and `CERT` `step_base` 64-bit pointer offset equations, and `u32` array address lemmas.
3. Pure `RawStepLoopInv` transition theorems for `factOnly`, `PUSH`, and `POP` steps.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. `decodeRawFacts`, `decodeRawScopes`, `clearPoppedFacts`, & `StateLens` Unfocus -/

private theorem list_getD_set_self {α : Type _} (xs : List α) {i : Nat} (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

private theorem list_getD_set_ne {α : Type _} (xs : List α) {i j : Nat} (v d : α)
    (hne : i ≠ j) : (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem list_getD_of_lt {α : Type _} (xs : List α) {i : Nat} (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

public theorem decodeRawFacts_zero (fw : List (BitVec 32)) :
    decodeRawFacts fw 0 = #[] := by
  apply Array.ext (by simp [decodeRawFacts])
  intro i h1 _; exact absurd h1 (Nat.not_lt_zero _)

public theorem decodeRawFacts_getElem? (fw : List (BitVec 32)) (k pf : Nat) (hpf : pf < k) :
    (decodeRawFacts fw k)[pf]? =
      some (if fw.getD pf 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then none
            else some (UInt32.ofBitVec (fw.getD pf 0xFFFFFFFF#32))) := by
  have hsz : pf < (decodeRawFacts fw k).size := by simpa [decodeRawFacts] using hpf
  rw [Array.getElem?_eq_getElem hsz]
  simp [decodeRawFacts]

public theorem decodeRawFacts_push {fw : List (BitVec 32)} {k : Nat} {concl : BitVec 32}
    (hk : k < fw.length) (hconcl : concl ≠ 0xFFFFFFFF#32) :
    decodeRawFacts (fw.set k concl) (k + 1) =
      (decodeRawFacts fw k).push (some (UInt32.ofBitVec concl)) := by
  apply Array.ext (by simp [decodeRawFacts])
  intro i hi1 hi2
  simp only [decodeRawFacts, Array.size_ofFn] at hi1
  rw [Array.getElem_push]
  split
  · next hltSz =>
    have hlt : i < k := by simpa [decodeRawFacts] using hltSz
    simp only [decodeRawFacts, Array.getElem_ofFn]
    rw [list_getD_set_ne fw concl 0xFFFFFFFF#32 (by omega)]
  · next hnotSz =>
    have hnot : ¬ i < k := fun h => hnotSz (by simpa [decodeRawFacts] using h)
    have heq : i = k := by omega
    subst heq
    simp only [decodeRawFacts, Array.getElem_ofFn]
    rw [list_getD_set_self fw concl 0xFFFFFFFF#32 hk]
    simp only [hconcl, ↓reduceIte]

private theorem clearPoppedFacts_loop_spec (i : Nat) (cur : Array (Option TermId)) :
    (clearPoppedFacts.loop i cur).size = cur.size ∧
    ∀ k, k < cur.size →
      (clearPoppedFacts.loop i cur)[k]? =
        some (if i ≤ k then none else cur[k]!) := by
  by_cases hlt : i < cur.size
  · unfold clearPoppedFacts.loop
    simp only [hlt, ↓reduceIte]
    have hsetEq : cur.set! i none = cur.set i none hlt := by
      simp [Array.set!, Array.setIfInBounds, hlt]
    rw [hsetEq]
    have hszSet : (cur.set i none hlt).size = cur.size := Array.size_set hlt
    rcases clearPoppedFacts_loop_spec (i + 1) (cur.set i none hlt) with ⟨hsz, hget⟩
    refine ⟨hsz.trans hszSet, fun k hk => ?_⟩
    rw [hget k (by omega)]
    congr 1
    by_cases hki : k = i
    · rw [hki]
      have hnot : ¬ (i + 1 ≤ i) := by omega
      have hle0 : i ≤ i := Nat.le_refl i
      have hself : (cur.set i none hlt)[i]! = none := by
        rw [getElem!_pos _ i (by omega), Array.getElem_set_self]
      simp only [hnot, hle0, ↓reduceIte, hself]
    · by_cases hle : i ≤ k
      · have hle1 : i + 1 ≤ k := by omega
        simp only [hle, hle1, ↓reduceIte]
      · have hle1 : ¬ (i + 1 ≤ k) := by omega
        have hne : (cur.set i none hlt)[k]! = cur[k]! := by
          rw [getElem!_pos _ k (by omega), getElem!_pos cur k hk,
            Array.getElem_set_ne (pj := hk) (h := Ne.symm hki)]
        simp only [hle, hle1, ↓reduceIte, hne]
  · unfold clearPoppedFacts.loop
    simp only [hlt, ↓reduceIte]
    refine ⟨trivial, fun k hk => ?_⟩
    have hnot : ¬ (i ≤ k) := by omega
    rw [Array.getElem?_eq_getElem hk, getElem!_pos cur k hk]
    simp only [hnot, ↓reduceIte]
termination_by cur.size - i

public theorem decodeRawFacts_clear_push {fw : List (BitVec 32)} {pushIdx k : Nat}
    {concl : BitVec 32} (_hpush : pushIdx ≤ k) (hk : k < fw.length)
    (hconcl : concl ≠ 0xFFFFFFFF#32) :
    decodeRawFacts ((clearFactsRange fw pushIdx k).set k concl) (k + 1) =
      (clearPoppedFacts (decodeRawFacts fw k) pushIdx).push (some (UInt32.ofBitVec concl)) := by
  have hcfLen : (clearFactsRange fw pushIdx k).length = fw.length := by simp [clearFactsRange]
  rw [decodeRawFacts_push (by omega) hconcl]
  congr 1
  unfold clearPoppedFacts
  rcases clearPoppedFacts_loop_spec pushIdx (decodeRawFacts fw k) with ⟨hsz, hget⟩
  have hszK : (decodeRawFacts fw k).size = k := by simp [decodeRawFacts]
  apply Array.ext (by rw [hsz]; simp [decodeRawFacts])
  intro j hj1 hj2
  simp only [decodeRawFacts, Array.size_ofFn] at hj1
  have hjK : j < (decodeRawFacts fw k).size := by omega
  have hopt := hget j hjK
  rw [Array.getElem?_eq_getElem hj2, getElem!_pos _ j hjK] at hopt
  rw [Option.some.inj hopt]
  simp only [decodeRawFacts, Array.getElem_ofFn]
  have hjFw : j < fw.length := by omega
  have hgdCf : (clearFactsRange fw pushIdx k).getD j 0xFFFFFFFF#32 =
      if pushIdx ≤ j then 0xFFFFFFFF#32 else fw[j] := by
    rw [list_getD_of_lt _ _ (by omega)]
    simp only [clearFactsRange, List.getElem_ofFn, hj1, and_true]
  rw [hgdCf, list_getD_of_lt fw 0xFFFFFFFF#32 hjFw]
  by_cases hle : pushIdx ≤ j <;> simp only [hle, ↓reduceIte]

public theorem decodeRawScopes_length (sw : List (BitVec 32)) :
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
    rw [decodeRawScopes_succ, decodeRawScopes_succ,
      list_getD_set_ne sw v 0#32 (by omega),
      list_getD_set_ne sw v 0#32 (by omega),
      decodeRawScopes_set_above sw v d (by omega)]

public theorem decodeRawScopes_push {sw : List (BitVec 32)} {d : Nat}
    {concl stepIdx : BitVec 32} (hbnd : 2 * d + 1 < sw.length) :
    decodeRawScopes ((sw.set (2 * d) concl).set (2 * d + 1) stepIdx) (d + 1) =
      (stepIdx.toNat, UInt32.ofBitVec concl) :: decodeRawScopes sw d := by
  have hlen1 : (sw.set (2 * d) concl).length = sw.length := List.length_set
  rw [decodeRawScopes_succ,
    list_getD_set_self (sw.set (2 * d) concl) stepIdx 0#32 (by omega),
    list_getD_set_ne (sw.set (2 * d) concl) stepIdx 0#32 (by omega),
    list_getD_set_self sw concl 0#32 (by omega),
    decodeRawScopes_set_above (sw.set (2 * d) concl) stepIdx d (by omega),
    decodeRawScopes_set_above sw concl d (Nat.le_refl _)]

public theorem decodeRawScopes_pop {sw : List (BitVec 32)} {topD : Nat}
    (hbnd : 2 * topD + 1 < sw.length) :
    decodeRawScopes sw (topD + 1) =
      ((sw[2 * topD + 1]'hbnd).toNat,
       UInt32.ofBitVec (sw[2 * topD]'(by omega))) :: decodeRawScopes sw topD := by
  rw [decodeRawScopes_succ, list_getD_of_lt sw 0#32 hbnd,
    list_getD_of_lt sw 0#32 (by omega)]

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
  simp only [↓reduceIte] at hnid ⊢
  by_cases hlt : nid < (probHdrAt in0).toWire.nNodes.toNat
  · rw [rawNodeRec_cert_irrel hlt]
    have h1 := hv.1.2.2.2.1 nid hlt
    have hs : (rawNodeRec in0 [] nid).sort_id.toNat < (probHdrAt in0).toWire.nSorts.toNat := by
      simpa [RawOneNodeOk, rawSortBound] using h1.1
    omega
  · have hk : nid - (probHdrAt in0).toWire.nNodes.toNat <
        (certHdrAt cert).toWire.nNodesX.toNat := by omega
    have h1 := hv.2.2.2.2.2.2.2 (nid - (probHdrAt in0).toWire.nNodes.toNat) hk
    have hidx : (probHdrAt in0).toWire.nNodes.toNat +
        (nid - (probHdrAt in0).toWire.nNodes.toNat) = nid := by omega
    simp only [↓reduceIte, hidx] at h1
    simpa [RawOneNodeOk, rawSortBound] using h1.1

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
      have := sh.opc_flags.isLt; omega
    constructor
    · intro h0
      apply UInt16.toNat_inj.mp
      rw [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
      have h0n : (sh.opc_flags >>> 16).toNat = 0 := by rw [h0]; rfl
      rw [BitVec.toNat_ushiftRight] at h0n
      change (sh.opc_flags.toNat >>> 16) % 65536 = 0
      rw [h0n]
    · intro h0
      apply BitVec.eq_of_toNat_eq
      have htn := congrArg UInt16.toNat h0
      rw [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec] at htn
      change (sh.opc_flags.toNat >>> 16) % 65536 = 0 at htn
      change (sh.opc_flags >>> 16).toNat = 0
      rw [BitVec.toNat_ushiftRight] at hshLt ⊢
      omega
  exact ⟨hopcU, hopcN, hfl, rfl, rfl, rfl⟩

public theorem stepOp_toUInt16_of_ofUInt16? {u : UInt16} {op : StepOp}
    (h : StepOp.ofUInt16? u = some op) : op.toUInt16 = u :=
  toUInt16_of_stepOpOfUInt16? h

private theorem premsOk_not_bad {stepIdx : Nat} {facts : Array (Option TermId)} {s : StepRec}
    (hpremsOk : (s.prems.toList.all fun pf =>
      pf.toNat < stepIdx &&
      match facts[pf.toNat]? with
      | some (some _) => true
      | _ => false) = true)
    {p : FactId → Bool}
    (hp : ∀ pf, p pf = (decide (pf.toNat < stepIdx) &&
      match facts[pf.toNat]? with
      | some (some _) => true
      | _ => false))
    (hbad : (!s.prems.toList.all p) = true) : False := by
  rw [Bool.not_eq_true', List.all_eq_false] at hbad
  rcases hbad with ⟨pf, hpf, hf⟩
  rw [hp pf] at hf
  have ht := List.all_eq_true.mp hpremsOk pf hpf
  cases hget : facts[pf.toNat]? with
  | none => rw [hget] at ht; simp at ht
  | some o => cases o <;> rw [hget] at ht hf <;> simp at ht hf <;> omega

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
  conv => lhs; unfold validateCertStepsLoop
  simp only [hstepOp, hflags, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hframe, Bool.not_true, hconclLt, ↓reduceDIte, hbool]
  split
  · next hbad =>
    exact False.elim (premsOk_not_bad hpremsOk
      (fun pf => by cases facts[pf.toNat]? with | none => rfl | some o => cases o <;> rfl) hbad)
  · subst hscEmpty
    simp only [List.isEmpty_nil, Bool.not_true, hpremsEmpty, bne_self_eq_false,
      hargsOne, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hslotArg, hslotLt, ↓reduceDIte, hassMatch, Bool.true_and]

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
  conv => lhs; unfold validateCertStepsLoop
  simp only [hstepOp, hflags, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hframe, Bool.not_true, hconclLt, ↓reduceDIte, hbool]
  split
  · next hbad =>
    exact False.elim (premsOk_not_bad hpremsOk
      (fun pf => by cases facts[pf.toNat]? with | none => rfl | some o => cases o <;> rfl) hbad)
  · simp only [hpremsEmpty, bne_self_eq_false, hargsOne, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hslotArg, hslotLt, ↓reduceDIte, hlemMatch, Bool.true_and]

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
  conv => lhs; unfold validateCertStepsLoop
  simp only [hstepOp, hflags, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hframe, Bool.not_true, hconclLt, ↓reduceDIte, hbool]
  split
  · next hbad =>
    exact False.elim (premsOk_not_bad hpremsOk
      (fun pf => by cases facts[pf.toNat]? with | none => rfl | some o => cases o <;> rfl) hbad)
  · rcases hnotCtrl with ⟨h1, h2, h3, h4⟩
    cases stepOp <;>
      first
      | rfl
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact absurd rfl h4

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
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  rw [← hpHdr] at hpb
  rcases hpb with ⟨_, _, _, hpool, _, _, hlit, hass, hass4, _, hlem, hlem4, _, _, htotLe⟩
  have hns : (probHdrAt in0).n_sorts.toNat = p.header.nSorts.toNat := by rw [hpHdr]; rfl
  have hny : (probHdrAt in0).n_syms.toNat = p.header.nSyms.toNat := by rw [hpHdr]; rfl
  have hnn : (probHdrAt in0).n_nodes.toNat = p.header.nNodes.toNat := by rw [hpHdr]; rfl
  have hnp : (probHdrAt in0).n_pool.toNat = p.header.nPool.toNat := by rw [hpHdr]; rfl
  have hnl : (probHdrAt in0).n_lit.toNat = p.header.nLit.toNat := by rw [hpHdr]; rfl
  have hna : (probHdrAt in0).n_asserts.toNat = p.header.nAsserts.toNat := by rw [hpHdr]; rfl
  have hpoolBv :
      (64#64 + ((BitVec.setWidth 64 (probHdrAt in0).n_sorts +
        BitVec.setWidth 64 (probHdrAt in0).n_syms +
        BitVec.setWidth 64 (probHdrAt in0).n_nodes) <<< (4 : Nat))) =
      BitVec.ofNat 64 p.header.layout.poolOff := by
    change (64 : Val i64) +
      ((BitVec.setWidth 64 (probHdrAt in0).n_sorts +
        BitVec.setWidth 64 (probHdrAt in0).n_syms +
        BitVec.setWidth 64 (probHdrAt in0).n_nodes) <<< (4 : Val i64)) = _
    rw [bv64_hdr_off3_eq, hns, hny, hnn, ← hpool]
  have hpBnd : p.header.layout.poolOff < 2 ^ 38 := by
    have := p.header.nSorts.toBitVec.isLt
    have := p.header.nSyms.toBitVec.isLt
    have := p.header.nNodes.toBitVec.isLt
    omega
  have hlitBv :
      (((BitVec.ofNat 64 p.header.layout.poolOff +
        (BitVec.setWidth 64 (probHdrAt in0).n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 p.header.layout.litOff := by
    have h1 := bv64_align8_add_shl2 (off := p.header.layout.poolOff)
      (n := (probHdrAt in0).n_pool) (by omega)
    rwa [hnp, ← hlit] at h1
  have hlBnd : p.header.layout.litOff < 2 ^ 39 := by
    have := p.header.nPool.toBitVec.isLt
    rw [hlit]; unfold Wire.align8; omega
  have hassBv :
      BitVec.ofNat 64 p.header.layout.litOff +
        (BitVec.setWidth 64 (probHdrAt in0).n_lit <<< (3 : Nat)) =
      BitVec.ofNat 64 p.header.layout.assertOff := by
    change BitVec.ofNat 64 p.header.layout.litOff +
      (BitVec.setWidth 64 (probHdrAt in0).n_lit <<< 3#64) = _
    have := p.header.nLit.toBitVec.isLt
    rw [bv32_sw64_shl3_eq, hnl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), hass, bv64_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have haBnd : p.header.layout.assertOff < 2 ^ 39 + 2 ^ 36 := by
    have := p.header.nLit.toBitVec.isLt; omega
  have hlemBv :
      (((BitVec.ofNat 64 p.header.layout.assertOff +
        (BitVec.setWidth 64 (probHdrAt in0).n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 p.header.layout.lemmaOff := by
    have h1 := bv64_align8_add_shl2 (off := p.header.layout.assertOff)
      (n := (probHdrAt in0).n_asserts) (by omega)
    rwa [hna, ← hlem] at h1
  rw [hpoolBv, hlitBv, hassBv, hlemBv]
  exact ⟨rfl, rfl, hass4, hlem4, by omega, by omega⟩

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
  have hcb := certLayout_bounds hcf
  dsimp only at hcb
  rw [← hcHdr] at hcb
  rcases hcb with ⟨_, _, _, hpool, _, _, hlit, hstep, _, _, _, _, _, _⟩
  have hns : (certHdrAt cert).n_sorts_x.toNat = c.header.nSortsX.toNat := by rw [hcHdr]; rfl
  have hny : (certHdrAt cert).n_syms_x.toNat = c.header.nSymsX.toNat := by rw [hcHdr]; rfl
  have hnn : (certHdrAt cert).n_nodes_x.toNat = c.header.nNodesX.toNat := by rw [hcHdr]; rfl
  have hnp : (certHdrAt cert).n_pool_x.toNat = c.header.nPoolX.toNat := by rw [hcHdr]; rfl
  have hnl : (certHdrAt cert).n_lit_x.toNat = c.header.nLitX.toNat := by rw [hcHdr]; rfl
  have hpoolBv :
      (64#64 + ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
        BitVec.setWidth 64 (certHdrAt cert).n_syms_x +
        BitVec.setWidth 64 (certHdrAt cert).n_nodes_x) <<< (4 : Nat))) =
      BitVec.ofNat 64 c.header.layout.poolXOff := by
    change (64 : Val i64) +
      ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
        BitVec.setWidth 64 (certHdrAt cert).n_syms_x +
        BitVec.setWidth 64 (certHdrAt cert).n_nodes_x) <<< (4 : Val i64)) = _
    rw [bv64_hdr_off3_eq, hns, hny, hnn, ← hpool]
  have hpBnd : c.header.layout.poolXOff < 2 ^ 38 := by
    have := c.header.nSortsX.toBitVec.isLt
    have := c.header.nSymsX.toBitVec.isLt
    have := c.header.nNodesX.toBitVec.isLt
    omega
  have hlitBv :
      (((BitVec.ofNat 64 c.header.layout.poolXOff +
        (BitVec.setWidth 64 (certHdrAt cert).n_pool_x <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 c.header.layout.litXOff := by
    have h1 := bv64_align8_add_shl2 (off := c.header.layout.poolXOff)
      (n := (certHdrAt cert).n_pool_x) (by omega)
    rwa [hnp, ← hlit] at h1
  have hlBnd : c.header.layout.litXOff < 2 ^ 39 := by
    have := c.header.nPoolX.toBitVec.isLt
    rw [hlit]; unfold Wire.align8; omega
  intro certPtr
  rw [hpoolBv, hlitBv, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 c.header.layout.litXOff +
    (BitVec.setWidth 64 (certHdrAt cert).n_lit_x <<< 3#64) = _
  have := c.header.nLitX.toBitVec.isLt
  rw [bv32_sw64_shl3_eq, hnl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
    bv64_ofNat_toNat_of_lt (by omega), hstep, bv64_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

public theorem u32_idx_addr (base : BitVec 64) (idx : BitVec 32) :
    base + BitVec.setWidth 64 idx * (4 : Val i64) =
      base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  change base + BitVec.setWidth 64 idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat)
  congr 1
  have := idx.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
    bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

public theorem scope_even_addr (base : BitVec 64) (d : BitVec 32) :
    base + (BitVec.setWidth 64 d <<< (1 : Val i64)) * (4 : Val i64) =
      base + BitVec.ofNat 64 (i32.bytes * (2 * d.toNat)) := by
  change base + (BitVec.setWidth 64 d <<< 1#64) * 4#64 =
    base + BitVec.ofNat 64 (4 * (2 * d.toNat))
  congr 1
  have hdLt : d.toNat < 2 ^ 32 := d.isLt
  have hsh : (BitVec.setWidth 64 d <<< 1#64).toNat = 2 * d.toNat := by
    rw [BitVec.shiftLeft_eq', show (1#64 : BitVec 64).toNat = 1 from rfl,
      BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hsh, show (4#64 : BitVec 64).toNat = 4 from rfl,
    bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem scope_odd_addr (base : BitVec 64) (d : BitVec 32) :
    base + ((BitVec.setWidth 64 d <<< (1 : Val i64)) + (1 : Val i64)) * (4 : Val i64) =
      base + BitVec.ofNat 64 (i32.bytes * (2 * d.toNat + 1)) := by
  change base + ((BitVec.setWidth 64 d <<< 1#64) + 1#64) * 4#64 =
    base + BitVec.ofNat 64 (4 * (2 * d.toNat + 1))
  congr 1
  have hdLt : d.toNat < 2 ^ 32 := d.isLt
  have hsh : (BitVec.setWidth 64 d <<< 1#64).toNat = 2 * d.toNat := by
    rw [BitVec.shiftLeft_eq', show (1#64 : BitVec 64).toNat = 1 from rfl,
      BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv64_add_toNat (by
      rw [hsh, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
    hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 3. Pure `RawStepLoopInv` Transition Lemmas (`factOnly`, `push`, `pop`) -/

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
  have hjSz : j < s.prems.size := by simpa using hjL
  rw [Array.getElem_toList hjL] at hgetJ; subst hgetJ
  have hnEq : s.header.nPrem.toNat = nPrem.toNat := by rw [hnPremW]; rfl
  have hjN : j < nPrem.toNat := by omega
  rcases hpremsRaw j hjN with ⟨hpfLt, hpfNe⟩
  have hpfEq : s.prems[j].toNat = u32AtBytes cert (stepOff / 4 + pos + 4 + j) := by
    rw [hpremAt j hjSz, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  rw [hpfEq, decodeRawFacts_getElem? fw stepIdx _ hpfLt]
  have hneF := eq_false (show fw.getD (u32AtBytes cert (stepOff / 4 + pos + 4 + j)) 0xFFFFFFFF#32 =
    0xFFFFFFFF#32 → False from hpfNe)
  simp only [hpfLt, decide_true, hneF, ↓reduceIte, Bool.true_and]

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
  have hwsSt : ws'.state = ws.state := rfl
  have hwsF : ws'.fact = ws.fact.set stepIdx shConcl := rfl
  have hwsSc : ws'.scope = ws.scope := rfl
  have hwsMk : ws'.mark = ws.mark := rfl
  rcases hinv with ⟨_, hcurLeMax, hstEq, hfactLen, hscopeLen, hmarkLen, hmarkTake,
    hfactBnd, hscopeBnd, _, _, hloopImp⟩
  unfold RawStepLoopInv
  rw [hwsSt, hwsF, hwsSc, hwsMk]
  refine ⟨by omega, hcurLeMax, hstEq, by rw [List.length_set, hfactLen],
    hscopeLen, hmarkLen, hmarkTake, ?_,
    fun sc hsc => Nat.lt_trans (hscopeBnd sc hsc) (Nat.lt_succ_self _),
    hnextPosEnc, hwalkNext, ?_⟩
  · intro j hj hne
    by_cases hjs : j = stepIdx
    · rw [hjs, list_getD_set_self ws.fact shConcl 0xFFFFFFFF#32 hstepLtFact]
      exact hconclLt
    · rw [list_getD_set_ne ws.fact shConcl 0xFFFFFFFF#32 (Ne.symm hjs)] at hne ⊢
      exact hfactBnd j (by omega) hne
  · intro hnextLoop
    apply hloopImp
    rw [hdrop, hstepEval]
    rwa [decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW] at hnextLoop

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
  have hwsSt : ws'.state = st' := rfl
  have hwsF : ws'.fact = fact' := rfl
  have hwsSc : ws'.scope = scope' := rfl
  have hwsMk : ws'.mark = ws.mark := rfl
  rcases hinv with ⟨_, _, hstEq, hfactLen, hscopeLen, hmarkLen, hmarkTake,
    hfactBnd, hscopeBnd, _, _, hloopImp⟩
  let d1 : BitVec 32 := d + 1#32
  have hmdLt : c.header.maxDepth.toNat < 2 ^ 32 := c.header.maxDepth.toBitVec.isLt
  have hdLtN : d.toNat < c.header.maxDepth.toNat := hdLtMax
  have hd1Nat : d1.toNat = d.toNat + 1 := by
    change (d + 1#32).toNat = d.toNat + 1
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hd2Lt : 2 * d.toNat + 1 < ws.scope.length := by rw [hscopeLen]; omega
  have hst'Eq :
      st' = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c d1 := by
    dsimp only [st', d1, d]; rw [hstEq]; rfl
  have hst'Cd : st'.cur_depth = d1 := by rw [hst'Eq]; rfl
  unfold RawStepLoopInv
  rw [hwsSt, hwsF, hwsSc, hwsMk, hst'Cd]
  refine ⟨by omega, by rw [hd1Nat]; omega, hst'Eq,
    by dsimp only [fact']; rw [List.length_set, hfactLen],
    by dsimp only [scope']; rw [List.length_set, List.length_set, hscopeLen],
    hmarkLen, hmarkTake, ?_, ?_, hnextPosEnc, hwalkNext, ?_⟩
  · intro j hj hne
    dsimp only [fact'] at hne ⊢
    by_cases hjs : j = stepIdx.toNat
    · rw [hjs, list_getD_set_self ws.fact shConcl 0xFFFFFFFF#32 hstepLtFact]
      exact hconclLt
    · rw [list_getD_set_ne ws.fact shConcl 0xFFFFFFFF#32 (Ne.symm hjs)] at hne ⊢
      exact hfactBnd j (by omega) hne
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
      rw [List.length_cons, decodeRawScopes_length]; omega
    conv => lhs; unfold validateCertStepsLoop
    simp only [hstepOp, hflagsZero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hsFrame, Bool.not_true, hconclLtAll, ↓reduceDIte, hconclBool]
    split
    · next hbad =>
      exact False.elim (premsOk_not_bad hpremsOkB
        (fun pf => by
          cases (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
          | none => rfl | some o => cases o <;> rfl) hbad)
    · simp only [hpremsEmpty, bne_self_eq_false, hargsEmpty, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hlenSc, decide_true, Bool.true_and]
      exact hnextLoop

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
      (UInt32.ofBitVec (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat]'(by omega)))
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
  have hwsSt : ws'.state = st' := rfl
  have hwsF : ws'.fact = fact' := rfl
  have hwsSc : ws'.scope = ws.scope := rfl
  have hwsMk : ws'.mark = ws.mark := rfl
  rcases hinv with ⟨_, hcurLeMax, hstEq, hfactLen, hscopeLen, hmarkLen, hmarkTake,
    hfactBnd, hscopeBnd, _, _, hloopImp⟩
  have htopDNat : topD.toNat = ws.state.cur_depth.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcdPos)
  have hcdSucc : ws.state.cur_depth.toNat = topD.toNat + 1 := by omega
  have htop2Lt' : 2 * topD.toNat + 1 < ws.scope.length := htop2Lt
  let asmTid := ws.scope[2 * topD.toNat]'(by omega)
  have hscPop : decodeRawScopes ws.scope ws.state.cur_depth.toNat =
      (pushIdx.toNat, UInt32.ofBitVec asmTid) :: decodeRawScopes ws.scope topD.toNat := by
    rw [hcdSucc]; exact decodeRawScopes_pop htop2Lt
  have hpushLtStep : pushIdx.toNat < stepIdx.toNat :=
    hscopeBnd (pushIdx.toNat, UInt32.ofBitVec asmTid) (by rw [hscPop]; exact List.mem_cons_self ..)
  have hcfLen :
      (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).length = ws.fact.length := by
    simp [clearFactsRange]
  have hst'Eq :
      st' = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c topD := by
    dsimp only [st']; rw [hstEq]; rfl
  have hst'Cd : st'.cur_depth = topD := by rw [hst'Eq]; rfl
  unfold RawStepLoopInv
  rw [hwsSt, hwsF, hwsSc, hwsMk, hst'Cd]
  refine ⟨by omega, by omega, hst'Eq,
    by dsimp only [fact']; rw [List.length_set, hcfLen, hfactLen],
    hscopeLen, hmarkLen, hmarkTake, ?_, ?_, hnextPosEnc, hwalkNext, ?_⟩
  · intro j hj hne
    dsimp only [fact'] at hne ⊢
    by_cases hjs : j = stepIdx.toNat
    · rw [hjs, list_getD_set_self _ shConcl 0xFFFFFFFF#32 (by rw [hcfLen]; exact hstepLtFact)]
      exact hconclLt
    · have hjLtS : j < stepIdx.toNat := by omega
      have hjLtCf : j < (clearFactsRange ws.fact pushIdx.toNat stepIdx.toNat).length := by
        rw [hcfLen]; omega
      rw [list_getD_set_ne _ shConcl 0xFFFFFFFF#32 (Ne.symm hjs),
        list_getD_of_lt _ 0xFFFFFFFF#32 hjLtCf] at hne ⊢
      simp only [clearFactsRange, List.getElem_ofFn, hjLtS, and_true] at hne ⊢
      by_cases hle : pushIdx.toNat ≤ j
      · simp only [hle, ↓reduceIte, ne_eq, not_true_eq_false] at hne
      · simp only [hle, ↓reduceIte] at hne ⊢
        rw [← list_getD_of_lt ws.fact 0xFFFFFFFF#32 (by omega)] at hne ⊢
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
    have hbodyFact : (decodeRawFacts ws.fact stepIdx.toNat)[prem0N]? =
        some (some (UInt32.ofBitVec (ws.fact[prem0N]'hprem0LtF))) := by
      rw [decodeRawFacts_getElem? ws.fact stepIdx.toNat prem0N hprem0LtS,
        list_getD_of_lt ws.fact 0xFFFFFFFF#32 hprem0LtF]
      have hneF : ws.fact[prem0N]'hprem0LtF ≠ 0xFFFFFFFF#32 := by
        rwa [list_getD_of_lt ws.fact 0xFFFFFFFF#32 hprem0LtF] at hprem0NeNone
      simp only [hneF, ↓reduceIte]
    rw [← hconclW] at himpOk
    conv => lhs; unfold validateCertStepsLoop
    simp only [hstepOp, hflagsZero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hsFrame, Bool.not_true, hconclLtAll, ↓reduceDIte, hconclBool]
    split
    · next hbad =>
      exact False.elim (premsOk_not_bad hpremsOkB
        (fun pf => by
          cases (decodeRawFacts ws.fact stepIdx.toNat)[pf.toNat]? with
          | none => rfl | some o => cases o <;> rfl) hbad)
    · rw [hscPop, hprem0Arg, hbodyFact]
      dsimp only [asmTid, topD] at himpOk ⊢
      simp only [hpremsOne, bne_self_eq_false, hargsEmpty, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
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
        simp only [hlt, ↓reduceIte, hget, htids]

public theorem rawPopFactsUpdated_clear_push {facts : Array (Option TermId)}
    {pushIdx stepIdx : Nat} {concl : TermId}
    (hsz : facts.size = stepIdx) (hle : pushIdx ≤ stepIdx) :
    RawPopFactsUpdated facts ((clearPoppedFacts facts pushIdx).push (some concl))
      pushIdx stepIdx concl := by
  have hcl := clearPoppedFacts_loop_spec pushIdx facts
  have hszCl : (clearPoppedFacts facts pushIdx).size = stepIdx := hcl.1.trans hsz
  refine ⟨by rw [Array.size_push, hszCl], ?_, ?_, ?_⟩
  · rw [← hszCl, Array.getElem?_push_size]
  · intro j hj
    have hjLt : j < (clearPoppedFacts facts pushIdx).size := by omega
    rw [Array.getElem?_push_lt hjLt, ← Array.getElem?_eq_getElem hjLt]
    change (clearPoppedFacts.loop pushIdx facts)[j]? = facts[j]?
    rw [hcl.2 j (by omega)]
    have hnot : ¬ (pushIdx ≤ j) := by omega
    simp only [hnot, ↓reduceIte]
    have hjF : j < facts.size := by omega
    rw [Array.getElem?_eq_getElem hjF, getElem!_pos facts j hjF]
  · intro j hlo hhi
    have hjLt : j < (clearPoppedFacts facts pushIdx).size := by omega
    rw [Array.getElem?_push_lt hjLt, ← Array.getElem?_eq_getElem hjLt]
    change (clearPoppedFacts.loop pushIdx facts)[j]? = some none
    rw [hcl.2 j (by omega)]
    simp only [hlo, ↓reduceIte]

private theorem array_toList_singleton_of_size1 {α : Type} [Inhabited α] {a : Array α}
    (h1 : a.size = 1) : a.toList = [a[0]!] := by
  have hlen : a.toList.length = 1 := by simpa using h1
  cases hL : a.toList with
  | nil => rw [hL] at hlen; simp at hlen
  | cons x xs =>
    rw [hL] at hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_cons] at hlen; omega)
    subst hxs
    have h0 : a[0]! = x := by
      have h0lt : 0 < a.size := by omega
      rw [getElem!_pos a 0 h0lt, ← Array.getElem_toList (h := h0lt)]
      simp [hL]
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
    hslotArg ▸ hslotLtA, by simpa [hslotArg] using hassMatch⟩, ?_, rfl⟩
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
    hslotArg ▸ hslotLtL, by simpa [hslotArg] using hlemMatch⟩, ?_, rfl⟩
  show decodeRawFacts (ws.fact.set stepIdx.toNat shConcl) (stepIdx.toNat + 1) = _
  rw [decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW]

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
  have hPush : decodeRawFacts (ws.fact.set stepIdx.toNat shConcl) (stepIdx.toNat + 1) =
      (decodeRawFacts ws.fact stepIdx.toNat).push (some s.header.concl) := by
    rw [decodeRawFacts_push hstepLtFact hconclNeNone, ← hconclW]
  refine ⟨hflagsZero, hsFrame, ⟨hconclLtAll, hconclBool⟩, stepOp, premTerms, hstepOp, hres, ?_⟩
  cases stepOp with
  | assume => exact absurd rfl hnotCtrl.1
  | lemma => exact absurd rfl hnotCtrl.2.1
  | push => exact absurd rfl hnotCtrl.2.2.1
  | pop => exact absurd rfl hnotCtrl.2.2.2
  | _ => exact ⟨hRf, hPush, rfl⟩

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
  have hmdLt : c.header.maxDepth.toNat < 2 ^ 32 := c.header.maxDepth.toBitVec.isLt
  have hdLtN : d.toNat < c.header.maxDepth.toNat := hdLtMax
  have hd1Nat : (d + 1#32).toNat = d.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hd2Lt : 2 * d.toNat + 1 < ws.scope.length := by omega
  refine ⟨hflagsZero, hsFrame, ⟨hconclLtAll, hconclBool⟩, .push, premTerms, hstepOp, hres, ?_⟩
  refine ⟨hpremsEmpty, hargsEmpty, by rw [decodeRawScopes_length]; omega, ?_, ?_⟩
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
      (UInt32.ofBitVec (ws.scope[2 * (ws.state.cur_depth - 1#32).toNat]'(by omega)))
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
  have htopDNat : topD.toNat = ws.state.cur_depth.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcdPos)
  have hcdSucc : ws.state.cur_depth.toNat = topD.toNat + 1 := by omega
  have htop2Lt' : 2 * topD.toNat + 1 < ws.scope.length := htop2Lt
  let asmTid := ws.scope[2 * topD.toNat]'(by omega)
  have hscPop : decodeRawScopes ws.scope ws.state.cur_depth.toNat =
      (pushIdx.toNat, UInt32.ofBitVec asmTid) :: decodeRawScopes ws.scope topD.toNat := by
    rw [hcdSucc]; exact decodeRawScopes_pop htop2Lt
  have hpushLtStep : pushIdx.toNat < stepIdx.toNat :=
    hscopeBnd (pushIdx.toNat, UInt32.ofBitVec asmTid) (by rw [hscPop]; exact List.mem_cons_self ..)
  let bodyTid : TermId := UInt32.ofBitVec (ws.fact[prem0N]'hprem0LtF)
  have hbodyFact : (decodeRawFacts ws.fact stepIdx.toNat)[prem0N]? = some (some bodyTid) := by
    rw [decodeRawFacts_getElem? ws.fact stepIdx.toNat prem0N hprem0LtS,
      list_getD_of_lt ws.fact 0xFFFFFFFF#32 hprem0LtF]
    have hneF : ws.fact[prem0N]'hprem0LtF ≠ 0xFFFFFFFF#32 := by
      rwa [list_getD_of_lt ws.fact 0xFFFFFFFF#32 hprem0LtF] at hprem0NeNone
    simp only [hneF, ↓reduceIte, bodyTid]
  have hres : rawResolvePrems? stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat)
      s.prems.toList = some [bodyTid] := by
    rw [array_toList_singleton_of_size1 hpremsOne]
    dsimp only [rawResolvePrems?]
    simp only [hprem0Arg, hprem0LtS, ↓reduceIte, hbodyFact]
  refine ⟨hflagsZero, hsFrame, ⟨hconclLtAll, hconclBool⟩, .pop, [bodyTid], hstepOp, hres, ?_⟩
  refine ⟨pushIdx.toNat, UInt32.ofBitVec asmTid, decodeRawScopes ws.scope topD.toNat, bodyTid,
    hscPop, hpremsOne, hargsEmpty, rfl, by rwa [hconclW], rfl, ?_⟩
  show RawPopFactsUpdated (decodeRawFacts ws.fact stepIdx.toNat)
    (decodeRawFacts fact' (stepIdx.toNat + 1)) pushIdx.toNat stepIdx.toNat s.header.concl
  dsimp only [fact']
  rw [decodeRawFacts_clear_push (Nat.le_of_lt hpushLtStep) hstepLtFact hconclNeNone, ← hconclW]
  exact rawPopFactsUpdated_clear_push (by simp [decodeRawFacts]) (Nat.le_of_lt hpushLtStep)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
