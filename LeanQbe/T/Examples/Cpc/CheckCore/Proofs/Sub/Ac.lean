/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Shared `AC01` Sub-Checker WP Proofs (`Cpc.CheckCore.Proofs.Sub.Ac`)

FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`, `0` `maxHeartbeats`
overrides) for `cpc_ac_match_rpn` and `cpc_check_sub_ac` in `Cpc.CheckCore.Src.SubAcCrpLia`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap Lean.Grind LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure `u32` Byte-Slice & `AC` RPN Stack Lemmas -/

private theorem auxRd32_toBytes4_ac (w : BitVec 32) :
    auxRd32 (Int.toBytes 4 w.toInt) 0 = BitVec.setWidth 64 w := by
  apply BitVec.eq_of_toNat_eq
  rw [show (0 : Nat) = 4 * 0 from rfl, auxRd32_eq_u32AtBytes, BitVec.toNat_setWidth,
    ← toNat_ofInt32_ofBytes_take4_zero_eq, List.take_of_length_le (by simp [Int.toBytes_length]),
    ofBytes_toBytes, show 8 * 4 = 32 from rfl]
  have hw := w.isLt
  have htake : w.toInt.take 32 = (w.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]; cases w.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [↓reduceIte]
      change ((w.toNat : Int) - 4294967296) % 4294967296 = _
      rw [Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [htake, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (Nat.lt_trans hw (by decide))]

private theorem auxRd32_bytesOf_i32_at :
    ∀ (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length),
      auxRd32 (bytesOf (t := i32) ws) (4 * i) = BitVec.setWidth 64 (ws[i]'hi)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd32 (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest) 0 = BitVec.setWidth 64 w
    have htk : (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest).take 4 =
        Int.toBytes 4 w.toInt := List.take_left' (Int.toBytes_length 4 w.toInt)
    rw [← auxRd32_take (n := 4) (by omega), htk]; exact auxRd32_toBytes4_ac w
  | w :: rest, i + 1, hi => by
    change auxRd32 (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest) (4 * (i + 1)) = _
    rw [show 4 * (i + 1) = 4 + 4 * i by omega, ← auxRd32_drop,
      List.drop_left' (Int.toBytes_length 4 w.toInt)]
    exact auxRd32_bytesOf_i32_at rest i (Nat.lt_of_succ_lt_succ hi)

private theorem auxRd32_slice_i32 {cert : List UInt8} {off : Nat} {ws : List (BitVec 32)}
    (_hbnd : off + 4 * ws.length ≤ cert.length)
    (hbs : bytesOf (t := i32) ws = (cert.drop off).take (4 * ws.length))
    {i : Nat} (hi : i < ws.length) :
    auxRd32 cert (off + 4 * i) = BitVec.setWidth 64 (ws[i]'hi) := by
  rw [← auxRd32_drop, ← auxRd32_take (n := 4 * ws.length) (by omega), ← hbs]
  exact auxRd32_bytesOf_i32_at ws i hi

private theorem bytesOf32_inj {w1 w2 : List (BitVec 32)}
    (h : bytesOf (t := i32) w1 = bytesOf (t := i32) w2) : w1 = w2 := by
  have hlen : w1.length = w2.length := by
    have h1 := congrArg List.length h
    have hl1 : (bytesOf (t := i32) w1).length = 4 * w1.length := by
      simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) w1
    have hl2 : (bytesOf (t := i32) w2).length = 4 * w2.length := by
      simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) w2
    omega
  apply List.ext_getElem hlen; intro k hk1 hk2
  have hr1 := auxRd32_bytesOf_i32_at w1 k hk1
  have hr2 := auxRd32_bytesOf_i32_at w2 k hk2
  rw [h] at hr1
  have heq64 : BitVec.setWidth 64 (w1[k]'hk1) = BitVec.setWidth 64 (w2[k]'hk2) := hr1.symm.trans hr2
  exact BitVec.eq_of_toNat_eq (by
    have h1 := congrArg BitVec.toNat heq64
    rwa [bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h1)

private theorem bytesOf32_subslice {cert : List UInt8} {baseOff : Nat} {ps : List (BitVec 32)}
    (_hbnd : baseOff + 4 * ps.length ≤ cert.length)
    (hbs : bytesOf (t := i32) ps = (cert.drop baseOff).take (4 * ps.length))
    (lo cnt : Nat) (hle : lo + cnt ≤ ps.length) :
    let sub := (ps.drop lo).take cnt
    sub.length = cnt ∧
    bytesOf (t := i32) sub = (cert.drop (baseOff + 4 * lo)).take (4 * cnt) := by
  intro sub
  have hsubLen : sub.length = cnt := by simp [sub]; omega
  refine ⟨hsubLen, ?_⟩
  have hsplit1 : ps = ps.take lo ++ sub ++ ps.drop (lo + cnt) := by
    have h1 := (List.take_append_drop lo ps).symm
    have h2 := (List.take_append_drop cnt (ps.drop lo)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc]; exact h1.trans (congrArg (ps.take lo ++ ·) h2)
  have hboApp : ∀ a b : List (BitVec 32),
      bytesOf (t := i32) (a ++ b) = bytesOf (t := i32) a ++ bytesOf (t := i32) b := by
    intro a b; induction a with
    | nil => rfl
    | cons x xs ih =>
      change Int.toBytes 4 x.toInt ++ bytesOf (t := i32) (xs ++ b) =
        (Int.toBytes 4 x.toInt ++ bytesOf (t := i32) xs) ++ bytesOf (t := i32) b
      rw [ih, List.append_assoc]
  have hlen32 : ∀ a : List (BitVec 32), (bytesOf (t := i32) a).length = 4 * a.length :=
    fun a => by simpa [Ty.bytes, Ty.size, i32] using bytesOf_length (t := i32) a
  have h1 : ((bytesOf (t := i32) ps).drop (4 * lo)).take (4 * cnt) = bytesOf (t := i32) sub := by
    conv => lhs; rw [hsplit1, hboApp, hboApp]
    have hpreL : (bytesOf (t := i32) (ps.take lo)).length = 4 * lo := by
      rw [hlen32]; simp [Nat.min_eq_left (by omega : lo ≤ ps.length)]
    have hsubBL : (bytesOf (t := i32) sub).length = 4 * cnt := by rw [hlen32, hsubLen]
    rw [List.append_assoc, List.drop_left' hpreL, List.take_left' hsubBL]
  rw [hbs] at h1; rw [← h1]
  rw [List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega : 4 * cnt ≤ 4 * ps.length - 4 * lo)]

private noncomputable def acEvalList {α : Type}
    (ctx : Lean.Grind.AC.Context α) : List (BitVec 32) → List α → List α
  | [], stk => stk
  | tok :: rest, stk => acEvalList ctx rest (AC.rpnStepK ctx tok.toNat stk)

private theorem rpnLoopK_eq_acEvalList {α : Type} (ctx : Lean.Grind.AC.Context α) :
    ∀ (toks : List (BitVec 32)) (extra : Nat) (stk : List α),
      AC.rpnLoopK ctx toks.length (AC.stream32 toks + 2 ^ (32 * toks.length) * extra) stk =
        match acEvalList ctx toks stk with
        | [] => Lean.Grind.AC.Var.denote ctx 0
        | top :: _ => top
  | [], _, stk => by cases stk <;> rfl
  | tok :: rest, extra, stk => by
    have hhead : AC.stream32 (tok :: rest) + 2 ^ (32 * (tok :: rest).length) * extra =
        tok.toNat + 4294967296 * (AC.stream32 rest + 2 ^ (32 * rest.length) * extra) := by
      simp only [AC.stream32, Common.stream32, List.length_cons]
      rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by omega, Nat.pow_add,
        Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    change AC.rpnLoopK ctx rest.length (AC.drop32 _) (AC.rpnStepK ctx (AC.w32 _) stk) = _
    rw [hhead, AC.w32_add_mul32 _ _ tok.isLt, AC.drop32_add_mul32 _ _ tok.isLt]
    exact rpnLoopK_eq_acEvalList ctx rest extra (AC.rpnStepK ctx tok.toNat stk)

private theorem stackVals_pop_ac {α : Type} (f : BitVec 32 → α) (stk : List (BitVec 32))
    {sp : Nat} (hsp : sp < stk.length) :
    ((stk.take (sp + 1)).map f).reverse = f (stk[sp]'hsp) :: ((stk.take sp).map f).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hsp, Option.toList_some,
    List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

private theorem take_set_self_ac {α : Type} (stk : List α) {sp : Nat} (a : α)
    (hsp : sp < stk.length) : (stk.set sp a).take (sp + 1) = stk.take sp ++ [a] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro i hi1 _
    simp only [List.length_take, List.length_set] at hi1; rw [List.getElem_take]
    by_cases hlt : i < sp
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · have heq : i = sp := by omega
      subst heq
      rw [List.getElem_set_self, List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hsp)]

private theorem take_set_pair_ac {α : Type} (stk : List α) {sp : Nat} (a b : α)
    (hsp : sp + 1 < stk.length) :
    ((stk.set sp a).set (sp + 1) b).take (sp + 2) = stk.take sp ++ [a, b] := by
  have h1 := take_set_self_ac (stk.set sp a) (sp := sp + 1) b (by rw [List.length_set]; exact hsp)
  have h2 := take_set_self_ac stk (sp := sp) a (by omega)
  rw [h1, h2, List.append_assoc]; rfl

private def AcStackSem (d : DagView) (acOp : UInt16) (vmapTids : List UInt32)
    (toks : List (BitVec 32)) (targetTid sp rpos : Nat) (stkWs : List (BitVec 32)) : Prop :=
  ∀ {α : Type} (ctx : Lean.Grind.AC.Context α) (val : Nat → α),
    IsAcBinHom d acOp ctx.op val →
    (∀ v < vmapTids.length, Lean.Grind.AC.Var.denote ctx v = val (vmapTids.getD v 0).toNat) →
    acEvalList ctx (toks.drop rpos) (((stkWs.take sp).map fun w => val w.toNat).reverse) =
      [val targetTid]

private theorem acRpnMatchesDag_of_sem_zero {d : DagView} {acOp : UInt16} {vmapTids : List UInt32}
    {toks : List (BitVec 32)} {targetTid : Nat} {stkWs : List (BitVec 32)}
    (hlen : 1 ≤ toks.length) (hsem : AcStackSem d acOp vmapTids toks targetTid 0 0 stkWs) :
    AcRpnMatchesDag d acOp vmapTids toks targetTid := by
  refine ⟨hlen, fun ctx val hhom hvars extra => ?_⟩
  rw [rpnLoopK_eq_acEvalList]
  have h0 := hsem ctx val hhom hvars
  simp only [List.drop_zero, List.take_zero, List.map_nil, List.reverse_nil] at h0
  rw [h0]

private theorem ac_bin_children_lt {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {tid acOp : Nat} {c0 c1 : UInt32}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (htid : tid < (⟨p, c⟩ : DagView).nNodes) (hacLt : acOp < 2 ^ 16)
    (hacNeDt : acOp ≠ NodeOp.dtTester.toUInt16.toNat)
    (hbin : dagBinChildren? ⟨p, c⟩ tid (UInt16.ofNat acOp) = some (c0, c1)) :
    c0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ c1.toNat < (⟨p, c⟩ : DagView).nNodes ∧
    subBinChildren? ⟨p, c⟩ tid (UInt16.ofNat acOp) = some (c0, c1) := by
  have hsub : subBinChildren? ⟨p, c⟩ tid (UInt16.ofNat acOp) = some (c0, c1) := hbin
  unfold dagBinChildren? at hbin
  cases hnr : (⟨p, c⟩ : DagView).nodeRec? tid with
  | none => simp [hnr] at hbin
  | some nr =>
    simp only [hnr] at hbin
    rcases nodeRec_bounds_of_rawDagCtx hctx htid hnr with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hIn2, hPool, _⟩
    by_cases hopNe : (nr.op != UInt16.ofNat acOp) = true
    · simp [hopNe] at hbin
    · have hopEq : nr.op = UInt16.ofNat acOp :=
        Classical.byContradiction fun hne => hopNe (bne_iff_ne.mpr hne)
      simp only [hopNe, Bool.false_eq_true, ↓reduceIte] at hbin
      by_cases har2B : (nr.ar == .inline2) = true
      · have har2 : nr.ar = .inline2 := by
          cases hca : nr.ar <;> first | rfl | (rw [hca] at har2B; cases har2B)
        simp only [har2B, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbin
        rcases hbin with ⟨rfl, rfl⟩
        rcases hIn2 har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
        · exfalso; apply hacNeDt
          have h1 := congrArg UInt16.toNat (hopEq.symm.trans hdt)
          rwa [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hacLt] at h1
        · exact ⟨Nat.lt_trans h0 htid, Nat.lt_trans h1 htid, hsub⟩
      · simp only [har2B, Bool.false_eq_true, ↓reduceIte] at hbin
        by_cases hpool2 : (nr.ar == .pooled && nr.a1 == 2) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hpool2
          have harP : nr.ar = .pooled := by
            have h1 := hpool2.1; cases hca : nr.ar <;> first | rfl | (rw [hca] at h1; cases h1)
          have ha1Eq2 : nr.a1.toNat = 2 := by rw [hpool2.2]; rfl
          rcases hPool harP with ⟨hpoolLe, ⟨_, _, ha1Eq3, _⟩ | ⟨_, _, hchLt⟩⟩
          · omega
          · simp only [hpool2.1, hpool2.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hbin
            have h0P : nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode tid).size := by omega
            have h1P : nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode tid).size := by omega
            rw [Array.getElem?_eq_getElem h0P, Array.getElem?_eq_getElem h1P] at hbin
            simp only [Option.some.injEq, Prod.mk.injEq] at hbin; rcases hbin with ⟨rfl, rfl⟩
            exact ⟨Nat.lt_trans (hchLt 0 (by omega) h0P) htid,
              Nat.lt_trans (hchLt 1 (by omega) h1P) htid, hsub⟩
        · simp [hpool2] at hbin

/-! ## 2. Scratch Carving & C0 Stepper Helpers -/

private theorem cpcWork_state_sep_ac {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm; exact ⟨_, by framecalc using hm⟩

private theorem cpcWork_carve_u32_ac {workPtr : BitVec 64} {workLen nProbNodes : Nat}
    {ch : CertHeader} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : nProbNodes + ch.nNodesX.toNat < 2 ^ 32) (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hlen : (computeWorkLayout nProbNodes ch).totalBytes ≤ workLen)
    (hm : (CpcWork.At workPtr (computeWorkLayout nProbNodes ch)
      (workLen - (computeWorkLayout nProbNodes ch).scratchOff) ws ⋆ F) m) :
    let wl := computeWorkLayout nProbNodes ch; let rem := workLen - wl.scratchOff
    let cap := rem / 4; let stkBase := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (stkWs : List (BitVec 32)) (Rrest : Mem 64 → Prop), stkWs.length = cap ∧
      (array (t := i32) stkBase stkWs ⋆ bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F) m ∧
      ∀ (stkWs' : List (BitVec 32)) (m' : Mem 64), stkWs'.length = cap →
        (array (t := i32) stkBase stkWs' ⋆ bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F) m' →
        (CpcWork.At workPtr wl rem ws ⋆ F) m' := by
  have hwp := workLayout_props nProbNodes ch hn; dsimp only at hwp ⊢
  generalize hwl : computeWorkLayout nProbNodes ch = wl at hlen hm hwp
  have hscrLeTot := hwp.2.2.2.2.2.2.2.2.2.2.2.1
  let rem := workLen - wl.scratchOff; let cap := rem / 4
  let stkBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hstkFit : stkBase.toNat + rem < 2 ^ 64 := by
    change (workPtr.toNat + (BitVec.ofNat 64 wl.scratchOff).toNat) % 2 ^ 64 + rem < 2 ^ 64
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm
  let Rmid := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hmScr : (region stkBase rem ⋆ (bytes workPtr ws.state.toBytes ⋆ Rmid ⋆ F)) m := by
    dsimp only [stkBase, rem, Rmid]; framecalc using hm
  obtain ⟨stkWs, hstkLen, hmCarved⟩ :=
    region_carve_array32_frame (cnt := cap) (by dsimp [cap]; omega) (by omega) hmScr
  let Rtail := region (stkBase + BitVec.ofNat 64 (4 * cap)) (rem - 4 * cap)
  refine ⟨stkWs, Rtail ⋆ Rmid, hstkLen, by dsimp only [Rtail]; framecalc using hmCarved,
    fun stkWs' m' hlen' hm' => ?_⟩
  have hmA : (array (t := i32) stkBase stkWs' ⋆
      (Rtail ⋆ bytes workPtr ws.state.toBytes ⋆ Rmid ⋆ F)) m' := by framecalc using hm'
  have hmR1 : (region stkBase (4 * cap) ⋆
      (Rtail ⋆ bytes workPtr ws.state.toBytes ⋆ Rmid ⋆ F)) m' := sep_mono
    (fun _ h => array_i32_to_region_len hlen' (by dsimp [cap] at *; omega) h) hmA
  have hmR2 : ((region stkBase (4 * cap) ⋆ Rtail) ⋆
      (bytes workPtr ws.state.toBytes ⋆ Rmid ⋆ F)) m' := by framecalc using hmR1
  dsimp only [Rtail] at hmR2
  rw [region_merge_of_sum rfl (by dsimp [cap]; omega : 4 * cap + (rem - 4 * cap) = rem)
    (by omega)] at hmR2
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL]
  rw [sep_emp]; dsimp only [stkBase, rem, Rmid] at hmR2; framecalc using hmR2

private theorem unpack_pair64_ac (c0 c1 : UInt32) :
    let ab : BitVec 64 := BitVec.setWidth 64 c0.toBitVec ||| (BitVec.setWidth 64 c1.toBitVec <<< 32)
    BitVec.setWidth 32 ab = c0.toBitVec ∧ BitVec.setWidth 32 (ab >>> 32) = c1.toBitVec := by
  intro ab; constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [ab]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show i < 64 by omega]; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [ab]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp [show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, hi, show i < 64 by omega,
      show 32 + i - 32 = i by omega]

private theorem wp_store_u32_ac {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem wp_load_u32_ac {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

private theorem u32_stk_addr_ac (base : BitVec 64) (idx : Val i64) (h : idx.toNat < 2 ^ 62) :
    base + idx * (4 : Val i64) = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  change base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat)
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem bv64_sub1_ac {x : Val i64} (hx : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = x.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx))]; rfl

private theorem bv64_sub1_add_ac {x : Val i64} (k : Nat)
    (hx : 0 < x.toNat) (hk : x.toNat - 1 + k < 2 ^ 64) :
    ((x - (1 : Val i64)) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k := by
  change ((x - 1#64) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx)),
    show (1#64 : BitVec 64).toNat = 1 from rfl, bv64_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt hk]

private theorem wp_jnz_err_ac {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {rv : Arg Val i64} {eF : Expr Val Cont [i64]} (herr : Q (rv.val, ()) m)
    (hf : cond.val = false → wp Γ Q X eF m) : wp Γ Q X (.jnz cond (.ret (rv, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

/-! ## 3. `cpc_ac_match_rpn` WP Soundness -/

private def AcLoopInv (d : DagView) (acOp : UInt16) (vmapTids : List UInt32)
    (toks : List (BitVec 32)) (targetTid cap : Nat)
    (stkBase : BitVec 64) (Rframe : Mem 64 → Prop) : Tup Val [i64, i64] → Mem 64 → Prop :=
  fun (sp, rpos, ()) ml =>
    ∃ stkWs : List (BitVec 32),
      stkWs.length = cap ∧
      sp.toNat ≤ cap ∧
      rpos.toNat ≤ toks.length ∧
      (∀ k (hk : k < stkWs.length), k < sp.toNat → (stkWs[k]'hk).toNat < d.nNodes) ∧
      AcStackSem d acOp vmapTids toks targetTid sp.toNat rpos.toNat stkWs ∧
      (array (t := i32) stkBase stkWs ⋆ Rframe) ml

private theorem acStackSem_step_var {d : DagView} {acOp : UInt16} {nVars : Nat}
    {cert : List UInt8} {vmapOff : Nat} {toks : List (BitVec 32)}
    {targetTid sp rpos : Nat} {stkWs : List (BitVec 32)}
    (hsp : sp < stkWs.length) (hrpos : rpos < toks.length)
    (htokLt31 : (toks[rpos]'hrpos).toNat < 2147483648)
    (htokLtNv : (toks[rpos]'hrpos).toNat < nVars)
    (hvEq : auxRd32 cert (vmapOff + 4 * (1 + (toks[rpos]'hrpos).toNat)) =
      BitVec.setWidth 64 (stkWs[sp]'hsp))
    (hsem : AcStackSem d acOp (auxVmapTids (cert.drop vmapOff) 0 nVars)
      toks targetTid (sp + 1) (rpos + 1) stkWs) :
    AcStackSem d acOp (auxVmapTids (cert.drop vmapOff) 0 nVars)
      toks targetTid sp rpos stkWs := by
  intro α ctx val hhom hvars
  have hvmapLen : (auxVmapTids (cert.drop vmapOff) 0 nVars).length = nVars := by
    simp [auxVmapTids]
  have hvmapGet :
      ((auxVmapTids (cert.drop vmapOff) 0 nVars).getD (toks[rpos]'hrpos).toNat 0).toNat =
        (stkWs[sp]'hsp).toNat := by
    dsimp only [auxVmapTids]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range htokLtNv]
    dsimp only [Option.map, Option.getD]
    rw [Nat.add_zero, auxRd32_drop, hvEq, bv32_setWidth64_toNat,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt (stkWs[sp]'hsp).isLt]
  have hblt : Nat.blt (toks[rpos]'hrpos).toNat 2147483648 = true := Nat.blt_eq.mpr htokLt31
  have hrpn : ∀ rest : List α,
      AC.rpnStepK ctx (toks[rpos]'hrpos).toNat rest = val (stkWs[sp]'hsp).toNat :: rest := by
    intro rest; unfold AC.rpnStepK; rw [hblt]; dsimp only
    rw [hvars _ (by rw [hvmapLen]; exact htokLtNv), hvmapGet]
  have hE := hsem ctx val hhom hvars
  rw [List.drop_eq_getElem_cons hrpos]
  dsimp only [acEvalList]
  rw [hrpn, ← stackVals_pop_ac (fun w => val w.toNat) stkWs hsp]
  exact hE

private theorem acStackSem_step_bin {d : DagView} {acOp : UInt16} {vmapTids : List UInt32}
    {toks : List (BitVec 32)} {targetTid sp rpos : Nat} {stkWs : List (BitVec 32)}
    {c0 c1 : UInt32} (hsp2 : sp + 1 < stkWs.length) (hrpos : rpos < toks.length)
    (htidLt : (stkWs[sp]'(Nat.lt_of_succ_lt hsp2)).toNat < d.nNodes)
    (htokEq : (toks[rpos]'hrpos).toNat = 2147483648)
    (hsub : subBinChildren? d (stkWs[sp]'(Nat.lt_of_succ_lt hsp2)).toNat acOp = some (c0, c1))
    (hsem : AcStackSem d acOp vmapTids toks targetTid (sp + 1) (rpos + 1) stkWs) :
    AcStackSem d acOp vmapTids toks targetTid (sp + 2) rpos
      ((stkWs.set sp c0.toBitVec).set (sp + 1) c1.toBitVec) := by
  intro α ctx val hhom hvars
  have hE := hsem ctx val hhom hvars
  rw [List.drop_eq_getElem_cons hrpos]; dsimp only [acEvalList]
  rw [htokEq, take_set_pair_ac stkWs c0.toBitVec c1.toBitVec hsp2, List.map_append]
  simp only [List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, UInt32.toNat_toBitVec]
  have hrpn : ∀ (a b : α) (rest : List α),
      AC.rpnStepK ctx 2147483648 (b :: a :: rest) = ctx.op a b :: rest := fun _ _ _ => rfl
  rw [hrpn, ← hhom _ htidLt c0 c1 hsub,
    ← stackVals_pop_ac (fun w => val w.toNat) stkWs (Nat.lt_of_succ_lt hsp2)]
  exact hE

public theorem cpc_ac_match_rpn_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) :
    ∀ xs m Q X, cpcAcMatchRpnSpec xs m Q X → Func.wp Γ cpc_ac_match_rpn_body xs m Q X := by
  rintro ⟨workPtr, rpnPtr, nToks, vmapPtr, nvAndOp, targetTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, rpnOff, vmapOff, toks, F,
     hctx, hworkFit, hwlLe, hstEq, _hnvPos, hnVarsLe, hacOpLt, hacNeDt, htargetLt,
     hrpnPtr, htoksLen, hrpnBnd, hrpnBytes, hvmapPtr, hvmapBnd, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  dsimp only at hwp hwlLe hm hQ
  have hmWorkFront : (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
      (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := sep_cast hm (by ac_rfl)
  obtain ⟨stkWs0, Rrest, hstk0Len, hmCarved, hRestore⟩ :=
    cpcWork_carve_u32_ac htotN32 hworkFit hwlLe hmWorkFront
  generalize hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl
    at hwp hwlLe hm hQ hmWorkFront hstk0Len hmCarved hRestore
  have hcapLt62 : stkWs0.length < 2 ^ 62 := by have := workLen.isLt; omega
  have hret0 : ∀ (stkWs' : List (BitVec 32)) (m' : Mem 64), stkWs'.length = stkWs0.length →
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs' ⋆
        (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m' →
      Q (0#64, ()) m' := fun stkWs' m' hlen' hm' => by
    have hm1 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs' ⋆
        bytes workPtr ws.state.toBytes ⋆ Rrest ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m' := by framecalc using hm'
    exact hQ 0#64 m' (Or.inl rfl) (sep_cast (hRestore stkWs' m' (hlen'.trans hstk0Len) hm1)
      (by ac_rfl)) (fun h => absurd h (by decide))
  have hmSt : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs0 ⋆ Rrest ⋆
       bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by framecalc using hmCarved
  have hmArr0 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs0 ⋆
      (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m := by
    framecalc using hmCarved
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [hwl]
  have hacOp32 : (BitVec.setWidth 32 (nvAndOp >>> 32)).toNat = (nvAndOp >>> 32).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hacOpLt (by decide))]
  unfold Func.wp cpc_ac_match_rpn_body; refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; rw [hstIn0, hstCert]; refine wp_jnz_err_ac herr0 fun hnNzB => ?_
  have hnPos : 1 ≤ toks.length := by
    have hne : nToks ≠ 0#64 := of_decide_eq_false (by dsimp only [Arg.val] at hnNzB; exact hnNzB)
    have : nToks.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
    omega
  c0_hstraight
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  c0_hstraight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstWLen, hstScr]
  have hremBv : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat =
      workLen.toNat - wl.scratchOff := by
    have hle : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
    have hltScr : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hle workLen.isLt
    rw [BitVec.toNat_sub_of_le
      (BitVec.le_def.mpr (by rw [bv64_ofNat_toNat_of_lt hltScr]; exact hle)),
      bv64_ofNat_toNat_of_lt hltScr]
  have hcapBv : ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat =
      stkWs0.length := by
    rw [BitVec.toNat_ushiftRight, hremBv, Nat.shiftRight_eq_div_pow, hstk0Len]
  refine wp_jnz_err_ac herr0 fun hcapGe4B => ?_
  have hcapGe4 : 4 ≤ stkWs0.length := by
    dsimp only [Arg.val] at hcapGe4B
    have : ¬ ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat < 4 := by
      simpa [BitVec.ult] using hcapGe4B
    omega
  c0_hstraight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstScr]
  refine wp_store_u32_ac _ 0 (by omega) hmArr0 (by dsimp only [Arg.val]; simp)
    fun mInit hmInit => ?_
  let LoopInv := AcLoopInv ⟨p, c⟩ (UInt16.ofNat (nvAndOp >>> 32).toNat)
    (auxVmapTids (cert.drop vmapOff) 0 (nvAndOp &&& 0xFFFFFFFF#64).toNat)
    toks targetTid.toNat stkWs0.length (workPtr + BitVec.ofNat 64 wl.scratchOff)
    (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)
  refine wp_loop_inv (ts := [i64, i64]) LoopInv (fun (_, rpos, ()) _ => rpos.toNat)
    (fun _ hJloop => by
      c0_hfast_nogrp_nobound
      refine hJloop (1#64, nToks, ()) mInit ⟨stkWs0.set 0 targetTid, by simp,
        by show 1 ≤ stkWs0.length; omega, by show nToks.toNat ≤ toks.length; omega,
        fun k _ hlt => ?_, ?_, hmInit⟩
      · have hk0 : k = 0 := by change k < 1 at hlt; omega
        subst hk0; simp only [List.getElem_set_self]; exact htargetLt
      · intro α ctx val _ _
        rw [show (1#64 : BitVec 64).toNat = 1 from rfl, ← htoksLen, List.drop_length,
          take_set_self_ac stkWs0 targetTid (by omega)]
        rfl)
    (fun _ ⟨sp, rpos, ⟨⟩⟩ ml ⟨stkWs, hstkLen, hspLe, hrposLe, hstkOk, hsem, hml⟩ ih => ?_)
  dsimp only [Blocks.get_here]
  refine wp_join0_same (sp = 0#64 ∨ rpos = 0#64) (fun _ _ => ?_) (fun _ hJexit => ?_)
  · dsimp only [Blocks.get_here]; c0_hfast_nobound
    · subst sp rpos; change AcStackSem _ _ _ _ _ 0 0 stkWs at hsem
      have hml1 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
          bytes workPtr ws.state.toBytes ⋆ Rrest ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) ml := by framecalc using hml
      exact hQ 1#64 ml (Or.inr rfl)
        (sep_cast (hRestore stkWs ml (hstkLen.trans hstk0Len) hml1) (by ac_rfl))
        (fun _ => acRpnMatchesDag_of_sem_zero hnPos hsem)
    · exact hret0 stkWs ml hstkLen hml
    · exact hret0 stkWs ml hstkLen hml
  · c0_hstraight; refine wp_jnz_split' (fun hspPosB => ?_) (fun hsp0B => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hrposPosB => ?_) (fun hrpos0B => ?_)
      · have hspPos : 0 < sp.toNat := by
          dsimp only [Arg.val] at hspPosB; simpa [BitVec.ult] using hspPosB
        have hrposPos : 0 < rpos.toNat := by
          dsimp only [Arg.val] at hrposPosB; simpa [BitVec.ult] using hrposPosB
        have hsp'Nat := bv64_sub1_ac hspPos; have hrpos'Nat := bv64_sub1_ac hrposPos
        have hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length := by omega
        have hrpos'Lt : (rpos - (1 : Val i64)).toNat < toks.length := by omega
        have htidLt := hstkOk _ hsp'Lt (by omega)
        have hsp'Succ : (sp - (1 : Val i64)).toNat + 1 = sp.toNat := by omega
        have hrpos'Succ : (rpos - (1 : Val i64)).toNat + 1 = rpos.toNat := by omega
        c0_hstraight; refine wp_load_u32_ac _ (sp - (1 : Val i64)).toNat hsp'Lt hml
          (by dsimp only [Arg.val]; exact u32_stk_addr_ac _ _ (by omega)) ?_
        c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
        have hrposShl : ((rpos - (1 : Val i64)) <<< (OfNat.ofNat 2 : Nat)).toNat =
            4 * (rpos - (1 : Val i64)).toNat := by
          change ((rpos - (1 : Val i64)) <<< (2 : Nat)).toNat = _
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
        have hmCertL : (bytes certPtr cert ⋆
            (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
             bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ F)) ml := by
          framecalc using hml
        refine ⟨certPtr, cert, rpnOff, _, hrpnPtr, hcertFit, by rw [hrposShl]; omega, hmCertL, ?_⟩
        rw [hrposShl, auxRd32_slice_i32 hrpnBnd hrpnBytes hrpos'Lt]
        have htok64Nat :
            (BitVec.setWidth 64 (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt)).toNat =
            (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
            (Nat.lt_trans (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).isLt (by decide))]
        c0_hstraight; refine wp_join_group
          (fun (spNext, ()) mNext => LoopInv (spNext, rpos - (1 : Val i64), ()) mNext)
          (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
            dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
            exact ih (spNext, rpos - (1 : Val i64), ()) mNext (by dsimp only; omega) hNext)
          (fun _ hJnext => ?_)
        c0_hstraight; refine wp_jnz_split' (fun htokLt31B => ?_) (fun _ => ?_)
        · have htokLt31 : (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat < 2147483648 := by
            dsimp only [Arg.val] at htokLt31B
            have h1 : (BitVec.setWidth 64 (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt)).toNat <
                2147483648 := by simpa [BitVec.ult] using htokLt31B
            rwa [htok64Nat] at h1
          c0_hstraight; refine wp_jnz_err_ac (hret0 stkWs ml hstkLen hml) fun htokLtNvB => ?_
          have htokLtNv : (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat <
              (nvAndOp &&& 0xFFFFFFFF#64).toNat := by
            dsimp only [Arg.val] at htokLtNvB
            have h1 : ¬ (nvAndOp &&& 0xFFFFFFFF#64).toNat ≤
                (BitVec.setWidth 64 (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt)).toNat := by
              simpa [BitVec.ule] using htokLtNvB
            rw [htok64Nat] at h1; omega
          c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
          have hvmapIdx :
              (((1 : Val i64) +
                BitVec.setWidth 64 (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt)) <<<
                (OfNat.ofNat 2 : Nat)).toNat =
              4 * (1 + (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat) := by
            change ((1#64 + BitVec.setWidth 64 _) <<< (2 : Nat)).toNat = _
            have h1 : (1#64 +
                BitVec.setWidth 64 (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt)).toNat =
                1 + (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, htok64Nat,
                Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
          refine ⟨certPtr, cert, vmapOff, _, hvmapPtr, hcertFit,
            by rw [hvmapIdx]; omega, hmCertL, ?_⟩
          rw [hvmapIdx]; c0_hstraight
          refine wp_jnz_err_ac (hret0 stkWs ml hstkLen hml) fun hvEqB => ?_
          have hvEq : auxRd32 cert
              (vmapOff + 4 * (1 + (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat)) =
              BitVec.setWidth 64 (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt) :=
            bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hvEqB; exact hvEqB)
          c0_hfast_nogrp_nobound
          refine hJnext (sp - (1 : Val i64), ()) ml ⟨stkWs, hstkLen, by omega, by omega,
            fun k hk hlt => hstkOk k hk (by omega), ?_, hml⟩
          rw [← hsp'Succ, ← hrpos'Succ] at hsem
          exact acStackSem_step_var hsp'Lt hrpos'Lt htokLt31 htokLtNv hvEq hsem
        · c0_hstraight; refine wp_jnz_split' (fun htokOpB => ?_)
            (fun _ => by c0_hfast_nogrp_nobound; exact hret0 stkWs ml hstkLen hml)
          have htokOp : (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat = 2147483648 := by
            have h1 := congrArg BitVec.toNat
              (of_decide_eq_true (by dsimp only [Arg.val] at htokOpB; exact htokOpB))
            rwa [htok64Nat] at h1
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBin
          have hmIn0CertL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
              (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
               bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F)) ml := by framecalc using hml
          refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
            hctx, htidLt, by rw [hacOp32]; exact hacOpLt, hmIn0CertL, ?_⟩
          rw [hacOp32]; c0_hstraight
          refine wp_jnz_err_ac (hret0 stkWs ml hstkLen hml) fun habGoodB => ?_
          cases hbinEq : dagBinChildren? ⟨p, c⟩
              (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat
              (UInt16.ofNat (nvAndOp >>> 32).toNat) with
          | none =>
            dsimp only [Arg.val] at habGoodB; rw [hbinEq] at habGoodB; simp at habGoodB
          | some pair =>
            rcases pair with ⟨c0, c1⟩; dsimp only; c0_hstraight
            refine wp_jnz_err_ac (hret0 stkWs ml hstkLen hml) fun hsp2CapB => ?_
            have hsp'2 := bv64_sub1_add_ac 2 hspPos (by omega)
            have hsp2Cap : (sp - (1 : Val i64)).toNat + 2 ≤ stkWs0.length := by
              dsimp only [Arg.val] at hsp2CapB
              have hnot : ¬ ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat
                  < ((sp - (1 : Val i64)) + 2#64).toNat := by simpa [BitVec.ult] using hsp2CapB
              rw [hcapBv, hsp'2] at hnot; omega
            rcases unpack_pair64_ac c0 c1 with ⟨habLo, habHi⟩
            rcases ac_bin_children_lt hctx htidLt hacOpLt hacNeDt hbinEq with ⟨hc0Lt, hc1Lt, hsubB⟩
            c0_hstraight; rw [habLo]
            refine wp_store_u32_ac _ (sp - (1 : Val i64)).toNat hsp'Lt hml
              (by dsimp only [Arg.val]; exact u32_stk_addr_ac _ _ (by omega)) fun m1 hm1 => ?_
            c0_hstraight; rw [habHi]
            refine wp_store_u32_ac _ ((sp - (1 : Val i64)).toNat + 1)
              (by simp [hstkLen]; omega) hm1
              (by dsimp only [Arg.val]
                  have h1 : ((sp - (1 : Val i64)) + (1 : Val i64)).toNat =
                      (sp - (1 : Val i64)).toNat + 1 := by
                    have h2 := bv64_sub1_add_ac 1 hspPos (by omega)
                    rwa [← hsp'Nat] at h2
                  rw [u32_stk_addr_ac _ ((sp - (1 : Val i64)) + (1 : Val i64))
                    (by rw [h1]; omega), h1])
              fun m2 hm2 => ?_
            c0_hfast_nogrp_nobound
            refine hJnext ((sp - (1 : Val i64)) + 2#64, ()) m2
              ⟨(stkWs.set (sp - (1 : Val i64)).toNat c0.toBitVec).set
                 ((sp - (1 : Val i64)).toNat + 1) c1.toBitVec,
               by simp [hstkLen], by rw [hsp'2]; omega, by omega, fun k hk hlt => ?_, ?_, hm2⟩
            · rw [hsp'2] at hlt
              by_cases hk1 : k = (sp - (1 : Val i64)).toNat + 1
              · subst hk1; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact hc1Lt
              · rw [List.getElem_set_ne (by omega)]
                by_cases hk0 : k = (sp - (1 : Val i64)).toNat
                · subst hk0; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact hc0Lt
                · rw [List.getElem_set_ne (by omega)]; exact hstkOk k (by simpa using hk) (by omega)
            · rw [hsp'2, show sp.toNat - 1 + 2 = (sp - (1 : Val i64)).toNat + 2 by omega]
              rw [← hsp'Succ, ← hrpos'Succ] at hsem
              exact acStackSem_step_bin (by rw [hstkLen]; omega) hrpos'Lt htidLt htokOp hsubB hsem
      · c0_hfast_nogrp_nobound
        have hr0 : rpos = 0#64 := by
          dsimp only [Arg.val] at hrpos0B
          have : ¬ 0 < rpos.toNat := by simpa [BitVec.ult] using hrpos0B
          exact BitVec.eq_of_toNat_eq (by change rpos.toNat = 0; omega)
        exact hJexit (Or.inr hr0)
    · c0_hfast_nogrp_nobound
      have hs0 : sp = 0#64 := by
        dsimp only [Arg.val] at hsp0B; have : ¬ 0 < sp.toNat := by simpa [BitVec.ult] using hsp0B
        exact BitVec.eq_of_toNat_eq (by change sp.toNat = 0; omega)
      exact hJexit (Or.inl hs0)

#assert_std3 cpc_ac_match_rpn_wp

/-! ## 4. `cpc_check_sub_ac` Pure Helpers & WP Soundness -/

private theorem nodeRec?_some_of_lt_ac {p : Prob} {c : Cert} {nid : Nat}
    (h : nid < (⟨p, c⟩ : DagView).nNodes) :
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?
  dsimp only; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

private theorem acOpSortOkB_op_bounds {acOp : UInt32} {acFlags : Nat} {σ : SmtSort}
    {modeFlags : BitVec 64} (h : acOpSortOkB acOp acFlags σ modeFlags = true) :
    acOp.toNat < 2 ^ 16 ∧ acOp.toNat ≠ NodeOp.dtTester.toUInt16.toNat := by
  unfold acOpSortOkB at h; dsimp only at h
  by_cases h4 : acFlags ≥ 4; · simp [h4] at h
  simp only [h4, ↓reduceIte] at h
  by_cases c1 : (acOp.toNat == NodeOp.and.toUInt16.toNat ||
      acOp.toNat == NodeOp.or.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c1
    rcases c1 with h0 | h0 <;> (rw [h0]; decide)
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c2 : (acOp.toNat == NodeOp.xor.toUInt16.toNat) = true
  · rw [beq_iff_eq.mp c2]; decide
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c3 : (acOp.toNat == NodeOp.intAdd.toUInt16.toNat ||
      acOp.toNat == NodeOp.intMul.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c3
    rcases c3 with h0 | h0 <;> (rw [h0]; decide)
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c4 : (acOp.toNat == NodeOp.realAdd.toUInt16.toNat ||
      acOp.toNat == NodeOp.realMul.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c4
    rcases c4 with h0 | h0 <;> (rw [h0]; decide)
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c5 : (acOp.toNat == NodeOp.bvand.toUInt16.toNat ||
      acOp.toNat == NodeOp.bvor.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c5
    rcases c5 with h0 | h0 <;> (rw [h0]; decide)
  simp only [c5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c6 : (acOp.toNat == NodeOp.bvxor.toUInt16.toNat ||
      acOp.toNat == NodeOp.bvadd.toUInt16.toNat ||
      acOp.toNat == NodeOp.bvmul.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c6
    rcases c6 with (h0 | h0) | h0 <;> (rw [h0]; decide)
  simp [c6] at h

private theorem sortPackMatches_disj_of_acSp {σ : SmtSort} {sp : BitVec 64}
    (hsp : sp = 0#64 ∨ sp = 0x0000000100000000#64 ∨ sp = 0x0000000200000000#64 ∨
      (sp >>> 32) = 3#64)
    (h : SortPackMatches σ sp) :
    (σ = .bool ∧ sp = 0#64) ∨
    (σ = .int ∧ sp = 0x0000000100000000#64) ∨
    (σ = .real ∧ sp = 0x0000000200000000#64) ∨
    (∃ w, σ = .bv w ∧ sp = ((3#64 <<< 32) ||| BitVec.ofNat 64 w)) ∨
    (∃ u, σ = .usort u ∧ (sp >>> 32) = 5#64) ∨
    (∃ dt, σ = .dt dt ∧ (sp >>> 32) = 9#64) := by
  rcases hsp with h0 | h1 | h2 | h3
  · exact Or.inl ⟨h.1.mp h0, h0⟩
  · exact Or.inr (Or.inl ⟨h.2.1.mp h1, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.2.2.1.mp h2, h2⟩))
  · rcases h.2.2.2.2.1.mp h3 with ⟨w, hw1, hwM, hs, _⟩
    have hw32 : w < 2 ^ 32 := by dsimp [maxBvWidth] at hwM; omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hs, (h.2.2.2.1 w hw32).mpr ⟨hw1, hwM, hs⟩⟩)))

private theorem sortPackMatches_eq_of_acSp {σ₁ σ₂ : SmtSort} {sp : BitVec 64}
    (hsp : sp = 0#64 ∨ sp = 0x0000000100000000#64 ∨ sp = 0x0000000200000000#64 ∨
      (sp >>> 32) = 3#64)
    (h1 : SortPackMatches σ₁ sp) (h2 : SortPackMatches σ₂ sp) : σ₁ = σ₂ := by
  rcases hsp with h0 | h1s | h2s | h3
  · rw [h1.1.mp h0, h2.1.mp h0]
  · rw [h1.2.1.mp h1s, h2.2.1.mp h1s]
  · rw [h1.2.2.1.mp h2s, h2.2.2.1.mp h2s]
  · rcases h1.2.2.2.2.1.mp h3 with ⟨w1, _, _, hs1, hw1⟩
    rcases h2.2.2.2.2.1.mp h3 with ⟨w2, _, _, hs2, hw2⟩
    rw [hs1, hs2, ← hw1, hw2]

private theorem pack_nv_op_props {nVars : BitVec 64} {acOp : BitVec 32}
    (hnv : nVars.toNat < 2 ^ 32) :
    let pk := nVars ||| (BitVec.setWidth 64 acOp <<< 32)
    (pk &&& 0xFFFFFFFF#64).toNat = nVars.toNat ∧
    (pk >>> 32).toNat = acOp.toNat := by
  intro pk
  have hand : (nVars &&& (BitVec.setWidth 64 acOp <<< 32)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hi]
    · have hf : nVars.getLsbD i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hnv
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf, Bool.false_and]
  have hsh : (BitVec.setWidth 64 acOp <<< 32).toNat = acOp.toNat * 2 ^ 32 := by
    have := acOp.isLt
    rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have htot : pk.toNat = nVars.toNat + acOp.toNat * 2 ^ 32 := by
    dsimp only [pk]; rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh]
    have := acOp.isLt; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rw [BitVec.toNat_and, htot, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_ushiftRight, htot, Nat.shiftRight_eq_div_pow]; omega

private theorem cpcWorkAt_eq_ac (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
    (ws : CpcWork) :
    CpcWork.At workPtr wl remScr ws =
      (bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm

private theorem ac_step_arg_bounds {auxBytesVal : BitVec 32}
    {apOffBv apLenBv mapOffBv nVarsBv certPtr : BitVec 64} {auxOff : Nat}
    (hapOLeB : (BitVec.setWidth 64 auxBytesVal).ult apOffBv = false)
    (hapLLeB : (BitVec.setWidth 64 auxBytesVal - apOffBv).ult apLenBv = false)
    (hapLMod4B : ((apLenBv &&& 3#64) != 0#64) = false)
    (hapGe24B : apLenBv.ult 24#64 = false)
    (hnvNzB : (nVarsBv == 0#64) = false)
    (hnvMaxB : (0x04000000#64 : BitVec 64).ult nVarsBv = false)
    (hmapOLeB : (BitVec.setWidth 64 auxBytesVal).ult mapOffBv = false)
    (hmapLLeB : (BitVec.setWidth 64 auxBytesVal - mapOffBv).ult
      ((1#64 + nVarsBv) <<< (2 : Nat)) = false) :
    let auxB := auxBytesVal.toNat
    apOffBv.toNat ≤ auxB ∧ apLenBv.toNat ≤ auxB - apOffBv.toNat ∧
    apLenBv.toNat % 4 = 0 ∧ 24 ≤ apLenBv.toNat ∧
    1 ≤ nVarsBv.toNat ∧ nVarsBv.toNat ≤ 0x04000000 ∧
    mapOffBv.toNat ≤ auxB ∧ 4 * (1 + nVarsBv.toNat) ≤ auxB - mapOffBv.toNat ∧
    certPtr + BitVec.ofNat 64 auxOff + apOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + apOffBv.toNat) ∧
    certPtr + BitVec.ofNat 64 auxOff + mapOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + mapOffBv.toNat) := by
  intro auxB
  have hauxN : (BitVec.setWidth 64 auxBytesVal).toNat = auxB := bv32_setWidth64_toNat _
  have haux32 : auxB < 2 ^ 32 := auxBytesVal.isLt
  have hapOLe : apOffBv.toNat ≤ auxB := by
    have : ¬ auxB < apOffBv.toNat := by rw [← hauxN]; simpa [BitVec.ult] using hapOLeB
    omega
  have hapLLe : apLenBv.toNat ≤ auxB - apOffBv.toNat := by
    have hsub : (BitVec.setWidth 64 auxBytesVal - apOffBv).toNat = auxB - apOffBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxN]; exact hapOLe)), hauxN]
    have : ¬ (BitVec.setWidth 64 auxBytesVal - apOffBv).toNat < apLenBv.toNat := by
      simpa [BitVec.ult] using hapLLeB
    omega
  have hapLMod4 : apLenBv.toNat % 4 = 0 := by
    have h1 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hapLMod4B)
    rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h1; exact h1
  have hapGe24 : 24 ≤ apLenBv.toNat := by
    have : ¬ apLenBv.toNat < 24 := by simpa [BitVec.ult] using hapGe24B
    omega
  have hnvPos : 1 ≤ nVarsBv.toNat := by
    have hne : nVarsBv ≠ 0#64 := fun h => by rw [h] at hnvNzB; cases hnvNzB
    have : nVarsBv.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
    omega
  have hnvMax : nVarsBv.toNat ≤ 0x04000000 := by
    have : ¬ 0x04000000 < nVarsBv.toNat := by simpa [BitVec.ult] using hnvMaxB
    omega
  have hmapOLe : mapOffBv.toNat ≤ auxB := by
    have : ¬ auxB < mapOffBv.toNat := by rw [← hauxN]; simpa [BitVec.ult] using hmapOLeB
    omega
  have hmapLLe : 4 * (1 + nVarsBv.toNat) ≤ auxB - mapOffBv.toNat := by
    have hsub : (BitVec.setWidth 64 auxBytesVal - mapOffBv).toNat = auxB - mapOffBv.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hauxN]; exact hmapOLe)), hauxN]
    have hsh : ((1#64 + nVarsBv) <<< (2 : Nat)).toNat = 4 * (1 + nVarsBv.toNat) := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have : ¬ (BitVec.setWidth 64 auxBytesVal - mapOffBv).toNat <
        ((1#64 + nVarsBv) <<< (2 : Nat)).toNat := by simpa [BitVec.ult] using hmapLLeB
    omega
  have heqOfNat : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  exact ⟨hapOLe, hapLLe, hapLMod4, hapGe24, hnvPos, hnvMax, hmapOLe, hmapLLe,
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat apOffBv],
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat mapOffBv]⟩

private theorem ac_mem_pack {in0Ptr certPtr workPtr apPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {remScr auxOff apOff apLen swLen : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hapPtr : apPtr = certPtr + BitVec.ofNat 64 (auxOff + apOff))
    (hapEnd : auxOff + apOff + apLen ≤ cert.length)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrFit : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + remScr < 2 ^ 64)
    (hswLe : swLen ≤ remScr)
    (hm1 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m1) :
    ∃ (wb : List UInt8) (Rac : Mem 64 → Prop),
      wb.length = swLen ∧
      (bytes apPtr ((cert.drop (auxOff + apOff)).take apLen) ⋆ bytes 0#64 [] ⋆
        bytes (workPtr + BitVec.ofNat 64 wl.scratchOff) wb ⋆ Rac) m1 ∧
      ∀ (wb' : List UInt8) (mF : Mem 64), wb'.length = wb.length →
        (bytes apPtr ((cert.drop (auxOff + apOff)).take apLen) ⋆ bytes 0#64 [] ⋆
          bytes (workPtr + BitVec.ofNat 64 wl.scratchOff) wb' ⋆ Rac) mF →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mF := by
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let apBytes := (cert.drop (auxOff + apOff)).take apLen
  have hcertSlice := bytes_slice certPtr cert (auxOff + apOff) apLen (by omega) (by omega)
  rw [← hapPtr] at hcertSlice
  let RcertRest := bytes certPtr (cert.take (auxOff + apOff)) ⋆
    bytes (certPtr + BitVec.ofNat 64 (auxOff + apOff + apLen))
      (cert.drop (auxOff + apOff + apLen))
  let Rws := array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
  have hspSw := region_split_eq (a := scrBase) (n1 := swLen) (n2 := remScr - swLen)
    (n := remScr) (by omega) (by dsimp [scrBase] at *; omega)
  have hmRegSw : (region scrBase swLen ⋆
      (bytes apPtr apBytes ⋆ RcertRest ⋆
        region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
        bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F)) m1 := by
    have h1 := hm1; rw [cpcWorkAt_eq_ac, hspSw, hcertSlice] at h1
    dsimp only [apBytes, RcertRest, Rws, scrBase]; framecalc using h1
  obtain ⟨wb, hwbL, hmWb0⟩ := region_to_byteArr_frame (by dsimp [scrBase] at *; omega) hmRegSw
  have hmWb := byteArr_to_bytes_frame (by dsimp [scrBase] at *; omega) hmWb0
  refine ⟨wb, RcertRest ⋆ region (scrBase + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
      bytes workPtr ws.state.toBytes ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F,
    hwbL, by rw [bytes_nil]; framecalc using hmWb, fun wb' mF hwb'L hmF => ?_⟩
  rw [bytes_nil] at hmF
  let pTail := scrBase + BitVec.ofNat 64 swLen
  have hmF' : (bytes scrBase wb' ⋆ (bytes apPtr apBytes ⋆ RcertRest ⋆
      region pTail (remScr - swLen) ⋆ bytes workPtr ws.state.toBytes ⋆ Rws ⋆
      bytes in0Ptr in0 ⋆ F)) mF := by dsimp only [pTail]; framecalc using hmF
  have hreg := byteArr_to_region_frame (by rw [hwb'L, hwbL]; dsimp [scrBase] at *; omega)
    (bytes_to_byteArr_frame (by rw [hwb'L, hwbL]; dsimp [scrBase] at *; omega) hmF')
  rw [hwb'L, hwbL] at hreg
  have h1 : (bytes workPtr ws.state.toBytes ⋆
      ((region scrBase swLen ⋆ region pTail (remScr - swLen)) ⋆
        (bytes apPtr apBytes ⋆ RcertRest) ⋆ Rws ⋆ bytes in0Ptr in0 ⋆ F)) mF :=
    sep_cast hreg (by ac_rfl)
  dsimp only [pTail, RcertRest] at h1; rw [← hspSw, ← hcertSlice] at h1
  rw [cpcWorkAt_eq_ac]; exact sep_cast h1 (by dsimp only [scrBase, Rws]; ac_rfl)

private theorem ac_concl_eq_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {concl : Nat} {cnr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hconclLt : concl < (⟨p, c⟩ : DagView).nNodes)
    (hcnr : (⟨p, c⟩ : DagView).nodeRec? concl = some cnr)
    (hcnrOpAr : (rawNodeRec in0 cert concl).op_ar = 0x0002000D#32) :
    cnr.ar = .inline2 ∧ cnr.op = NodeOp.eq.toUInt16 ∧
    cnr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ cnr.a1.toNat < (⟨p, c⟩ : DagView).nNodes ∧
    (rawNodeRec in0 cert concl).a0 = cnr.a0.toBitVec ∧
    (rawNodeRec in0 cert concl).a1 = cnr.a1.toBitVec := by
  have hbCnr := nodeRec_bounds_of_rawDagCtx hctx hconclLt hcnr
  have hcnrAr : cnr.ar = .inline2 := by
    have h1 : (rawNodeRec in0 cert concl).op_ar >>> 16 = 2#32 := by rw [hcnrOpAr]; rfl
    rw [hbCnr.2.2.2.2.2.2.2.2.1] at h1; have h2 := congrArg BitVec.toNat h1
    cases hca : cnr.ar <;> simp [hca, ArityCode.toUInt16] at h2 ⊢
  have hcnrOp : cnr.op = NodeOp.eq.toUInt16 := by
    have h1 : (rawNodeRec in0 cert concl).op_ar &&& 0xFFFF#32 = 13#32 := by rw [hcnrOpAr]; rfl
    rw [hbCnr.2.2.2.2.2.2.2.1] at h1; have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans cnr.op.toNat_lt (by decide))] at h2
    exact UInt16.toNat_inj.mp h2
  rcases hbCnr.2.2.2.2.2.2.2.2.2.2.2.2.1 hcnrAr with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
  · rw [hcnrOp] at hbad; cases hbad
  · exact ⟨hcnrAr, hcnrOp, Nat.lt_trans h0 hconclLt, Nat.lt_trans h1 hconclLt,
      hbCnr.2.2.2.2.1, hbCnr.2.2.2.2.2.1⟩

private theorem ac_rpn_tok_bounds {certPtr apOffBv apLenBv : BitVec 64} {auxOff : Nat}
    {w4 w5 : BitVec 32} {psLen : Nat}
    (hapPtrEq : certPtr + BitVec.ofNat 64 auxOff + apOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + apOffBv.toNat))
    (hps4 : 4 * psLen = apLenBv.toNat)
    (hnt0MaxB : (0x04000000#64 : BitVec 64).ult (BitVec.setWidth 64 w4) = false)
    (hnt0FitB : apLenBv.ult ((6#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)) = false) :
    w4.toNat ≤ 0x04000000 ∧ 4 * (6 + w4.toNat) ≤ apLenBv.toNat ∧
    ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)).toNat = 4 * (5 + w4.toNat) ∧
    (certPtr + BitVec.ofNat 64 auxOff + apOffBv) +
      ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)) + 4#64 =
      certPtr + BitVec.ofNat 64 (auxOff + apOffBv.toNat + 4 * (6 + w4.toNat)) ∧
    (((0x04000000#64 : BitVec 64).ult (BitVec.setWidth 64 w5) = false) →
      ((((6#64 + BitVec.setWidth 64 w4) + BitVec.setWidth 64 w5) <<< (2 : Nat)) != apLenBv) =
        false →
      w5.toNat ≤ 0x04000000 ∧ psLen = 6 + w4.toNat + w5.toNat) := by
  have hnt0Max : w4.toNat ≤ 0x04000000 := by
    have : ¬ 0x04000000 < (BitVec.setWidth 64 w4).toNat := by simpa [BitVec.ult] using hnt0MaxB
    rw [bv32_setWidth64_toNat] at this; omega
  have hsh6 : ((6#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)).toNat = 4 * (6 + w4.toNat) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl,
      bv32_setWidth64_toNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hnt0Fit : 4 * (6 + w4.toNat) ≤ apLenBv.toNat := by
    have : ¬ apLenBv.toNat < ((6#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)).toNat := by
      simpa [BitVec.ult] using hnt0FitB
    omega
  have hoff1Nat : ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)).toNat = 4 * (5 + w4.toNat) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (5#64 : BitVec 64).toNat = 5 from rfl,
      bv32_setWidth64_toNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hrpn1Ptr : (certPtr + BitVec.ofNat 64 auxOff + apOffBv) +
      ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)) + 4#64 =
      certPtr + BitVec.ofNat 64 (auxOff + apOffBv.toNat + 4 * (6 + w4.toNat)) := by
    have hoff1Eq : ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)) =
        BitVec.ofNat 64 (4 * (5 + w4.toNat)) :=
      BitVec.eq_of_toNat_eq (by rw [hoff1Nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [hapPtrEq, hoff1Eq, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc]
    congr 1; congr 1; omega
  refine ⟨hnt0Max, hnt0Fit, hoff1Nat, hrpn1Ptr, fun hnt1MaxB htotApB => ?_⟩
  have hnt1Max : w5.toNat ≤ 0x04000000 := by
    have : ¬ 0x04000000 < (BitVec.setWidth 64 w5).toNat := by simpa [BitVec.ult] using hnt1MaxB
    rw [bv32_setWidth64_toNat] at this; omega
  have h1 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp htotApB)
  have hsh : (((6#64 + BitVec.setWidth 64 w4) + BitVec.setWidth 64 w5) <<< (2 : Nat)).toNat =
      4 * (6 + w4.toNat + w5.toNat) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_add,
      show (6#64 : BitVec 64).toNat = 6 from rfl, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsh, ← hps4] at h1; exact ⟨hnt1Max, by omega⟩

/-- WP helper for the `cpc_check_sub_ac` vmap sort-pack validation loop. -/
private theorem wp_sub_ac_vmap_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {F Rst0 : Mem 64 → Prop}
    {mapOffBv nVarsBv sortSp : BitVec 64} {lhsTid : UInt32}
    {exitExpr : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hnvMax : nVarsBv.toNat ≤ 0x04000000)
    (hvmapBnd : c.header.layout.auxOff + mapOffBv.toNat + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hvmapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + mapOffBv =
      certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + mapOffBv.toNat))
    (hsortFn : ∀ (vt : Nat), SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt vt) sortSp →
      (⟨p, c⟩ : DagView).nodeSortExt vt = (⟨p, c⟩ : DagView).nodeSortExt lhsTid.toNat)
    (hmCert0 : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
      F)) m)
    (hmSt0 : (bytes workPtr ws.state.toBytes ⋆ Rst0) m)
    (hmBufs0 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
      F)) m)
    (herr0M : Q (0#64, ()) m)
    (hkExit : (∀ k < nVarsBv.toNat,
        let vt := UInt32.ofNat (auxRd32 (cert.drop (c.header.layout.auxOff + mapOffBv.toNat))
          (4 * (1 + k))).toNat
        vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
        (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = (⟨p, c⟩ : DagView).nodeSortExt lhsTid.toNat) →
      wp Γ Q X exitExpr m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Js =>
          .cons
            (fun p =>
              .let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                  (Arg.var p.1, Arg.var nVarsBv, ())⟩ fun p_1 =>
              .jnz (Arg.var p_1.1)
                (.let_ ⟨OpCode.add i64, (Arg.imm 1, Arg.var p.1, ())⟩ fun p_2 =>
                 .let_ ⟨OpCode.shl i64, (Arg.var p_2.1, Arg.imm 2, ())⟩ fun p_3 =>
                 .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
                   (Arg.var (certPtr + BitVec.ofNat 64 c.header.layout.auxOff + mapOffBv),
                    Arg.var p_3.1, ()) fun p_4 =>
                 .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 108, ())⟩ fun p_5 =>
                 .load i32 (Arg.var p_5.1) fun ld =>
                 .let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun p_6 =>
                 .let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                     (Arg.var p_4.1, Arg.var p_6.1, ())⟩ fun p_7 =>
                 .jnz (Arg.var p_7.1) (.ret (Arg.imm 0, ()))
                   (.let_ ⟨OpCode.trunc 64 32, (Arg.var p_4.1, ())⟩ fun p_8 =>
                    .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
                      (Arg.var in0Ptr, Arg.var certPtr, Arg.var p_8.1, ()) fun p_9 =>
                    .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                        (Arg.var p_9.1, Arg.var sortSp, ())⟩ fun p_10 =>
                    .jnz (Arg.var p_10.1) (.ret (Arg.imm 0, ()))
                      (.let_ ⟨OpCode.add i64, (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
                       .jump Js.1 (Arg.var p.1, ()))))
                exitExpr) .nil)
        fun Js => .jump Js.1 (Arg.imm 0, ())) m := by
  let d : DagView := ⟨p, c⟩
  let auxOff := c.header.layout.auxOff
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = d.nNodes := by
    dsimp [d, DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]; exact htotEq
  have haNodesSz : allNodes.size = d.nNodes := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodePack := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hstTotN : ws.state.total_nodes.toNat = d.nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htotN32, htotEq]
  refine wp_loop_inv (ts := [i64])
    (fun (vBv, ()) ml => ml = m ∧ vBv.toNat ≤ nVarsBv.toNat ∧
      ∀ k < vBv.toNat,
        let vt := UInt32.ofNat (auxRd32 (cert.drop (auxOff + mapOffBv.toNat)) (4 * (1 + k))).toNat
        vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = d.nodeSortExt lhsTid.toNat)
    (fun (vBv, ()) _ => nVarsBv.toNat - vBv.toNat)
    (fun _ hJv0 => by
      c0_hfast_nogrp_nobound
      exact hJv0 (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun _ ⟨vBv, ⟨⟩⟩ ml ⟨hmlEq, hvLe, hvOk⟩ ihV => ?_)
  subst ml; dsimp only [Blocks.get_here]; c0_hstraight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : vBv.toNat < nVarsBv.toNat := by
      dsimp [Arg.val] at hvLtB; simpa [BitVec.ult] using hvLtB
    have hvOff : (((1 : Val i64) + vBv) <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + vBv.toNat) := by
      change ((1#64 + vBv) <<< (2 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
    refine ⟨certPtr, cert, auxOff + mapOffBv.toNat, _, hvmapPtrEq, hcertFit,
      by rw [hvOff]; omega, hmCert0, ?_⟩
    rw [hvOff]; c0_hstraight
    refine wp_load_state_u32 108 hmSt0 (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes ?_
    c0_hstraight; refine wp_jnz_err_ac herr0M fun hvtLtB => ?_
    let vtid64 := auxRd32 cert (auxOff + mapOffBv.toNat + 4 * (1 + vBv.toNat))
    have hvtLt : vtid64.toNat < d.nNodes := by
      dsimp [Arg.val] at hvtLtB
      have : ¬ (BitVec.setWidth 64 ws.state.total_nodes).toNat ≤ vtid64.toNat := by
        simpa [BitVec.ule] using hvtLtB
      rw [bv32_setWidth64_toNat, hstTotN] at this; omega
    have hvt32 : (BitVec.setWidth 32 vtid64).toNat = vtid64.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
    have hnpVt := hnodePack vtid64.toNat (by rw [haNodesSz]; exact hvtLt)
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
    refine ⟨true, in0, cert, _, hdag, by rw [hvt32, hnbEq]; exact hvtLt,
      by rw [hvt32]; exact hnpVt.1, hmBufs0, ?_⟩
    rw [hvt32]; c0_hstraight
    refine wp_jnz_err_ac herr0M fun hvtSpB => ?_
    have hvtSpEq : rawNodeSpack in0 cert vtid64.toNat = sortSp :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hvtSpB; exact hvtSpB)
    have hvtSort : d.nodeSortExt vtid64.toNat = d.nodeSortExt lhsTid.toNat := by
      have hvtM := hnpVt.2.2; rw [hvtSpEq] at hvtM; exact hsortFn _ hvtM
    c0_hfast_nogrp_nobound
    have hv1 : (vBv + 1#64).toNat = vBv.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine ihV (vBv + 1#64, ()) m (by dsimp only; rw [hv1]; omega)
      ⟨rfl, by rw [hv1]; omega, fun k hk => ?_⟩
    rw [hv1] at hk
    by_cases hlt : k < vBv.toNat
    · exact hvOk k hlt
    · have hkEq : k = vBv.toNat := by omega
      subst hkEq; dsimp only
      rw [auxRd32_drop, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
      exact ⟨hvtLt, hvtSort⟩
  · have hvEq : vBv.toNat = nVarsBv.toNat := by
      dsimp [Arg.val] at hvGeB
      have : ¬ vBv.toNat < nVarsBv.toNat := by simpa [BitVec.ult] using hvGeB
      omega
    exact hkExit fun k hk => hvOk k (hvEq ▸ hk)

/-- QBE expression for the post-vmap matching and byte-checking tail of `cpc_check_sub_ac`. -/
private def acTailExpr (workPtr certPtr : Val i64) (auxOff : Nat)
    (apOffBv mapOffBv apLenBv nVarsBv : BitVec 64)
    (acOpBv lhsTid rhsTid : BitVec 32) : Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
    (Arg.var (certPtr + BitVec.ofNat 64 auxOff + apOffBv), Arg.imm 16, ()) fun p =>
  .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
      (Arg.var p.1, Arg.imm 67108864, ())⟩ fun p_1 =>
  .jnz (Arg.var p_1.1) (.ret (Arg.imm 0, ()))
    (.let_ ⟨OpCode.add i64, (Arg.imm 6, Arg.var p.1, ())⟩ fun p_2 =>
     .let_ ⟨OpCode.shl i64, (Arg.var p_2.1, Arg.imm 2, ())⟩ fun p_3 =>
     .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
         (Arg.var p_3.1, Arg.var apLenBv, ())⟩ fun p_4 =>
     .jnz (Arg.var p_4.1) (.ret (Arg.imm 0, ()))
       (.let_ ⟨OpCode.add i64, (Arg.imm 5, Arg.var p.1, ())⟩ fun p_5 =>
        .let_ ⟨OpCode.shl i64, (Arg.var p_5.1, Arg.imm 2, ())⟩ fun p_6 =>
        .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
          (Arg.var (certPtr + BitVec.ofNat 64 auxOff + apOffBv), Arg.var p_6.1, ()) fun p_7 =>
        .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
            (Arg.var p_7.1, Arg.imm 67108864, ())⟩ fun p_8 =>
        .jnz (Arg.var p_8.1) (.ret (Arg.imm 0, ()))
          (.let_ ⟨OpCode.add i64, (Arg.imm 6, Arg.var p.1, ())⟩ fun p_9 =>
           .let_ ⟨OpCode.add i64, (Arg.var p_9.1, Arg.var p_7.1, ())⟩ fun p_10 =>
           .let_ ⟨OpCode.shl i64, (Arg.var p_10.1, Arg.imm 2, ())⟩ fun p_11 =>
           .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
               (Arg.var p_11.1, Arg.var apLenBv, ())⟩ fun p_12 =>
           .jnz (Arg.var p_12.1) (.ret (Arg.imm 0, ()))
             (.let_ ⟨OpCode.zext 32 64, (Arg.var acOpBv, ())⟩ fun p_13 =>
              .let_ ⟨OpCode.shl i64, (Arg.var p_13.1, Arg.imm 32, ())⟩ fun p_14 =>
              .let_ ⟨OpCode.or i64, (Arg.var nVarsBv, Arg.var p_14.1, ())⟩ fun p_15 =>
              .let_ ⟨OpCode.add i64,
                  (Arg.var (certPtr + BitVec.ofNat 64 auxOff + apOffBv), Arg.imm 20, ())⟩
                  fun p_16 =>
              .call (as := [i64, i64, i64, i64, i64, i32]) (bs := [i64]) "cpc_ac_match_rpn"
                (Arg.var workPtr, Arg.var p_16.1, Arg.var p.1,
                 Arg.var (certPtr + BitVec.ofNat 64 auxOff + mapOffBv),
                 Arg.var p_15.1, Arg.var lhsTid, ()) fun p =>
              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                  (Arg.var p.1, Arg.imm 0, ())⟩ fun p =>
              .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                (.let_ ⟨OpCode.add i64,
                     (Arg.var (certPtr + BitVec.ofNat 64 auxOff + apOffBv), Arg.var p_6.1, ())⟩
                     fun p =>
                 .let_ ⟨OpCode.add i64, (Arg.var p.1, Arg.imm 4, ())⟩ fun p =>
                 .call (as := [i64, i64, i64, i64, i64, i32]) (bs := [i64]) "cpc_ac_match_rpn"
                   (Arg.var workPtr, Arg.var p.1, Arg.var p_7.1,
                    Arg.var (certPtr + BitVec.ofNat 64 auxOff + mapOffBv),
                    Arg.var p_15.1, Arg.var rhsTid, ()) fun p =>
                 .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                     (Arg.var p.1, Arg.imm 0, ())⟩ fun p =>
                 .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                   (.let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 40, ())⟩ fun p =>
                    .load i64 (Arg.var p.1) fun ld =>
                    .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 72, ())⟩ fun p =>
                    .load i64 (Arg.var p.1) fun ld_1 =>
                    .let_ ⟨OpCode.sub i64, (Arg.var ld, Arg.var ld_1, ())⟩ fun p =>
                    .let_ ⟨OpCode.lshr i64, (Arg.var p.1, Arg.imm 4, ())⟩ fun p =>
                    .let_ ⟨OpCode.shl i64, (Arg.var p.1, Arg.imm 4, ())⟩ fun p =>
                    .group (sig := [[i64]])
                      (fun Js =>
                        .cons
                          (fun p =>
                            .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 72, ())⟩ fun p_1 =>
                            .load i64 (Arg.var p_1.1) fun ld =>
                            .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.var ld, ())⟩ fun p_2 =>
                            .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                              "ac_check_bytes"
                              (Arg.var (certPtr + BitVec.ofNat 64 auxOff + apOffBv),
                               Arg.var apLenBv, Arg.imm 0, Arg.imm 0, Arg.var p_2.1,
                               Arg.var p.1, ()) fun p =>
                            .group (sig := [[i64]])
                              (fun Js => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
                              fun Js =>
                              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  (Arg.var p.1, Arg.imm 1, ())⟩ fun p =>
                              .jnz (Arg.var p.1) (.jump Js.1 (Arg.imm 1, ()))
                                (.jump Js.1 (Arg.imm 0, ())))
                          .nil)
                      fun Js =>
                      .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                          (Arg.var p.1, Arg.imm 1073741824, ())⟩ fun p_1 =>
                      .jnz (Arg.var p_1.1) (.jump Js.1 (Arg.imm 1073741824, ()))
                        (.jump Js.1 (Arg.var p.1, ()))))))))

/-- WP helper for the `cpc_check_sub_ac` matching and `ac_check_bytes` verification tail. -/
private theorem wp_sub_ac_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAcBytes : Γ.Has "ac_check_bytes" checkBytesSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hMatch : Γ.Has "cpc_ac_match_rpn" cpcAcMatchRpnSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    {F : Mem 64 → Prop} {apOffBv apLenBv mapOffBv nVarsBv : BitVec 64} {acOpBv : BitVec 32}
    {ps : List (BitVec 32)} {cnr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat)
    (hstEq : ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
      ws.state.cur_depth)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hopcAc : s.header.opc = StepOp.subAc.toUInt16) (hflags0 : s.header.flags = 0)
    (hcnrS : (⟨p, c⟩ : DagView).nodeRec? s.header.concl.toNat = some cnr)
    (hcnrAr : cnr.ar = .inline2) (hcnrOp : cnr.op = NodeOp.eq.toUInt16)
    (hlhsLt : cnr.a0.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hrhsLt : cnr.a1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hnvPos : 0 < nVarsBv.toNat) (hnvMax : nVarsBv.toNat ≤ 0x04000000)
    (hvmapBnd : c.header.layout.auxOff + mapOffBv.toNat + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + apOffBv =
      certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + apOffBv.toNat))
    (hvmapPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + mapOffBv =
      certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + mapOffBv.toNat))
    (hps4 : 4 * ps.length = apLenBv.toNat)
    (hpsBnd : c.header.layout.auxOff + apOffBv.toNat + 4 * ps.length ≤ cert.length)
    (hpsBo : bytesOf (t := i32) ps =
      (cert.drop (c.header.layout.auxOff + apOffBv.toNat)).take apLenBv.toNat)
    (hps6 : 6 ≤ ps.length) (hps1Zero : ps[1]'(by omega) = 0#32)
    (hacOpLt16 : acOpBv.toNat < 2 ^ 16) (hacOpNeDt : acOpBv.toNat ≠ NodeOp.dtTester.toUInt16.toNat)
    (hacSortOk : acOpSortOkB (UInt32.ofBitVec acOpBv) (ps.getD 2 0#32).toNat
      ((⟨p, c⟩ : DagView).nodeSortExt cnr.a0.toNat) modeFlags = true)
    (hvOk : ∀ k < nVarsBv.toNat,
      let vt := UInt32.ofNat (auxRd32 (cert.drop (c.header.layout.auxOff + mapOffBv.toNat))
        (4 * (1 + k))).toNat
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat = (⟨p, c⟩ : DagView).nodeSortExt cnr.a0.toNat)
    (hmCert0 : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
      F)) m)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (herr0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → RawSubAcStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    wp Γ Q X (acTailExpr workPtr certPtr c.header.layout.auxOff apOffBv mapOffBv apLenBv nVarsBv
      acOpBv cnr.a0.toBitVec cnr.a1.toBitVec) m := by
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let auxOff := c.header.layout.auxOff
  let apBytes := (cert.drop (auxOff + apOffBv.toNat)).take apLenBv.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  let vmapTids := auxVmapTids (cert.drop (auxOff + mapOffBv.toNat)) 0 nVarsBv.toNat
  have hvmapLen : vmapTids.length = nVarsBv.toNat := by simp [vmapTids, auxVmapTids]
  have hvmapOk : ∀ vt ∈ vmapTids, vt.toNat < d.nNodes ∧
      d.nodeSortExt vt.toNat = d.nodeSortExt cnr.a0.toNat := by
    intro vt hvt; dsimp [vmapTids, auxVmapTids] at hvt
    rcases List.mem_map.mp hvt with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; exact hvOk k hk
  have wpApRd32 : ∀ {aOff : Arg Val i64} {idx : Nat} {cont : Tup Val [i64] → Expr Val Cont [i64]},
      (hidx : idx < ps.length) → aOff.val.toNat = 4 * idx →
      wp Γ Q X (cont (BitVec.setWidth 64 (ps[idx]'hidx), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
        (Arg.var (certPtr + BitVec.ofNat 64 auxOff + apOffBv), aOff, ()) cont) m := by
    intro aOff idx cont hidx ha hk
    apply wp_call_of_spec; dsimp only [vals]; apply hAux32
    refine ⟨certPtr, cert, auxOff + apOffBv.toNat, _, hapPtrEq, hcertFit,
      by rw [ha]; omega, hmCert0, ?_⟩
    rwa [ha, auxRd32_slice_i32 hpsBnd (by rwa [hps4]) hidx]
  dsimp only [acTailExpr]
  refine wpApRd32 (idx := 4) (by omega) rfl ?_; c0_hstraight
  let nToks0 := (ps[4]'(by omega)).toNat
  refine wp_jnz_err_ac (herr0 m hm) fun hnt0MaxB => ?_; c0_hstraight
  refine wp_jnz_err_ac (herr0 m hm) fun hnt0FitB => ?_
  rcases ac_rpn_tok_bounds (w5 := ps[5 + nToks0]'(by
    have := (ac_rpn_tok_bounds (w5 := 0#32) hapPtrEq hps4
      (by dsimp [Arg.val] at hnt0MaxB; exact hnt0MaxB)
      (by dsimp [Arg.val] at hnt0FitB; exact hnt0FitB)).2.1; omega))
    hapPtrEq hps4
    (by dsimp [Arg.val] at hnt0MaxB; exact hnt0MaxB)
    (by dsimp [Arg.val] at hnt0FitB; exact hnt0FitB) with
    ⟨hnt0Max, hnt0Fit, hoff1Nat, hrpn1Ptr, hnt1K⟩
  c0_hstraight
  refine wpApRd32 (idx := 5 + nToks0) (by omega) hoff1Nat ?_; c0_hstraight
  let nToks1 := (ps[5 + nToks0]'(by omega)).toNat
  refine wp_jnz_err_ac (herr0 m hm) fun hnt1MaxB => ?_; c0_hstraight
  refine wp_jnz_err_ac (herr0 m hm) fun htotApB => ?_
  rcases hnt1K (by dsimp [Arg.val] at hnt1MaxB; exact hnt1MaxB)
    (by dsimp [Arg.val] at htotApB; exact htotApB) with ⟨hnt1Max, hpsExact⟩
  rcases pack_nv_op_props (nVars := nVarsBv) (acOp := acOpBv) (by omega) with ⟨hnvOpLo, hnvOpHi⟩
  have hpkEq : nVarsBv ||| (BitVec.setWidth 64 acOpBv <<< (OfNat.ofNat 32 : Nat)) =
      nVarsBv ||| (BitVec.setWidth 64 acOpBv <<< 32) := rfl
  rcases bytesOf32_subslice hpsBnd (by rwa [hps4]) 5 nToks0 (by omega) with ⟨ht0Len, ht0Bo⟩
  rcases bytesOf32_subslice hpsBnd (by rwa [hps4]) (6 + nToks0) nToks1 (by omega) with
    ⟨ht1Len, ht1Bo⟩
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMatch
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, auxOff + apOffBv.toNat + 20, auxOff + mapOffBv.toNat,
    (ps.drop 5).take nToks0, F, hctx, hworkFit, hwlLe, hstEq,
    by rw [hpkEq, hnvOpLo]; exact hnvPos, by rw [hpkEq, hnvOpLo]; exact hnvMax,
    by rw [hpkEq, hnvOpHi]; exact hacOpLt16, by rw [hpkEq, hnvOpHi]; exact hacOpNeDt, hlhsLt,
    by change _ + BitVec.ofNat 64 20 = _; rw [hapPtrEq, ptr_add_ofNat_assoc],
    by rw [bv32_setWidth64_toNat]; exact ht0Len,
    by rw [ht0Len]; omega, by simpa only [ht0Len] using ht0Bo,
    hvmapPtrEq, by rw [hpkEq, hnvOpLo]; omega, hm, fun rM0 m0 hrM0_01 hm0 hrM0Ok => ?_⟩
  c0_hstraight; refine wp_jnz_err_ac (herr0 m0 hm0) fun hrM0NzB => ?_
  have hrM0 : rM0 = 1#64 :=
    hrM0_01.resolve_left (of_decide_eq_false (by dsimp [Arg.val] at hrM0NzB; exact hrM0NzB))
  have hmatch0 : AcRpnMatchesDag d (UInt16.ofNat acOpBv.toNat)
      (auxVmapTids (cert.drop (auxOff + mapOffBv.toNat)) 0 nVarsBv.toNat)
      ((ps.drop 5).take nToks0) cnr.a0.toNat := by
    have h0 := hrM0Ok hrM0; dsimp only at h0; rw [hpkEq, hnvOpLo, hnvOpHi] at h0; exact h0
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMatch
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, auxOff + apOffBv.toNat + 4 * (6 + nToks0),
    auxOff + mapOffBv.toNat, (ps.drop (6 + nToks0)).take nToks1, F,
    hctx, hworkFit, hwlLe, hstEq,
    by rw [hpkEq, hnvOpLo]; exact hnvPos, by rw [hpkEq, hnvOpLo]; exact hnvMax,
    by rw [hpkEq, hnvOpHi]; exact hacOpLt16, by rw [hpkEq, hnvOpHi]; exact hacOpNeDt, hrhsLt,
    hrpn1Ptr, by rw [bv32_setWidth64_toNat]; exact ht1Len,
    by rw [ht1Len]; omega, by simpa only [ht1Len] using ht1Bo,
    hvmapPtrEq, by rw [hpkEq, hnvOpLo]; omega, hm0, fun rM1 m1 hrM1_01 hm1 hrM1Ok => ?_⟩
  c0_hstraight; refine wp_jnz_err_ac (herr0 m1 hm1) fun hrM1NzB => ?_
  have hrM1 : rM1 = 1#64 :=
    hrM1_01.resolve_left (of_decide_eq_false (by dsimp [Arg.val] at hrM1NzB; exact hrM1NzB))
  have hmatch1 : AcRpnMatchesDag d (UInt16.ofNat acOpBv.toNat)
      (auxVmapTids (cert.drop (auxOff + mapOffBv.toNat)) 0 nVarsBv.toNat)
      ((ps.drop (6 + nToks0)).take nToks1) cnr.a1.toNat := by
    have h1 := hrM1Ok hrM1; dsimp only at h1; rw [hpkEq, hnvOpLo, hnvOpHi] at h1; exact h1
  obtain ⟨_, hmSt1⟩ := cpcWork_state_sep_ac hm1
  c0_hstraight
  refine wp_load_state_u64 40 hmSt1 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  c0_hstraight
  refine wp_load_state_u64 72 hmSt1 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstWLen, hstScr]
  have hrawSw : (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (4 : Nat)) <<< (4 : Nat)).toNat =
      (remScr / 16) * 16 := by
    have hltScr : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrOffLe workLen.isLt
    have hsub : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = remScr := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [bv64_ofNat_toNat_of_lt hltScr]; exact hscrOffLe))]
      dsimp [remScr]; rw [bv64_ofNat_toNat_of_lt hltScr]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  refine wp_join_state (fun sw : BitVec 64 => (sw, ()))
    (fun sw mx => mx = m1 ∧ sw.toNat ≤ remScr ∧ sw.toNat ≤ 0x40000000)
    (fun _ swBv mx ⟨hmxEq, hswLe, hsw30⟩ => ?_)
    (fun _ hJsw => by
      refine wp_jnz_split'
        (fun hgtB => by
          c0_hfast_nogrp_nobound
          have h : 0x40000000 <
              (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (4 : Nat)) <<< (4 : Nat)).toNat :=
            by
              dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hgtB
              simpa [BitVec.ult] using hgtB
          rw [hrawSw] at h
          exact hJsw 0x40000000#64 m1
            ⟨rfl, Nat.le_of_lt (Nat.lt_of_lt_of_le h (Nat.div_mul_le_self remScr 16)),
             Nat.le_refl _⟩)
        (fun hleB => by
          c0_hfast_nogrp_nobound
          have h : ¬ 0x40000000 <
              (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (4 : Nat)) <<< (4 : Nat)).toNat :=
            by
              dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hleB
              simpa [BitVec.ult] using hleB
          exact hJsw _ m1
            ⟨rfl, by rw [hrawSw]; exact Nat.div_mul_le_self remScr 16, Nat.le_of_not_lt h⟩))
  subst mx; (try dsimp only [Blocks.get_here]); c0_hstraight
  refine wp_load_state_u64 72 hmSt1 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_scratch_off ?_
  rw [hstScr]
  have hscrFit : scrBase.toNat + remScr < 2 ^ 64 := by
    have hltScr : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrOffLe workLen.isLt
    change (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat + (workLen.toNat - wl.scratchOff) < _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltScr,
      Nat.mod_eq_of_lt (by change wl.scratchOff ≤ workLen.toNat at hscrOffLe; omega)]
    change wl.scratchOff ≤ workLen.toNat at hscrOffLe; omega
  obtain ⟨wb, Rac, hwbL, hmAc, hUnfAc⟩ :=
    ac_mem_pack (apLen := apLenBv.toNat) hapPtrEq (by omega) hcertFit hscrFit hswLe hm1
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAcBytes
  refine ⟨apBytes, [], wb, Rac, hmAc,
    by dsimp [apBytes]; rw [List.length_take_of_le (by simp; omega)], rfl, hwbL.symm,
    by dsimp [apBytes]; rw [List.length_take_of_le (by simp; omega)]; omega,
    by decide, by omega, fun ar wb' mF hwb'L _hr01 hmF hacOk => ?_⟩
  have hmFinal : InvMem mF := hUnfAc wb' mF hwb'L hmF
  c0_hfast_nobound
  · refine hQ 1#64 mF (Or.inr rfl) hmFinal fun _ => ?_
    obtain ⟨ps', hps'Bo, hvalid⟩ := hacOk (by bv_omega : ar = 1#64)
    rw [bytesOf32_inj (hps'Bo.trans hpsBo.symm)] at hvalid
    have hm0Valid : AC.AcMode0Valid ps := hvalid.elim id fun h1 => by
      have hget1 := h1.2.2.2.1; rw [List.getElem?_eq_getElem (by omega : 1 < ps.length),
        Option.getD_some, hps1Zero] at hget1; cases hget1
    have hgd4 : (ps.getD 4 0#32).toNat = nToks0 := by
      dsimp [nToks0]; rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 4 < ps.length), Option.getD_some]
    have hgd5 : (ps.getD (5 + nToks0) 0#32).toNat = nToks1 := by
      dsimp [nToks1]; rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 5 + nToks0 < ps.length), Option.getD_some]
    exact ⟨hopcAc, hflags0, cnr, UInt32.ofBitVec acOpBv, ps, vmapTids,
      hcnrS, hcnrAr, hcnrOp, by rw [hvmapLen]; exact hnvPos, hacSortOk, hvmapOk, hm0Valid,
      by rw [hgd4, hgd5]; exact hpsExact,
      by rw [hgd4]; simpa [UInt32.toNat_ofBitVec] using hmatch0,
      by rw [hgd4, hgd5]; simpa [UInt32.toNat_ofBitVec] using hmatch1⟩
  · exact herr0 mF hmFinal

public theorem cpc_check_sub_ac_wp (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hOpOk : Γ.Has "cpc_ac_op_sort_ok" cpcAcOpSortOkSpec)
    (hMatch : Γ.Has "cpc_ac_match_rpn" cpcAcMatchRpnSpec) :
    ∀ xs m Q X, cpcCheckSubAcSpec xs m Q X → Func.wp Γ cpc_check_sub_ac_body xs m Q X := by
  have hAcBytes := has_ac_check_bytes hAgree
  rintro ⟨workPtr, stepPtr, modeFlags, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let scrBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt,
    hposEnc, _, hconclLtH, _⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = d.nNodes := by
    dsimp [d, DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]; exact htotEq
  have haNodesSz : allNodes.size = d.nNodes := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodePack := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans (workLayout_props p.header.nNodes.toNat c.header htotN32).2.2.2.2.2.2.2.2.2.2.2.1
      hwlLe
  have hcb := certLayout_bounds hcf; dsimp only at hcb; rw [← hinv.2.2.2.1] at hcb
  have hauxFit : auxOff + auxBytes ≤ cert.length := by dsimp only [auxOff, auxBytes]; omega
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, _hsPremSz, _, _hstep4, hstepBnd, _hnextLe, hhdrMatch, _, _hargAt, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with
    ⟨_, hopcW, _hflagsW, hconclW, hnPremW, hnArgW⟩
  have hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat := by
    rw [← hhdrMatch]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
    change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
    have := sh.opc_flags.isLt; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at *
    exact Nat.mod_eq_of_lt (by omega)
  have hconclNatEq : sh.concl.toNat = s.header.concl.toNat := by rw [hconclW, UInt32.toNat_ofBitVec]
  let ch := certHdrAt cert; obtain ⟨Rst0, hmSt0⟩ := cpcWork_state_sep_ac hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmBufs0 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (CpcWork.At workPtr wl remScr ws ⋆ F)) m := by
    unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm (by ac_rfl)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = d.nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]; rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htotN32, htotEq]
  have hconclLt : sh.concl.toNat < d.nNodes := by rw [hconclNatEq, ← htotEq]; exact hconclLtH
  unfold Func.wp cpc_check_sub_ac_body; refine wp_load_state_0 hmSt0 rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; rw [hstIn0, hstCert]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]; c0_hstraight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_; c0_hstraight
  refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight; refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  c0_hstraight; refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  c0_hstraight; refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  c0_hstraight
  refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hstepPtr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  c0_hstraight
  refine wp_jnz_err_ac herr0M fun hopcB => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hfl0B => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hna4B => ?_
  have hopcAc : s.header.opc = StepOp.subAc.toUInt16 := by
    have h1 := congrArg BitVec.toNat
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopcB; exact hopcB))
    apply UInt16.toNat_inj.mp; rw [hopcW, h1]; rfl
  have hflags0 : s.header.flags = 0 := by
    have h1 := congrArg BitVec.toNat
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hfl0B; exact hfl0B))
    apply UInt16.toNat_inj.mp; rw [hflagsNat, h1]; rfl
  have hsArg4 : s.header.nArg.toNat = 4 := by
    have h1 : sh.n_arg = 4#32 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hna4B; exact hna4B)
    rw [hnArgW, UInt32.toNat_ofBitVec, h1]; rfl
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  rcases nodeRec?_some_of_lt_ac hconclLt with ⟨cnr, hcnr⟩
  have hcnrS : d.nodeRec? s.header.concl.toNat = some cnr := by rwa [← hconclNatEq]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨true, in0, cert, _, hdag, by rw [hnbEq]; exact hconclLt, hmBufs0, ?_⟩
  obtain ⟨_, hmCnr⟩ := focus_rawNodeRec hdag (by rw [hnbEq]; exact hconclLt) hmBufs0
  let rawC := rawNodeRec in0 cert sh.concl.toNat; c0_hstraight
  refine wp_load_bytes_off 8 rfl (by decide) hmCnr (congrArg (_ + ·) rfl)
    (by rw [rawC.toBytes_length]; decide) (by rw [rawC.toBytes_length]; decide) rawC.slice_op_ar ?_
  c0_hstraight; refine wp_jnz_err_ac herr0M fun hcnrEqB => ?_
  rcases ac_concl_eq_props hctx hconclLt hcnr
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcnrEqB; exact hcnrEqB)) with
    ⟨hcnrAr, hcnrOp, hlhsLt, hrhsLt, hlhsBv, hrhsBv⟩
  refine wp_load_bytes_zero rfl (by decide) hmCnr rfl
    (by rw [rawC.toBytes_length]; decide) (by rw [rawC.toBytes_length]; decide) rawC.slice_a0 ?_
  c0_hstraight
  refine wp_load_bytes_off 4 rfl (by decide) hmCnr (congrArg (_ + ·) rfl)
    (by rw [rawC.toBytes_length]; decide) (by rw [rawC.toBytes_length]; decide) rawC.slice_a1 ?_
  have hnpLhs := hnodePack cnr.a0.toNat (by rw [haNodesSz]; exact hlhsLt)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
  refine ⟨true, in0, cert, _, hdag, by rw [hlhsBv, hnbEq]; exact hlhsLt,
    by rw [hlhsBv]; exact hnpLhs.1, hmBufs0, ?_⟩
  rw [hlhsBv, hrhsBv]
  let sortSp := rawNodeSpack in0 cert cnr.a0.toNat
  have hspLhs : SortPackMatches (d.nodeSortExt cnr.a0.toNat) sortSp := hnpLhs.2.2
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 1; congr 1; omega
  have haidxN : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      4 + s.header.nPrem.toNat := by
    have := sh.n_prem.isLt; change (4#64 + BitVec.setWidth 64 sh.n_prem).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      bv32_setWidth64_toNat, hnPremEq, Nat.mod_eq_of_lt (by omega)]
  have wpRdArg : ∀ {aIdx : Arg Val i64} {kOff : Nat} {cont : Tup Val [i32] → Expr Val Cont [i64]},
      kOff < 4 → aIdx.val.toNat = 4 + s.header.nPrem.toNat + kOff →
      wp Γ Q X (cont (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + kOff))), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepPtr, aIdx, ()) cont) m := by
    intro aIdx kOff cont _ ha hk
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepSub, hcertFit,
      by rw [ha]; omega, hmCert0, ?_⟩; rwa [ha]
  c0_hstraight
  refine wpRdArg (kOff := 0) (by decide) (by dsimp only [Arg.val]; rw [haidxN]; omega) ?_
  c0_hstraight
  refine wpRdArg (kOff := 1) (by decide) (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
    show (1 : Val i64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]) ?_
  c0_hstraight
  refine wpRdArg (kOff := 2) (by decide) (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
    show (2 : Val i64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]) ?_
  c0_hstraight
  refine wpRdArg (kOff := 3) (by decide) (by dsimp only [Arg.val]; rw [BitVec.toNat_add, haidxN,
    show (3 : Val i64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]) ?_
  c0_hstraight
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 0)))) = apOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)))) = apLenBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)))) = mapOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3)))) = nVarsBv
  refine wp_jnz_err_ac herr0M fun hapMod4B => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hapOLeB => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hapLLeB => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hapLMod4B => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hapGe24B => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hnvNzB => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hnvMaxB => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hmapOLeB => ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hmapLLeB => ?_
  have hauxEq : ch.aux_bytes.toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl; rw [← this, ← hinv.2.2.2.1]
  rcases ac_step_arg_bounds (certPtr := certPtr) (auxOff := auxOff)
    (by dsimp [Arg.val] at hapOLeB; exact hapOLeB) (by dsimp [Arg.val] at hapLLeB; exact hapLLeB)
    (by dsimp [Arg.val] at hapLMod4B; exact hapLMod4B)
    (by dsimp [Arg.val] at hapGe24B; exact hapGe24B)
    (by dsimp [Arg.val] at hnvNzB; exact hnvNzB) (by dsimp [Arg.val] at hnvMaxB; exact hnvMaxB)
    (by dsimp [Arg.val] at hmapOLeB; exact hmapOLeB)
    (by dsimp [Arg.val] at hmapLLeB; exact hmapLLeB)
    with ⟨hapOLe, hapLLe, hapLMod4, hapGe24, hnvPos, hnvMax, hmapOLe, hmapLLe, hapPtrEq,
      hvmapPtrEq⟩
  rw [hauxEq] at hapOLe hapLLe hmapOLe hmapLLe
  -- Carve `ps : List (BitVec 32)` from `apBytes`
  let apBytes := (cert.drop (auxOff + apOffBv.toNat)).take apLenBv.toNat
  have hapBytesLen : apBytes.length = 4 * (apLenBv.toNat / 4) := by
    dsimp [apBytes]; rw [List.length_take_of_le (by simp; omega)]; omega
  obtain ⟨ps, hpsLen, hpsBo⟩ := Common.exists_words32 (apLenBv.toNat / 4) apBytes hapBytesLen
  have hps4 : 4 * ps.length = apLenBv.toNat := by rw [hpsLen]; omega
  have hpsBnd : auxOff + apOffBv.toNat + 4 * ps.length ≤ cert.length := by omega
  have hps6 : 6 ≤ ps.length := by omega
  have wpApRd32 : ∀ {aOff : Arg Val i64} {idx : Nat} {cont : Tup Val [i64] → Expr Val Cont [i64]},
      (hidx : idx < ps.length) → aOff.val.toNat = 4 * idx →
      wp Γ Q X (cont (BitVec.setWidth 64 (ps[idx]'hidx), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
        (Arg.var (certPtr + BitVec.ofNat 64 auxOff + apOffBv), aOff, ()) cont) m := by
    intro aOff idx cont hidx ha hk
    apply wp_call_of_spec; dsimp only [vals]; apply hAux32
    refine ⟨certPtr, cert, auxOff + apOffBv.toNat, _, hapPtrEq, hcertFit,
      by rw [ha]; omega, hmCert0, ?_⟩
    rwa [ha, auxRd32_slice_i32 hpsBnd (by rwa [hps4]) hidx]
  c0_hstraight
  refine wpApRd32 (idx := 0) (by omega) rfl ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun _hmagB => ?_
  refine wpApRd32 (idx := 1) (by omega) rfl ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hm0B => ?_
  have hps1Zero : ps[1]'(by omega) = 0#32 := by
    have h1 := congrArg BitVec.toNat
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hm0B; exact hm0B))
    rw [bv32_setWidth64_toNat] at h1; exact BitVec.eq_of_toNat_eq h1
  refine wpApRd32 (idx := 3) (by omega) rfl ?_; c0_hstraight
  refine wp_jnz_err_ac herr0M fun _hnh0B => ?_
  refine wpApRd32 (idx := 2) (by omega) rfl ?_
  c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
  refine ⟨certPtr, cert, auxOff + mapOffBv.toNat, _, hvmapPtrEq, hcertFit,
    by change _ + 0 + 4 ≤ _; omega, hmCert0, ?_⟩
  rw [show (0 : Val i64).toNat = 0 from rfl]; c0_hstraight
  let acOpBv : BitVec 32 := BitVec.setWidth 32 (auxRd32 cert (auxOff + mapOffBv.toNat + 0))
  let acFlagsBv : BitVec 64 := BitVec.setWidth 64 (ps[2]'(by omega))
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOpOk
  intro rOp hrOp01 hrOpOk; c0_hstraight
  refine wp_jnz_err_ac herr0M fun hrOpNzB => ?_
  have hrOp1 : rOp = 1#64 :=
    hrOp01.resolve_left (of_decide_eq_false (by dsimp [Arg.val] at hrOpNzB; exact hrOpNzB))
  rcases hrOpOk hrOp1 with ⟨hsortSpCases, hsortOkFn⟩
  have hacSortOk : acOpSortOkB (UInt32.ofBitVec acOpBv) (ps.getD 2 0#32).toNat
      (d.nodeSortExt cnr.a0.toNat) modeFlags = true := by
    have hgd2 : (ps.getD 2 0#32).toNat = acFlagsBv.toNat := by
      dsimp [acFlagsBv]; rw [bv32_setWidth64_toNat, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 2 < ps.length), Option.getD_some]
    rw [hgd2]; exact hsortOkFn _ (sortPackMatches_disj_of_acSp hsortSpCases hspLhs)
  rcases acOpSortOkB_op_bounds hacSortOk with ⟨hacOpLt16, hacOpNeDt⟩
  change acOpBv.toNat < 2 ^ 16 at hacOpLt16
  change acOpBv.toNat ≠ NodeOp.dtTester.toUInt16.toNat at hacOpNeDt
  -- Vmap validation loop `while (v < n_vars)` + matching/byte-checking tail
  c0_hstraight
  refine wp_sub_ac_vmap_loop hSpack hAux32 hctx hcertFit hstEq htotN32 hnvMax (by omega)
    hvmapPtrEq (fun _ hvtM => sortPackMatches_eq_of_acSp hsortSpCases hvtM hspLhs)
    hmCert0 hmSt0 hmBufs0 herr0M fun hvOk => ?_
  exact wp_sub_ac_tail hAcBytes hAux32 hMatch hctx hworkFit hwlLe hscrOffLe hstEq hcertFit
    hopcAc hflags0 hcnrS hcnrAr hcnrOp hlhsLt hrhsLt hnvPos hnvMax (by omega)
    hapPtrEq hvmapPtrEq hps4 hpsBnd hpsBo hps6 hps1Zero hacOpLt16 hacOpNeDt hacSortOk
    hvOk hmCert0 hm herr0 hQ

#assert_std3 cpc_check_sub_ac_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
