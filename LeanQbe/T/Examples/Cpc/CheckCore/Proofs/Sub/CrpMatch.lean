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
# Shared `CRP1` Backwards RPN Matcher & DAG Typing Helpers (`Sub.CrpMatch`)

FrameCalc WP soundness proof (`<= std3`, `set_option framecalc.check true`, `0` `maxHeartbeats`
overrides) for `cpc_crp_match_rpn` in `Cpc.CheckCore.Src.SubAcCrpLia`, plus shared `CRP1`
byte-slice, scratch-stack, and DAG operator-typing helpers re-exported via `Sub.AcCrp`.
-/
set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap Lean.Grind LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.AC LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Shared `CRP1` Word-Slice, Scratch-Stack, & DAG Operator Typing Helpers -/

namespace CrpMatch

public theorem crp_pushInt_word_props {arg : BitVec 64} (harg : arg.toNat < 2 ^ 56) :
    ((arg <<< 8) ||| 1#64).toNat = arg.toNat * 256 + 1 ∧
    Nat.land ((arg <<< 8) ||| 1#64).toNat 255 = 1 ∧
    Nat.shiftRight ((arg <<< 8) ||| 1#64).toNat 8 = arg.toNat := by
  have hsh : (arg <<< 8).toNat = arg.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hand : ((arg <<< 8) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j _; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hj : j = 0
    · subst hj; rw [BitVec.getLsbD_shiftLeft]; simp
    · have hf : (1#64 : BitVec 64).getLsbD j = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (show (1 : Nat) < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf, Bool.and_false]
  have hor : (arg <<< 8) ||| 1#64 = (arg <<< 8) + 1#64 :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm
  have htot : ((arg <<< 8) ||| 1#64).toNat = arg.toNat * 256 + 1 := by
    rw [hor, BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨htot, ?_, ?_⟩
  · rw [htot]; change (arg.toNat * 256 + 1) &&& (2 ^ 8 - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [htot]; change (arg.toNat * 256 + 1) >>> 8 = arg.toNat
    rw [Nat.shiftRight_eq_div_pow]; omega

public theorem denoteExprK_pushInt_single {α : Type} [Ring α]
    (ctx : CommRing.Context α) {arg : BitVec 64} (harg : arg.toNat < 2 ^ 56) (extra : Nat) :
    let w := (arg <<< 8) ||| 1#64
    CommRing.denoteExprK ctx 1 (CommRing.wordStream [w] + 2 ^ 64 * extra) =
      @IntCast.intCast α Ring.intCast (CommRing.coef56K arg.toNat) := by
  intro w
  rcases crp_pushInt_word_props harg with ⟨htot, hland, hshr⟩
  have hwLt : w.toNat < 2 ^ 64 := w.isLt
  have hstream : CommRing.wordStream [w] = w.toNat := by
    simp [CommRing.wordStream, streamOf]
  have hlow : low64 (CommRing.wordStream [w] + 2 ^ 64 * extra) = w.toNat := by
    rw [hstream, low64_eq_mod, Nat.mul_comm (2 ^ 64), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hwLt]
  unfold CommRing.denoteExprK CommRing.rpnLoopK
  change List.rec (motive := fun _ => α) (OfNat.ofNat 0) (fun x _ _ => x)
    (CommRing.rpnStepK ctx (low64 (CommRing.wordStream [w] + 2 ^ 64 * extra)) []) = _
  rw [hlow]; unfold CommRing.rpnStepK; dsimp only; rw [hland, hshr]
  change CommRing.denoteInt56K (α := α) arg.toNat = _
  exact CommRing.denoteInt56K_eq_intCast arg.toNat (by omega)

public theorem nodeRec?_some_of_lt {p : Prob} {c : Cert} {nid : Nat}
    (_hp : p.nodes.size = p.header.nNodes.toNat) (_hc : c.nodesX.size = c.header.nNodesX.toNat)
    (h : nid < (⟨p, c⟩ : DagView).nNodes) :
    ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?
  dsimp only; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩

public theorem u16_eq_of_bv32 {u v : UInt16}
    (h : BitVec.ofNat 32 u.toNat = BitVec.ofNat 32 v.toNat) : u = v := by
  have hu : u.toNat < 2 ^ 16 := u.toBitVec.isLt; have hv : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  apply UInt16.toNat_inj.mp; have h2 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))] at h2
public theorem ar_eq_of_bv32 {ar want : ArityCode}
    (h : BitVec.ofNat 32 ar.toUInt16.toNat = BitVec.ofNat 32 want.toUInt16.toNat) : ar = want := by
  have h2 := congrArg BitVec.toNat h
  cases hca : ar <;> cases hcw : want <;> simp [hca, hcw, ArityCode.toUInt16] at h2 ⊢


public theorem cpcWork_state_sep {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (bytes workPtr ws.state.toBytes ⋆ R) m := by
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm; exact ⟨_, by framecalc using hm⟩

public theorem cpcWork_fact_sep {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert : List UInt8} {wl : WorkLayout} {rem : Nat}
    {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl rem ws ⋆ F) m) :
    ∃ R : Mem 64 → Prop,
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ R) m := by
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm; exact ⟨_, by framecalc using hm⟩

public theorem wp_load_u32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

public theorem bv64_sub1_toNat {x : Val i64} (hx : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = x.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx))]; rfl

public theorem wp_jnz_err {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {rv : Arg Val i64} {eF : Expr Val Cont [i64]} (herr : Q (rv.val, ()) m)
    (hf : cond.val = false → wp Γ Q X eF m) : wp Γ Q X (.jnz cond (.ret (rv, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

end CrpMatch

open CrpMatch

private theorem auxRd32_toBytes4 (w : BitVec 32) :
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

private theorem auxRd64_toBytes8 (w : BitVec 64) : auxRd64 (Int.toBytes 8 w.toInt) 0 = w := by
  have h8 : Int.toBytes 8 w.toInt =
      Int.toBytes 4 w.toInt ++ Int.toBytes 4 (w.toInt / 4294967296) := by
    dsimp only [Int.toBytes, List.cons_append, List.nil_append]
    rw [show w.toInt / 256 / 256 / 256 / 256 = w.toInt / 4294967296 by omega]
  have hw := w.isLt
  have hlo : (Int.toBytes 8 w.toInt).take 4 = Int.toBytes 4 (BitVec.setWidth 32 w).toInt := by
    rw [h8, List.take_left' (Int.toBytes_length 4 w.toInt), ← Int.toBytes_emod 4,
      ← Int.toBytes_emod 4 ((BitVec.setWidth 32 w).toInt)]; congr 1
    simp only [Int.take, BitVec.toInt_eq_msb_cond, BitVec.toNat_setWidth]
    cases (BitVec.setWidth 32 w).msb <;> cases w.msb <;>
      (simp only [Bool.false_eq_true, ↓reduceIte];
       rw [show (2 : Int) ^ (8 * 4) = 4294967296 from rfl];
       (try rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]);
       (try rw [show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from rfl]); omega)
  have hhi : ((Int.toBytes 8 w.toInt).drop 4).take 4 =
      Int.toBytes 4 (BitVec.setWidth 32 (w >>> 32)).toInt := by
    rw [show (Int.toBytes 8 w.toInt).drop 4 = Int.toBytes 4 (w.toInt / 4294967296) by
          rw [h8, List.drop_left' (Int.toBytes_length 4 w.toInt)],
      List.take_of_length_le (by simp [Int.toBytes_length]), ← Int.toBytes_emod 4,
      ← Int.toBytes_emod 4 ((BitVec.setWidth 32 (w >>> 32)).toInt)]; congr 1
    have hsw : (BitVec.setWidth 32 (w >>> 32)).toNat = w.toNat / 4294967296 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
    simp only [Int.take, BitVec.toInt_eq_msb_cond, hsw]
    cases (BitVec.setWidth 32 (w >>> 32)).msb <;> cases w.msb <;>
      (simp only [Bool.false_eq_true, ↓reduceIte];
       rw [show (2 : Int) ^ (8 * 4) = 4294967296 from rfl];
       (try rw [show (↑(2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]);
       (try rw [show (↑(2 ^ 32 : Nat) : Int) = 4294967296 from rfl]); omega)
  unfold auxRd64
  rw [← auxRd32_take (bs := Int.toBytes 8 w.toInt) (off := 0) (n := 4) (by decide), hlo,
    auxRd32_toBytes4, show 0 + 4 = 4 + 0 from rfl, ← auxRd32_drop,
    ← auxRd32_take (bs := (Int.toBytes 8 w.toInt).drop 4) (off := 0) (n := 4) (by decide),
    hhi, auxRd32_toBytes4]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      show 32 + (i - 32) = i by omega]
private theorem auxRd64_bytesOf_i64_at : ∀ (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length),
      auxRd64 (bytesOf (t := i64) ws) (8 * i) = ws[i]'hi
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) 0 = w
    have htk : ((Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).take 8) =
        Int.toBytes 8 w.toInt := List.take_left' (Int.toBytes_length 8 w.toInt)
    rw [← auxRd64_take (n := 8) (by omega), htk]; exact auxRd64_toBytes8 w
  | w :: rest, i + 1, hi => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) (8 * (i + 1)) = _
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, ← auxRd64_drop,
      List.drop_left' (Int.toBytes_length 8 w.toInt)]
    exact auxRd64_bytesOf_i64_at rest i (Nat.lt_of_succ_lt_succ hi)

private theorem auxRd64_slice_i64 {cert : List UInt8} {off : Nat} {ws : List (BitVec 64)}
    (_hbnd : off + 8 * ws.length ≤ cert.length)
    (hbs : bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length))
    {i : Nat} (hi : i < ws.length) : auxRd64 cert (off + 8 * i) = ws[i]'hi := by
  rw [← auxRd64_drop, ← auxRd64_take (n := 8 * ws.length) (by omega), ← hbs]
  exact auxRd64_bytesOf_i64_at ws i hi

private theorem validateNodeTableMode?_item_loc (mode : WfMode)
    (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo),
      validateNodeTableMode? mode pool lits sorts syms symRecs rs acc = some out →
      ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧ ∀ k (hk : k < rs.length),
        ∃ pref info, pref.size = acc.size + k ∧ ArrayPrefix pref out ∧
          out[acc.size + k]? = some info ∧
          validateNodeRecMode? mode pool lits sorts syms symRecs pref (rs[k]'hk) = some info
  | [], acc, out, h => by
    cases mode <;> simp only [validateNodeTableMode?, validateNodeTable?, Option.some.injEq] at h
    all_goals
      subst h
      exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    have hstep :
        (match validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
         | none => none
         | some info =>
           validateNodeTableMode? mode pool lits sorts syms symRecs rs (acc.push info)) =
        some out := by
      cases mode
      · simp only [validateNodeTableMode?, validateNodeTable?, validateNodeRecMode?] at h ⊢
        exact h
      · exact h
    cases hr : validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
    | none => simp [hr] at hstep
    | some info =>
      simp only [hr] at hstep
      rcases validateNodeTableMode?_item_loc mode pool lits sorts syms symRecs rs
        (acc.push info) out hstep with ⟨hp1, hsz1, hitems⟩
      have hp0 : ArrayPrefix acc (acc.push info) :=
        ⟨by rw [Array.size_push]; omega, fun i hi => by
          have hi' : i < (acc.push info).size := by rw [Array.size_push]; omega
          rw [Array.getElem?_eq_getElem hi', Array.getElem_push_lt hi]⟩
      have hpfx := arrayPrefix_trans hp0 hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget : out[acc.size]? = some info := by
          have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
          rwa [Array.getElem_push_eq] at h1
        exact ⟨acc, info, by omega, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, info', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hres'⟩

private theorem lawfulBEqNodeOp : LawfulBEq NodeOp where
  eq_of_beq {a b} h :=
    have hidx : a.ctorIdx = b.ctorIdx := _root_.of_decide_eq_true h
    (NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat hidx).trans (NodeOp.ofNat_ctorIdx b))
  rfl {a} := by change decide (a.ctorIdx = a.ctorIdx) = true; simp

private theorem isBinderNodeOp_eq_true_iff (op : NodeOp) :
    isBinderNodeOp op = true ↔ op = .forallOp ∨ op = .existsOp ∨ op = .lambdaOp := by
  unfold isBinderNodeOp
  split
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
  · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => by rcases h with h | h | h <;> contradiction⟩

private abbrev NodeOpTypingProps (d : DagView) (nid : Nat) (nr : NodeRec) (guardT : Bool) : Prop :=
  (nr.ar = .inline1 → ∃ op, NodeOp.ofUInt16? nr.op = some op ∧
    ∃ pref, pref.size = nid ∧ (∀ j (hj : j < pref.size), (pref[j]'hj).sort = d.nodeSortExt j) ∧
      checkOpTypingB pref op [nr.a0.toNat] (d.nodeSortExt nid) = true) ∧
  (nr.ar = .inline2 → (guardT = false ∨ nr.op ≠ NodeOp.dtTester.toUInt16) →
    ∃ op, NodeOp.ofUInt16? nr.op = some op ∧
      ∃ pref, pref.size = nid ∧ (∀ j (hj : j < pref.size), (pref[j]'hj).sort = d.nodeSortExt j) ∧
        checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] (d.nodeSortExt nid) = true) ∧
  (nr.ar = .pooled → nr.op ≠ NodeOp.forallOp.toUInt16 → nr.op ≠ NodeOp.existsOp.toUInt16 →
    nr.op ≠ NodeOp.lambdaOp.toUInt16 → 3 ≤ nr.a1.toNat)

private theorem node_opTyping_of_rawDagCtx {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) : NodeOpTypingProps ⟨p, c⟩ nid nr true := by
  have hinv := rawDagCtx_inv hctx
  have hallSz := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodeSort : ∀ j (hj : j < allNodes.size),
      allNodes[j].sort = (⟨p, c⟩ : DagView).nodeSortExt j := fun j hj =>
    (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj).2.1
  have hvt := hctx.2.2.2.1
  have htables : ∃ pSorts pSyms pNodes,
      validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] =
        some pNodes ∧
      validateNodeTableMode? wfMode c.poolX c.litsX allSorts allSyms (p.syms ++ c.symsX)
        c.nodesX.toList pNodes = some allNodes := by
    cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with
        ⟨_, pSorts, pSyms, pNodes, hvp, _, _, hnC', _⟩
      rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, _, _, hnP', _⟩
      exact ⟨pSorts, pSyms, pNodes, by simpa [validateNodeTableMode?] using hnP',
        by simpa [validateNodeTableMode?] using hnC'⟩
    | fullDtQuant =>
      unfold validateDagTablesMode? at hvt; by_cases hcWfB : c.wellFramedB = true
      · simp only [hcWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
          at hvt
        rcases Option.bind_eq_some_iff.mp hvt with ⟨⟨pSorts, pSyms, pNodes⟩, hvp, h1⟩
        rcases Option.bind_eq_some_iff.mp h1 with ⟨_, _, h2⟩
        rcases Option.bind_eq_some_iff.mp h2 with ⟨_, _, h3⟩
        rcases Option.bind_eq_some_iff.mp h3 with ⟨_, hnC', h4⟩
        rcases (Option.some.injEq _ _ ▸ h4 : (_, _, _) = (_, _, _)) with ⟨rfl, rfl, rfl⟩
        unfold validateProbTablesMode? at hvp; by_cases hpWfB : p.wellFramedB = true
        · simp only [hpWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
            at hvp
          rcases Option.bind_eq_some_iff.mp hvp with ⟨pS, _, hp1⟩
          rcases Option.bind_eq_some_iff.mp hp1 with ⟨pSy, _, hp2⟩
          by_cases hdtB : dtDeclsWfWithTablesB pS pSy p.dt = true
          · simp only [hdtB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp2
            rcases Option.bind_eq_some_iff.mp hp2 with ⟨pN, hnP', hp3⟩
            by_cases hab : (allBoolNodeIdsB pN p.asserts.toList &&
                allBoolNodeIdsB pN p.lemmas.toList) = true
            · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp3
              rcases hp3 with ⟨rfl, rfl, rfl⟩; exact ⟨pS, pSy, pN, hnP', hnC'⟩
            · simp [hab] at hp3
          · simp [hdtB] at hp2
        · simp [hpWfB] at hvp
      · simp [hcWfB] at hvt
  rcases htables with ⟨pSorts, pSyms, pNodes, hnP', hnC'⟩
  rcases validateNodeTableMode?_item_loc wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP' with ⟨_, hpSz, hpItems⟩
  rcases validateNodeTableMode?_item_loc wfMode c.poolX c.litsX allSorts allSyms
    (p.syms ++ c.symsX) c.nodesX.toList pNodes allNodes hnC' with ⟨hpfxPN, _, hcItems⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hpSz
  have hexRec : ∃ pool lits sorts syms symRecs pref info,
      pref.size = nid ∧ ArrayPrefix pref allNodes ∧ allNodes[nid]? = some info ∧
      validateNodeRecMode? wfMode pool lits sorts syms symRecs pref nr = some info := by
    by_cases hlt : nid < p.nodes.size
    · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hppfx, hgetP, hvn⟩
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hvn
      simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      have h2 : pNodes[nid]'(by omega) = info :=
        Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hgetP)
      exact ⟨p.pool, p.lits, pSorts, pSyms, p.syms, pref, info, hpsz,
        arrayPrefix_trans hppfx hpfxPN, (hpfxPN.2 nid (by omega)).trans (congrArg some h2), hvn⟩
    · have hltX : nid - p.nodes.size < c.nodesX.size := by
        dsimp only [DagView.nNodes] at hnid; omega
      rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with
        ⟨pref, info, hpsz, hppfx, hgetAll, hvn⟩
      rw [hpSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz hgetAll
      rw [Array.getElem_toList] at hvn
      simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
      exact ⟨c.poolX, c.litsX, allSorts, allSyms, p.syms ++ c.symsX, pref, info,
        hpsz, hppfx, hgetAll, hvn⟩
  rcases hexRec with ⟨pool, lits, sorts, syms, symRecs, pref, info, hpsz, hppfx, hgetAll, hvn⟩
  have hnidAll : nid < allNodes.size := by omega
  have hinfoSort : info.sort = (⟨p, c⟩ : DagView).nodeSortExt nid := by
    rw [← Option.some.inj ((Array.getElem?_eq_getElem hnidAll).symm.trans hgetAll),
      hnodeSort nid hnidAll]
  have hprefSort : ∀ j (hj : j < pref.size), (pref[j]'hj).sort = (⟨p, c⟩ : DagView).nodeSortExt j :=
    fun j hj => by
      have hjAll := Nat.lt_of_lt_of_le hj hppfx.1
      have h1 := hppfx.2 j hj; rw [Array.getElem?_eq_getElem hjAll] at h1
      rw [← Option.some.inj h1, hnodeSort j hjAll]
  have hfromBase : validateNodeRec? pool lits sorts syms pref nr = some info →
      NodeOpTypingProps ⟨p, c⟩ nid nr false := by
    intro hv0; unfold validateNodeRec? at hv0
    by_cases hs : nr.sortId.toNat < sorts.size
    · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind] at hv0
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => simp [hop] at hv0
      | some op =>
        have hopCode := NodeOp.toUInt16_of_ofUInt16? hop
        simp only [hop] at hv0; refine ⟨fun har => ?_, fun har _ => ?_, fun har hnf hne hnl => ?_⟩
        · simp only [har] at hv0; split at hv0 <;> first | contradiction |
            (split at hv0 <;> first | contradiction |
              (rename_i hchk; cases Option.some.inj hv0; rw [← hinfoSort]
               exact ⟨op, hop, pref, hpsz, hprefSort, hchk⟩))
        · simp only [har] at hv0; split at hv0 <;> first | contradiction |
            (split at hv0 <;> first | contradiction |
              (rename_i hchk; cases Option.some.inj hv0; rw [← hinfoSort]
               exact ⟨op, hop, pref, hpsz, hprefSort, hchk⟩))
        · simp only [har] at hv0
          have hnb : isBinderNodeOp op = false := Bool.eq_false_iff.mpr fun h => by
            rcases (isBinderNodeOp_eq_true_iff op).mp h with rfl | rfl | rfl
            · exact hnf hopCode.symm
            · exact hne hopCode.symm
            · exact hnl hopCode.symm
          let cntOk := if isBinderNodeOp op = true then nr.a1.toNat ≥ 2 else nr.a1.toNat ≥ 3
          change (if (isNonOpNodeTag op || !decide cntOk ||
              decide (nr.a0.toNat + nr.a1.toNat > pool.size)) = true then none else _) =
            some info at hv0
          cases hbad : (isNonOpNodeTag op || !decide cntOk ||
              decide (nr.a0.toNat + nr.a1.toNat > pool.size))
          · have hbad' : ¬ (isNonOpNodeTag op || !decide cntOk ||
                decide (nr.a0.toNat + nr.a1.toNat > pool.size)) = true := by simp [hbad]
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, _root_.not_or]
              at hbad'
            have hcnt : cntOk := by
              cases hd : decide cntOk
              · exfalso; exact hbad'.1.2 hd
              · exact of_decide_eq_true hd
            dsimp only [cntOk] at hcnt; simpa [hnb] using hcnt
          · simp [hbad] at hv0
    · simp [hs] at hv0
  cases wfMode with
  | qfBasic =>
    have hb := hfromBase hvn
    exact ⟨hb.1, fun har _ => hb.2.1 har (Or.inl rfl), hb.2.2⟩
  | fullDtQuant =>
    unfold validateNodeRecMode? at hvn; by_cases hs : nr.sortId.toNat < sorts.size
    · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind] at hvn
      cases hop : NodeOp.ofUInt16? nr.op with
      | none => simp [hop] at hvn
      | some op =>
        have hopCode := NodeOp.toUInt16_of_ofUInt16? hop
        refine ⟨fun har => (hfromBase (by simpa only [hop, har] using hvn)).1 har,
          fun har hnotT => ?_, fun har hnf hne hnl => ?_⟩
        · have hnotT' := hnotT.resolve_left Bool.noConfusion
          haveI : LawfulBEq NodeOp := lawfulBEqNodeOp
          have hdtF : (op == .dtTester) = false :=
            beq_false_of_ne fun h => hnotT' (by rw [← hopCode, h])
          exact (hfromBase (by simpa only [hop, har, hdtF, Bool.false_eq_true, ↓reduceIte]
            using hvn)).2.1 har (Or.inl rfl)
        · by_cases hdtU : (op == .dtUpdater) = true
          · simp only [hop, har, hdtU, ↓reduceIte] at hvn
            cases hbad : (nr.a1.toNat != 3 || decide (nr.a0.toNat + 3 > pool.size))
            · have hbad' : ¬ (nr.a1.toNat != 3 || decide (nr.a0.toNat + 3 > pool.size)) = true :=
                by simp [hbad]
              simp only [Bool.or_eq_true, bne_iff_ne, _root_.not_or, Classical.not_not] at hbad'
              omega
            · simp [hbad] at hvn
          · have hdtUF := Bool.eq_false_iff.mpr hdtU
            exact (hfromBase (by simpa only [hop, har, hdtUF, Bool.false_eq_true, ↓reduceIte]
              using hvn)).2.2 har hnf hne hnl
    · simp [hs] at hvn

private theorem cpcWork_carve_scratch_u32 {workPtr : BitVec 64} {workLen nProbNodes : Nat}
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
private theorem unpack_packed_pair64 (c0 c1 : UInt32) :
    let ab : BitVec 64 := BitVec.setWidth 64 c0.toBitVec ||| (BitVec.setWidth 64 c1.toBitVec <<< 32)
    BitVec.setWidth 32 ab = c0.toBitVec ∧ BitVec.setWidth 32 (ab >>> 32) = c1.toBitVec ∧
    (c0.toNat < noneId.toNat → ab ≠ 0xFFFFFFFFFFFFFFFF#64) := by
  intro ab
  have hlo : BitVec.setWidth 32 ab = c0.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [ab]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show i < 64 by omega]; simp [hi]
  have hhi : BitVec.setWidth 32 (ab >>> 32) = c1.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp [ab]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp [show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, hi, show i < 64 by omega,
      show 32 + i - 32 = i by omega]
  refine ⟨hlo, hhi, fun hlt hbad => ?_⟩
  have h2 := congrArg BitVec.toNat (hlo ▸ congrArg (BitVec.setWidth 32) hbad)
  rw [UInt32.toNat_toBitVec] at h2; change c0.toNat = 4294967295 at h2
  dsimp [noneId] at hlt; omega

/-! ## 4. `cpc_crp_match_rpn` Pure Algebra & WP Soundness -/

private noncomputable def crpEvalList {α : Type} [Ring α]
    (ctx : CommRing.Context α) : List (BitVec 64) → List α → List α
  | [], stk => stk
  | w :: rest, stk => crpEvalList ctx rest (CommRing.rpnStepK ctx w.toNat stk)

private theorem rpnLoopK_eq_crpEvalList {α : Type} [Ring α] (ctx : CommRing.Context α) :
    ∀ (ws : List (BitVec 64)) (extra : Nat) (stk : List α), CommRing.rpnLoopK ctx ws.length
        (CommRing.wordStream ws + 2 ^ (64 * ws.length) * extra) stk = crpEvalList ctx ws stk
  | [], _, stk => rfl
  | w :: rest, extra, stk => by
    have hhead : CommRing.wordStream (w :: rest) + 2 ^ (64 * (w :: rest).length) * extra =
        w.toNat + 2 ^ 64 * (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra) := by
      simp only [CommRing.wordStream, streamOf, List.length_cons]
      rw [show 64 * (rest.length + 1) = 64 + 64 * rest.length by omega, Nat.pow_add,
        Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have hwLt := w.isLt
    have hlow : low64 (w.toNat + 2 ^ 64 *
        (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra)) = w.toNat := by
      rw [low64_eq_mod, Nat.mul_comm (2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwLt]
    have hnext : next64 (w.toNat + 2 ^ 64 *
        (CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra)) =
        CommRing.wordStream rest + 2 ^ (64 * rest.length) * extra := by
      rw [next64_eq_div, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hwLt, Nat.zero_add]
    change CommRing.rpnLoopK ctx rest.length (next64 _) (CommRing.rpnStepK ctx (low64 _) stk) = _
    rw [hhead, hlow, hnext]
    exact rpnLoopK_eq_crpEvalList ctx rest extra (CommRing.rpnStepK ctx w.toNat stk)

private theorem denoteExprK_of_crpEvalList {α : Type} [Ring α]
    (ctx : CommRing.Context α) (ws : List (BitVec 64)) (extra : Nat) (goalVal : α)
    (heval : crpEvalList ctx ws [] = [goalVal]) : CommRing.denoteExprK ctx ws.length
      (CommRing.wordStream ws + 2 ^ (64 * ws.length) * extra) = goalVal := by
  unfold CommRing.denoteExprK; rw [rpnLoopK_eq_crpEvalList ctx ws extra [], heval]

private def crpOpAdd (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x49#32 else if prof = 1 then 0x22#32 else 0x35#32
private def crpOpSub (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x4A#32 else if prof = 1 then 0x23#32 else 0x36#32
private def crpOpNeg (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x41#32 else if prof = 1 then 0x20#32 else 0x33#32
private def crpOpMul (prof : Nat) : BitVec 32 :=
  if prof = 0 then 0x4B#32 else if prof = 1 then 0x24#32 else 0x37#32

private theorem stackVals_pop {α : Type} (f : BitVec 32 → α) (stk : List (BitVec 32))
    {sp : Nat} (hsp : sp < stk.length) :
    ((stk.take (sp + 1)).map f).reverse = f (stk[sp]'hsp) :: ((stk.take sp).map f).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hsp, Option.toList_some,
    List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

private theorem take_set_self_loc {α : Type} (stk : List α) {sp : Nat} (a : α)
    (hsp : sp < stk.length) : (stk.set sp a).take (sp + 1) = stk.take sp ++ [a] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro i hi1 hi2
    simp only [List.length_take, List.length_set] at hi1; rw [List.getElem_take]
    by_cases hlt : i < sp
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · have heq : i = sp := by omega
      subst heq
      rw [List.getElem_set_self, List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hsp)]

private theorem take_set_pair_loc {α : Type} (stk : List α) {sp : Nat} (a b : α)
    (hsp : sp + 1 < stk.length) :
    ((stk.set sp a).set (sp + 1) b).take (sp + 2) = stk.take sp ++ [a, b] := by
  have h1 := take_set_self_loc (stk.set sp a) (sp := sp + 1) b (by rw [List.length_set]; exact hsp)
  have h2 := take_set_self_loc stk (sp := sp) a (by omega)
  rw [h1, h2, List.append_assoc]; rfl

private noncomputable def CrpEvalEq {α : Type} [Ring α] (val : Nat → α)
    (ctx : CommRing.Context α) (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat)
    (sp rpos : Nat) (stkWs : List (BitVec 32)) : Prop :=
  crpEvalList ctx (insts.drop rpos) (((stkWs.take sp).map fun w => val w.toNat).reverse) =
    [match t2? with | none => val t1 | some t2 => val t1 - val t2]

private noncomputable def CrpStackSem (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat)
    (sp rpos : Nat) (stkWs : List (BitVec 32)) : Prop :=
  if prof = 0 then
    ∀ val ctx, IsBvHom d 64 val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs
  else if prof = 1 then
    ∀ val ctx, IsIntHom d val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs
  else
    ∀ (R : Type) [RealField R] ival (rval : Nat → R) ctx, IsRealHom d ival rval →
      (∀ v < vmapTids.length, ctx.get v = rval (vmapTids.getD v 0).toNat) →
      CrpEvalEq rval ctx insts t1 t2? sp rpos stkWs

private theorem crp_neg_node_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {prof : Nat} {tid : BitVec 32}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hprof : prof ≤ 2) (htid : tid.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hsort : (⟨p, c⟩ : DagView).nodeSortExt tid.toNat =
      if prof = 0 then .bv 64 else if prof = 1 then .int else .real)
    (hopAr : (rawNodeRec in0 cert tid.toNat).op_ar = (crpOpNeg prof ||| (1#32 <<< 16))) :
    let d : DagView := ⟨p, c⟩; let c0 := (rawNodeRec in0 cert tid.toNat).a0
    c0.toNat < d.nNodes ∧
    d.nodeSortExt c0.toNat = (if prof = 0 then .bv 64 else if prof = 1 then .int else .real) ∧
    (prof = 0 → ∀ val, IsBvHom d 64 val → val tid.toNat = - val c0.toNat) ∧
    (prof = 1 → ∀ val, IsIntHom d val → val tid.toNat = - val c0.toNat) ∧
    (prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval tid.toNat = - rval c0.toNat) := by
  dsimp only; have hinv := rawDagCtx_inv hctx
  rcases nodeRec?_some_of_lt hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 htid with
    ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx htid hwnr with
    ⟨_, _, _, _, ha0Eq, _, _, hopEq, harEq, _, _, hIn1, _⟩
  have hwnrAr : wnr.ar = .inline1 := ar_eq_of_bv32 (by
    rw [← harEq, hopAr]
    rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl <;> rfl)
  have hc0Lt : wnr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans (hIn1 hwnrAr).1 htid
  rw [show (rawNodeRec in0 cert tid.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec]]
  rcases (node_opTyping_of_rawDagCtx hctx htid hwnr).1 hwnrAr with
    ⟨opW, hopW, pref, hpsz, hprefS, hchk⟩
  have ha0Pref : wnr.a0.toNat < pref.size := by rw [hpsz]; exact (hIn1 hwnrAr).1
  rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl
  · have hwnrOp : wnr.op = NodeOp.bvneg.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; have hopWEq : opW = .bvneg := Option.some.inj hopW.symm; subst hopWEq
    simp only [↓reduceIte] at hsort ⊢; unfold checkOpTypingB at hchk
    simp only [List.map_cons, List.map_nil, ha0Pref, ↓reduceDIte, hprefS _ ha0Pref, hsort] at hchk
    have hc0Sort : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat = .bv 64 := by
      cases hs0 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat <;> simp [hs0] at hchk
      exact congrArg SmtSort.bv hchk.symm
    exact ⟨hc0Lt, hc0Sort, fun _ val hhom => (hhom.2 _ htid wnr hwnr hsort).1 hwnrAr hwnrOp,
      (fun h => nomatch h), (fun h => nomatch h)⟩
  · have hwnrOp : wnr.op = NodeOp.intNegOp.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; have hopWEq : opW = .intNegOp := Option.some.inj hopW.symm; subst hopWEq
    simp only [Nat.one_ne_zero, ↓reduceIte] at hsort ⊢; unfold checkOpTypingB at hchk
    simp only [List.map_cons, List.map_nil, ha0Pref, ↓reduceDIte, hprefS _ ha0Pref, hsort,
      Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
    exact ⟨hc0Lt, hchk, (fun h => nomatch h),
      fun _ val hhom => (hhom.2 _ htid wnr hwnr).1 hwnrAr hwnrOp, (fun h => nomatch h)⟩
  · have hwnrOp : wnr.op = NodeOp.realNegOp.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hopAr]; rfl)
    rw [hwnrOp] at hopW; have hopWEq : opW = .realNegOp := Option.some.inj hopW.symm; subst hopWEq
    simp only [show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte] at hsort ⊢
    unfold checkOpTypingB at hchk
    simp only [List.map_cons, List.map_nil, ha0Pref, ↓reduceDIte, hprefS _ ha0Pref, hsort,
      Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
    exact ⟨hc0Lt, hchk, (fun h => nomatch h), (fun h => nomatch h),
      fun _ R _ ival rval hhom => (hhom.2.2 _ htid wnr hwnr).2.1 hwnrAr hwnrOp⟩

private theorem crp_bin_node_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {prof opCode : Nat} {tid : BitVec 32} {c0 c1 : UInt32}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (htid : tid.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hsort : (⟨p, c⟩ : DagView).nodeSortExt tid.toNat =
      if prof = 0 then .bv 64 else if prof = 1 then .int else .real)
    (hbin : dagBinChildren? ⟨p, c⟩ tid.toNat (UInt16.ofNat (if opCode = 2 then crpOpAdd prof
        else if opCode = 3 then crpOpSub prof else crpOpMul prof).toNat) = some (c0, c1)) :
    let d : DagView := ⟨p, c⟩
    let wantSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
    c0.toNat < d.nNodes ∧ c1.toNat < d.nNodes ∧
    d.nodeSortExt c0.toNat = wantSort ∧ d.nodeSortExt c1.toNat = wantSort ∧
    (prof = 0 → ∀ val, IsBvHom d 64 val → val tid.toNat =
      if opCode = 2 then val c0.toNat + val c1.toNat
      else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) ∧
    (prof = 1 → ∀ val, IsIntHom d val → val tid.toNat =
      if opCode = 2 then val c0.toNat + val c1.toNat
      else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) ∧
    (prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval tid.toNat = if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat) :=
by
  dsimp only
  let wantU : UInt16 := UInt16.ofNat (if opCode = 2 then crpOpAdd prof
    else if opCode = 3 then crpOpSub prof else crpOpMul prof).toNat
  change dagBinChildren? ⟨p, c⟩ tid.toNat wantU = some (c0, c1) at hbin
  have hnotBnd : wantU ≠ NodeOp.forallOp.toUInt16 ∧ wantU ≠ NodeOp.existsOp.toUInt16 ∧
      wantU ≠ NodeOp.lambdaOp.toUInt16 ∧ wantU ≠ NodeOp.dtTester.toUInt16 := by
    dsimp [wantU]; rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl <;>
      rcases hopC with rfl | rfl | rfl <;> decide
  unfold dagBinChildren? at hbin; cases hwnr : (⟨p, c⟩ : DagView).nodeRec? tid.toNat with
  | none => simp [hwnr] at hbin
  | some wnr =>
    simp only [hwnr] at hbin; cases hopNe : (wnr.op != wantU)
    · simp only [hopNe, Bool.false_eq_true, ↓reduceIte] at hbin
      have hwnrOp : wnr.op = wantU :=
        Classical.byContradiction fun hne => by rw [bne_iff_ne.mpr hne] at hopNe; cases hopNe
      have hopt := node_opTyping_of_rawDagCtx hctx htid hwnr
      have hwnrAr : wnr.ar = .inline2 ∧ wnr.a0 = c0 ∧ wnr.a1 = c1 := by
        by_cases har2 : (wnr.ar == .inline2) = true
        · simp only [har2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbin
          exact ⟨by cases h : wnr.ar <;> first | rfl | (rw [h] at har2; cases har2), hbin.1, hbin.2⟩
        · simp only [har2, Bool.false_eq_true, ↓reduceIte] at hbin
          by_cases hp2 : (wnr.ar == .pooled && wnr.a1 == 2) = true
          · exfalso; simp only [Bool.and_eq_true] at hp2
            have harP : wnr.ar = .pooled := by
              cases h : wnr.ar <;> first | rfl | (rw [h] at hp2; cases hp2.1)
            have hge3 := hopt.2.2 harP (hwnrOp ▸ hnotBnd.1) (hwnrOp ▸ hnotBnd.2.1)
              (hwnrOp ▸ hnotBnd.2.2.1)
            rw [beq_iff_eq.mp hp2.2] at hge3; exact absurd hge3 (by decide)
          · simp [hp2] at hbin
      rcases hwnrAr with ⟨hAr, rfl, rfl⟩
      rcases (nodeRec_bounds_of_rawDagCtx hctx htid hwnr).2.2.2.2.2.2.2.2.2.2.2.2.1 hAr with
        ⟨hbad, _⟩ | ⟨_, ha0Lt, ha1Lt⟩
      · exact False.elim (hnotBnd.2.2.2 (hwnrOp.symm.trans hbad))
      rcases hopt.2.1 hAr (Or.inr (hwnrOp ▸ hnotBnd.2.2.2)) with
        ⟨opW, hopW, pref, hpsz, hprefS, hchk⟩
      have ha0P : wnr.a0.toNat < pref.size := hpsz ▸ ha0Lt
      have ha1P : wnr.a1.toNat < pref.size := hpsz ▸ ha1Lt
      rw [hwnrOp] at hopW; refine ⟨Nat.lt_trans ha0Lt htid, Nat.lt_trans ha1Lt htid, ?_⟩
      rcases (by omega : prof = 0 ∨ prof = 1 ∨ prof = 2) with rfl | rfl | rfl <;>
        rcases hopC with rfl | rfl | rfl
      all_goals
        have hopWEq : opW = _ := Option.some.inj hopW.symm; subst hopWEq
        simp only [↓reduceIte, Nat.one_ne_zero, show ¬ (2 = 0) by decide,
          show ¬ (2 = 1) by decide, show ¬ (3 = 2) by decide, show ¬ (5 = 2) by decide,
          show ¬ (5 = 3) by decide] at hsort hwnrOp ⊢
        unfold checkOpTypingB at hchk
        simp only [List.map_cons, List.map_nil, ha0P, ha1P, ↓reduceDIte,
          hprefS _ ha0P, hprefS _ ha1P, hsort] at hchk
      · cases hs0 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat <;> simp [hs0] at hchk
        simp only [allEqSort, Bool.and_true, beq_iff_eq] at hchk; rcases hchk with ⟨hs1, rfl⟩
        exact ⟨rfl, hs1, fun _ v h => (h.2 _ htid wnr hwnr hsort).2.1 hAr hwnrOp,
          (fun h => nomatch h), (fun h => nomatch h)⟩
      · cases hs0 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat <;> simp [hs0] at hchk
        cases hs1 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a1.toNat <;> simp [hs1] at hchk
        rcases hchk with ⟨rfl, ⟨⟩⟩
        exact ⟨rfl, rfl, fun _ v h => (h.2 _ htid wnr hwnr hsort).2.2.1 hAr hwnrOp,
          (fun h => nomatch h), (fun h => nomatch h)⟩
      · cases hs0 : (⟨p, c⟩ : DagView).nodeSortExt wnr.a0.toNat <;> simp [hs0] at hchk
        simp only [allEqSort, Bool.and_true, beq_iff_eq] at hchk; rcases hchk with ⟨hs1, rfl⟩
        exact ⟨rfl, hs1, fun _ v h => (h.2 _ htid wnr hwnr hsort).2.2.2.1 hAr hwnrOp,
          (fun h => nomatch h), (fun h => nomatch h)⟩
      · simp only [List.length_cons, List.length_nil, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1.2.1, hchk.1.2.2, (fun h => nomatch h),
          fun _ v h => (h.2 _ htid wnr hwnr).2.1 hAr hwnrOp, (fun h => nomatch h)⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
        exact ⟨hchk.1, hchk.2, (fun h => nomatch h),
          fun _ v h => (h.2 _ htid wnr hwnr).2.2.1 hAr hwnrOp, (fun h => nomatch h)⟩
      · simp only [List.length_cons, List.length_nil, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1.2.1, hchk.1.2.2, (fun h => nomatch h),
          fun _ v h => (h.2 _ htid wnr hwnr).2.2.2.1 hAr hwnrOp, (fun h => nomatch h)⟩
      · simp only [List.length_cons, List.length_nil, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1.2.1, hchk.1.2.2, (fun h => nomatch h), (fun h => nomatch h),
          fun _ _ _ _ rv h => (h.2.2 _ htid wnr hwnr).2.2.1 hAr hwnrOp⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
        exact ⟨hchk.1, hchk.2, (fun h => nomatch h), (fun h => nomatch h),
          fun _ _ _ _ rv h => (h.2.2 _ htid wnr hwnr).2.2.2.1 hAr hwnrOp⟩
      · simp only [List.length_cons, List.length_nil, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hchk.1.2.1, hchk.1.2.2, (fun h => nomatch h), (fun h => nomatch h),
          fun _ _ _ _ rv h => (h.2.2 _ htid wnr hwnr).2.2.2.2.1 hAr hwnrOp⟩
    · simp [hopNe] at hbin

private theorem crpStackSem_of_ring {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (h : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? sp rpos stkWs := by
  unfold CrpStackSem; split
  · intro val ctx _ hv; exact h val ctx hv
  · split
    · intro val ctx _ hv; exact h val ctx hv
    · intro R _ _ rval ctx _ hv; exact h rval ctx hv

private theorem crpStackSem_map {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp1 rpos1 sp2 rpos2 : Nat} {stk1 stk2 : List (BitVec 32)} (hprof : prof ≤ 2)
    (h0 : prof = 0 → ∀ val ctx, IsBvHom d 64 val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq val ctx insts t1 t2? sp2 rpos2 stk2) (h1 : prof = 1 → ∀ val ctx, IsIntHom d val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq val ctx insts t1 t2? sp2 rpos2 stk2)
    (h2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R) ctx, IsRealHom d ival rval →
      (∀ v < vmapTids.length, ctx.get v = rval (vmapTids.getD v 0).toNat) →
      CrpEvalEq rval ctx insts t1 t2? sp1 rpos1 stk1 →
      CrpEvalEq rval ctx insts t1 t2? sp2 rpos2 stk2)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp1 rpos1 stk1) :
    CrpStackSem d prof vmapTids insts t1 t2? sp2 rpos2 stk2 := by
  unfold CrpStackSem at hsem ⊢; split at hsem
  · next hp0 => rw [ite_eq_left hp0]; intro v c hh hv; exact h0 hp0 v c hh hv (hsem v c hh hv)
  · next hpNe0 =>
    rw [ite_eq_right hpNe0]; split at hsem
    · next hp1 => rw [ite_eq_left hp1]; intro v c hh hv; exact h1 hp1 v c hh hv (hsem v c hh hv)
    · next hpNe1 =>
      rw [ite_eq_right hpNe1]; intro R _ iv rv c hh hv
      exact h2 (by omega) R iv rv c hh hv (hsem R iv rv c hh hv)

private theorem crpStackSem_init_single (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : BitVec 32) (stkWs : List (BitVec 32))
    (hcap : 1 ≤ stkWs.length) :
    CrpStackSem d prof vmapTids insts t1.toNat none 1 insts.length (stkWs.set 0 t1) :=
  crpStackSem_of_ring fun _ _ _ => by
    unfold CrpEvalEq
    rw [show (stkWs.set 0 t1).take 1 = [t1] by
          simpa using take_set_self_loc stkWs (sp := 0) t1 (by omega),
      List.drop_length]; rfl

private theorem crpStackSem_init_sub (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 t2 : BitVec 32) (stkWs : List (BitVec 32))
    (hcap : 2 ≤ stkWs.length) (hlen : 1 ≤ insts.length)
    (hlast : insts[insts.length - 1]'(by omega) = 3#64) :
    CrpStackSem d prof vmapTids insts t1.toNat (some t2.toNat)
      2 (insts.length - 1) ((stkWs.set 0 t1).set 1 t2) :=
  crpStackSem_of_ring fun _ _ _ => by
    unfold CrpEvalEq
    rw [show ((stkWs.set 0 t1).set 1 t2).take 2 = [t1, t2] by
          simpa using take_set_pair_loc stkWs (sp := 0) t1 t2 (by omega),
      List.drop_eq_getElem_cons (by omega), hlast,
      show insts.length - 1 + 1 = insts.length by omega, List.drop_length]; rfl

private theorem crpStackSem_step_var {d : DagView} {prof : Nat} {cert : List UInt8}
    {vmapOff nVars : Nat} {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hop0 : (insts[rpos] &&& 0xFF#64) = 0#64) (hargLt : (insts[rpos] >>> 8).toNat < nVars)
    (hvmapEq : auxRd32 cert (vmapOff + 4 * (1 + (insts[rpos] >>> 8).toNat)) =
      BitVec.setWidth 64 (stkWs[sp]))
    (hsem : CrpStackSem d prof (auxVmapTids (cert.drop vmapOff) 0 nVars)
      insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof (auxVmapTids (cert.drop vmapOff) 0 nVars) insts t1 t2? sp rpos stkWs := by
  have hland : Nat.land (insts[rpos]).toNat 255 = 0 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hop0
  have hshr : Nat.shiftRight (insts[rpos]).toNat 8 = (insts[rpos] >>> 8).toNat := by
    rw [BitVec.toNat_ushiftRight]; rfl
  have hvmapAt : ((auxVmapTids (cert.drop vmapOff) 0 nVars).getD (insts[rpos] >>> 8).toNat 0).toNat
      = (stkWs[sp]).toNat := by
    unfold auxVmapTids
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hargLt,
      Option.map_some, Option.getD_some, Nat.add_zero, auxRd32_drop, hvmapEq,
      BitVec.toNat_setWidth, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans (stkWs[sp]).isLt (by decide)),
      Nat.mod_eq_of_lt (stkWs[sp]).isLt]
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      (∀ v < (auxVmapTids (cert.drop vmapOff) 0 nVars).length,
        ctx.get v = val ((auxVmapTids (cert.drop vmapOff) 0 nVars).getD v 0).toNat) →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs := by
    intro α _ val ctx hctxV hE; unfold CrpEvalEq at hE ⊢
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList]
    have hstep : CommRing.rpnStepK ctx (insts[rpos]).toNat
        (((stkWs.take sp).map fun w => val w.toNat).reverse) =
        ctx.get (insts[rpos] >>> 8).toNat ::
          (((stkWs.take sp).map fun w => val w.toNat).reverse) := by
      unfold CommRing.rpnStepK; dsimp only; rw [hland, hshr]; rfl
    rw [hstep, hctxV _ (by simpa [auxVmapTids] using hargLt), hvmapAt,
      ← stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  exact crpStackSem_map hprof (fun _ v c _ => hgen v c) (fun _ v c _ => hgen v c)
    (fun _ _ _ _ rv c _ => hgen rv c) hsem

private theorem crpStackSem_step_const {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hop1 : (insts[rpos] &&& 0xFF#64) = 1#64)
    (hcMatch : CrpRpnMatchesDag d prof [] [((insts[rpos] >>> 8) <<< 8) ||| 1#64]
      (stkWs[sp]).toNat none)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? sp rpos stkWs := by
  let w := insts[rpos]; let arg := w >>> 8
  have hland : Nat.land w.toNat 255 = 1 := by
    simpa [BitVec.toNat_and] using congrArg BitVec.toNat hop1
  have hshr : Nat.shiftRight w.toNat 8 = arg.toNat := by
    dsimp [arg]; rw [BitVec.toNat_ushiftRight]
  have harg56 : arg.toNat < 2 ^ 56 := by
    dsimp [arg]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := w.isLt; omega
  have hwEq : (arg <<< 8) ||| 1#64 = w := BitVec.eq_of_toNat_eq (by
    rw [(crp_pushInt_word_props harg56).1]
    have hlo : w.toNat % 256 = 1 := by
      have h1 := hland; change w.toNat &&& (2 ^ 8 - 1) = 1 at h1
      rwa [Nat.and_two_pow_sub_one_eq_mod] at h1
    have hhi : w.toNat / 256 = arg.toNat := by
      dsimp [arg]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega)
  rw [hwEq] at hcMatch; rcases hcMatch with ⟨_, hcBody⟩
  have hfin : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      CommRing.denoteExprK ctx [w].length (CommRing.wordStream [w] + 2 ^ (64 * [w].length) * 0) =
        val (stkWs[sp]).toNat →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? sp rpos stkWs := fun val ctx hv hE => by
    unfold CrpEvalEq at hE ⊢
    have hd := denoteExprK_pushInt_single (α := _) ctx harg56 0; rw [hwEq] at hd
    dsimp only [List.length_singleton] at hv
    have hst : ∀ rest : List _,
        CommRing.rpnStepK ctx w.toNat rest = val (stkWs[sp]).toNat :: rest := fun rest => by
      rw [← hv, Nat.mul_one, hd]; unfold CommRing.rpnStepK; dsimp only; rw [hland, hshr]
      exact congrArg (· :: rest) (CommRing.denoteInt56K_eq_intCast arg.toNat harg56)
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hst,
      ← stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  refine crpStackSem_map hprof (fun hp0 val ctx hhom _ => ?_) (fun hp1 val ctx hhom _ => ?_)
    (fun _ R _ iv rv ctx hhom _ => ?_) hsem
  · rw [ite_eq_left hp0] at hcBody
    exact hfin val ctx (hcBody val ctx hhom (fun _ h => nomatch h) 0)
  · rw [ite_eq_right (by omega), ite_eq_left hp1] at hcBody
    exact hfin val ctx (hcBody val ctx hhom (fun _ h => nomatch h) 0)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hcBody
    exact hfin rv ctx (hcBody R iv rv ctx hhom (fun _ h => nomatch h) 0)

private theorem word_eq_of_op_arg0 {w : BitVec 64} {k : Nat} (hk : k < 256)
    (hop : (w &&& 0xFF#64) = BitVec.ofNat 64 k) (harg : (w >>> 8) = 0#64) : w.toNat = k := by
  have hlo : w.toNat % 256 = k := by
    have h1 := congrArg BitVec.toNat hop
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))] at h1; exact h1
  have hhi : w.toNat / 256 = 0 := by
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using congrArg BitVec.toNat harg
  omega

private theorem crpStackSem_step_neg {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)} {c0 : BitVec 32}
    (hprof : prof ≤ 2) (hsp : sp < stkWs.length) (hrpos : rpos < insts.length)
    (hw4 : (insts[rpos]).toNat = 4)
    (hneg0 : prof = 0 → ∀ val, IsBvHom d 64 val → val (stkWs[sp]).toNat = - val c0.toNat)
    (hneg1 : prof = 1 → ∀ val, IsIntHom d val → val (stkWs[sp]).toNat = - val c0.toNat)
    (hneg2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval (stkWs[sp]).toNat = - rval c0.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) rpos (stkWs.set sp c0) := by
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      val (stkWs[sp]).toNat = - val c0.toNat →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) rpos (stkWs.set sp c0) := by
    intro α _ val ctx hneg hE; unfold CrpEvalEq at hE ⊢
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hw4, take_set_self_loc stkWs c0 hsp,
      List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, show CommRing.rpnStepK ctx 4 (val c0.toNat :: _) =
        (- val c0.toNat) :: _ from rfl, ← hneg,
      ← stackVals_pop (fun u => val u.toNat) stkWs hsp]; exact hE
  exact crpStackSem_map hprof (fun hp0 v c hh _ => hgen v c (hneg0 hp0 v hh))
    (fun hp1 v c hh _ => hgen v c (hneg1 hp1 v hh))
    (fun hp2 R _ iv rv c hh _ => hgen rv c (hneg2 hp2 R iv rv hh)) hsem

private theorem crpStackSem_step_bin {d : DagView} {prof opCode : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat}
    {sp rpos : Nat} {stkWs : List (BitVec 32)} {c0 c1 : UInt32}
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (hsp2 : sp + 1 < stkWs.length) (hrpos : rpos < insts.length)
    (hwOp : (insts[rpos]).toNat = opCode) (hbin0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[sp]'(by omega)).toNat = if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin1 : prof = 1 → ∀ val, IsIntHom d val → val (stkWs[sp]'(by omega)).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval (stkWs[sp]'(by omega)).toNat = if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? (sp + 1) (rpos + 1) stkWs) :
    CrpStackSem d prof vmapTids insts t1 t2? (sp + 2) rpos
      ((stkWs.set sp c0.toBitVec).set (sp + 1) c1.toBitVec) := by
  have hgen : ∀ {α : Type} [Ring α] (val : Nat → α) (ctx : CommRing.Context α),
      val (stkWs[sp]'(by omega)).toNat =
        (if opCode = 2 then val c0.toNat + val c1.toNat
         else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat) →
      CrpEvalEq val ctx insts t1 t2? (sp + 1) (rpos + 1) stkWs →
      CrpEvalEq val ctx insts t1 t2? (sp + 2) rpos
        ((stkWs.set sp c0.toBitVec).set (sp + 1) c1.toBitVec) := by
    intro α _ val ctx hbin hE; unfold CrpEvalEq at hE ⊢
    have hstep : ∀ (a b : α) (rest : List α), CommRing.rpnStepK ctx opCode (b :: a :: rest) =
        (if opCode = 2 then a + b else if opCode = 3 then a - b else a * b) :: rest := by
      intro a b rest; rcases hopC with rfl | rfl | rfl <;> rfl
    rw [List.drop_eq_getElem_cons hrpos, crpEvalList, hwOp,
      take_set_pair_loc stkWs c0.toBitVec c1.toBitVec hsp2, List.map_append]
    simp only [List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, UInt32.toNat_toBitVec]
    rw [hstep, ← hbin, ← stackVals_pop (fun u => val u.toNat) stkWs (by omega)]; exact hE
  exact crpStackSem_map hprof (fun hp0 v c hh _ => hgen v c (hbin0 hp0 v hh))
    (fun hp1 v c hh _ => hgen v c (hbin1 hp1 v hh))
    (fun hp2 R _ iv rv c hh _ => hgen rv c (hbin2 hp2 R iv rv hh)) hsem

private theorem crpRpnMatchesDag_of_sem_zero {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {stkWs : List (BitVec 32)}
    (hlen : 1 ≤ insts.length) (hsem : CrpStackSem d prof vmapTids insts t1 t2? 0 0 stkWs) :
    CrpRpnMatchesDag d prof vmapTids insts t1 t2? := by
  refine ⟨hlen, ?_⟩; unfold CrpStackSem CrpEvalEq at hsem
  simp only [List.drop_zero, List.take_zero, List.map_nil, List.reverse_nil] at hsem; split at hsem
  · next hp0 => rw [ite_eq_left hp0]; intro v c hh hv e
                exact denoteExprK_of_crpEvalList c insts e _ (hsem v c hh hv)
  · next hpNe0 =>
    rw [ite_eq_right hpNe0]; split at hsem
    · next hp1 => rw [ite_eq_left hp1]; intro v c hh hv e
                  exact denoteExprK_of_crpEvalList c insts e _ (hsem v c hh hv)
    · next hp2 => rw [ite_eq_right hp2]; intro R _ iv rv c hh hv e
                  exact denoteExprK_of_crpEvalList c insts e _ (hsem R iv rv c hh hv)

private theorem wp_store_u32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem u32_stk_addr (base : BitVec 64) (idx : Val i64) (h : idx.toNat < 2 ^ 62) :
    base + idx * (4 : Val i64) = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  change base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat)
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem bv64_sub1_add_toNat {x : Val i64} (k : Nat)
    (hx : 0 < x.toNat) (hk : x.toNat - 1 + k < 2 ^ 64) :
    ((x - (1 : Val i64)) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k := by
  change ((x - 1#64) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx)),
    show (1#64 : BitVec 64).toNat = 1 from rfl, bv64_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt hk]

private theorem wp_ternary3_select {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {xBv : Val i64} (k0 k1 : Val i64) (c0 c1 c2 : BitVec 32)
    {bodies : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]}
    (hbody : ∀ (J : Cont [i32]) (v : BitVec 32),
      v = (if xBv.toNat = k0.toNat then c0 else if xBv.toNat = k1.toNat then c1 else c2) →
      wp Γ Q X ((bodies (J, ())).get Member.here (v, ())) m) : wp Γ Q X (.group bodies fun Js =>
        .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var xBv, Arg.imm k0, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm c0, ())) (.group (sig := [[i32]])
            (fun _ => Blocks.cons (fun (p : Tup Val [i32]) => .jump Js.fst (Arg.var p.fst, ()))
              Blocks.nil) fun (Js1 : Tup Cont [[i32]]) =>
            .let_ ⟨OpCode.cmp .eq i64 .bool (by decide), (Arg.var xBv, Arg.imm k1, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.jump Js1.fst (Arg.imm c1, ()))
              (.jump Js1.fst (Arg.imm c2, ())))) m := by
  refine wp_join_same (ts := [i32])
    (fun (v, ()) =>
      v = if xBv.toNat = k0.toNat then c0 else if xBv.toNat = k1.toNat then c1 else c2)
    (fun J ⟨v, ⟨⟩⟩ hv => hbody J v hv) (fun _ hJ => ?_)
  c0_hstraight; refine wp_jnz_split' (fun h0B => ?_) (fun hn0B => ?_)
  · c0_hfast_nogrp_nobound
    have h0 : xBv = k0 := of_decide_eq_true (by dsimp only [Arg.val] at h0B; exact h0B)
    subst h0; exact hJ (c0, ()) (by simp)
  · have hn0 : xBv.toNat ≠ k0.toNat := fun h =>
      of_decide_eq_false (by dsimp only [Arg.val] at hn0B; exact hn0B) (BitVec.eq_of_toNat_eq h)
    refine wp_join_same (ts := [i32]) (fun (v, ()) => v = if xBv.toNat = k1.toNat then c1 else c2)
      (fun _ ⟨v, ⟨⟩⟩ hv => by
        dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact hJ (v, ()) (by rw [ite_eq_right hn0, hv])) (fun _ hJ1 => ?_)
    c0_hstraight; refine wp_jnz_split' (fun h1B => ?_) (fun hn1B => ?_)
    · c0_hfast_nogrp_nobound
      have h1 : xBv = k1 := of_decide_eq_true (by dsimp only [Arg.val] at h1B; exact h1B)
      subst h1; exact hJ1 (c1, ()) (by simp)
    · c0_hfast_nogrp_nobound
      have hn1 : xBv.toNat ≠ k1.toNat := fun h =>
        of_decide_eq_false (by dsimp only [Arg.val] at hn1B; exact hn1B) (BitVec.eq_of_toNat_eq h)
      exact hJ1 (c2, ()) (by rw [ite_eq_right hn1])

private noncomputable def CrpLoopInv (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat) (cap : Nat)
    (stkBase : BitVec 64) (Rframe : Mem 64 → Prop) : Tup Val [i64, i64] → Mem 64 → Prop :=
  fun (sp, rpos, ()) ml =>
    ∃ stkWs : List (BitVec 32),
      stkWs.length = cap ∧
      sp.toNat ≤ cap ∧
      rpos.toNat ≤ insts.length ∧
      (∀ k (hk : k < stkWs.length), k < sp.toNat →
        (stkWs[k]'hk).toNat < d.nNodes ∧
        d.nodeSortExt (stkWs[k]'hk).toNat =
          (if prof = 0 then .bv 64 else if prof = 1 then .int else .real)) ∧
      CrpStackSem d prof vmapTids insts t1 t2? sp.toNat rpos.toNat stkWs ∧
      (array (t := i32) stkBase stkWs ⋆ Rframe) ml

private theorem crpLoopInv_step_neg {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {cap : Nat}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {sp rpos : Val i64}
    {stkWs : List (BitVec 32)} {c0 : BitVec 32} {m1 : Mem 64}
    (hprof : prof ≤ 2) (hstkLen : stkWs.length = cap) (_hspLe : sp.toNat ≤ cap)
    (_hrposLe : rpos.toNat ≤ insts.length) (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat → (stkWs[k]'hk).toNat < d.nNodes ∧
      d.nodeSortExt (stkWs[k]'hk).toNat =
        (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (hw4 : (insts[(rpos - (1 : Val i64)).toNat]).toNat = 4) (hc0Lt : c0.toNat < d.nNodes)
    (hc0Sort : d.nodeSortExt c0.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hneg0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - val c0.toNat)
    (hneg1 : prof = 1 → ∀ val, IsIntHom d val →
      val (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - val c0.toNat)
    (hneg2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R),
      IsRealHom d ival rval → rval (stkWs[(sp - (1 : Val i64)).toNat]).toNat = - rval c0.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp.toNat rpos.toNat stkWs)
    (hm1 : (array (t := i32) stkBase (stkWs.set (sp - (1 : Val i64)).toNat c0) ⋆ Rframe) m1) :
    CrpLoopInv d prof vmapTids insts t1 t2? cap stkBase Rframe
      ((sp - (1 : Val i64)) + 1#64, rpos - (1 : Val i64), ()) m1 := by
  have hsp'Nat := CrpMatch.bv64_sub1_toNat hspPos
  have hrpos'Nat := CrpMatch.bv64_sub1_toNat hrposPos
  have hsp'1 := bv64_sub1_add_toNat 1 hspPos (by have := sp.isLt; omega)
  refine ⟨stkWs.set (sp - (1 : Val i64)).toNat c0, by simp [hstkLen],
    by rw [hsp'1]; omega, by omega, fun k hk hlt => ?_, ?_, hm1⟩
  · rw [hsp'1] at hlt
    by_cases hkeq : k = (sp - (1 : Val i64)).toNat
    · subst hkeq; simp only [List.getElem_set_self]; exact ⟨hc0Lt, hc0Sort⟩
    · rw [List.getElem_set_ne (by omega)]; exact hstkOk k (by simpa using hk) (by omega)
  · rw [hsp'1, show sp.toNat - 1 + 1 = (sp - (1 : Val i64)).toNat + 1 by omega]
    rw [show sp.toNat = (sp - (1 : Val i64)).toNat + 1 by omega,
        show rpos.toNat = (rpos - (1 : Val i64)).toNat + 1 by omega] at hsem
    exact crpStackSem_step_neg hprof hsp'Lt hrpos'Lt hw4 hneg0 hneg1 hneg2 hsem

private theorem crpLoopInv_step_bin {d : DagView} {prof opCode : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {t1 : Nat} {t2? : Option Nat} {cap : Nat}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {sp rpos : Val i64}
    {stkWs : List (BitVec 32)} {c0 c1 : UInt32} {m2 : Mem 64}
    (hprof : prof ≤ 2) (hopC : opCode = 2 ∨ opCode = 3 ∨ opCode = 5)
    (hstkLen : stkWs.length = cap) (_hrposLe : rpos.toNat ≤ insts.length)
    (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hsp2Cap : (sp - (1 : Val i64)).toNat + 2 ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat → (stkWs[k]'hk).toNat < d.nNodes ∧
      d.nodeSortExt (stkWs[k]'hk).toNat =
        (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (hwOp : (insts[(rpos - (1 : Val i64)).toNat]).toNat = opCode)
    (hc0Lt : c0.toNat < d.nNodes) (hc1Lt : c1.toNat < d.nNodes) (hc0Sort : d.nodeSortExt c0.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hc1Sort : d.nodeSortExt c1.toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hbin0 : prof = 0 → ∀ val, IsBvHom d 64 val →
      val (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin1 : prof = 1 → ∀ val, IsIntHom d val →
      val (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then val c0.toNat + val c1.toNat
        else if opCode = 3 then val c0.toNat - val c1.toNat else val c0.toNat * val c1.toNat)
    (hbin2 : prof = 2 → ∀ (R : Type) [RealField R] ival (rval : Nat → R), IsRealHom d ival rval →
      rval (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
        if opCode = 2 then rval c0.toNat + rval c1.toNat
        else if opCode = 3 then rval c0.toNat - rval c1.toNat else rval c0.toNat * rval c1.toNat)
    (hsem : CrpStackSem d prof vmapTids insts t1 t2? sp.toNat rpos.toNat stkWs)
    (hm2 : (array (t := i32) stkBase ((stkWs.set (sp - (1 : Val i64)).toNat c0.toBitVec).set
        ((sp - (1 : Val i64)).toNat + 1) c1.toBitVec) ⋆ Rframe) m2) :
    CrpLoopInv d prof vmapTids insts t1 t2? cap stkBase Rframe
      ((sp - (1 : Val i64)) + 2#64, rpos - (1 : Val i64), ()) m2 := by
  have hsp'Nat := CrpMatch.bv64_sub1_toNat hspPos
  have hrpos'Nat := CrpMatch.bv64_sub1_toNat hrposPos
  have hsp'2 := bv64_sub1_add_toNat 2 hspPos (by omega)
  refine ⟨(stkWs.set (sp - (1 : Val i64)).toNat c0.toBitVec).set
      ((sp - (1 : Val i64)).toNat + 1) c1.toBitVec,
    by simp [hstkLen], by rw [hsp'2]; omega, by omega, fun k hk hlt => ?_, ?_, hm2⟩
  · rw [hsp'2] at hlt
    by_cases hk1 : k = (sp - (1 : Val i64)).toNat + 1
    · subst hk1; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact ⟨hc1Lt, hc1Sort⟩
    · rw [List.getElem_set_ne (by omega)]
      by_cases hk0 : k = (sp - (1 : Val i64)).toNat
      · subst hk0; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact ⟨hc0Lt, hc0Sort⟩
      · rw [List.getElem_set_ne (by omega)]; exact hstkOk k (by simpa using hk) (by omega)
  · rw [hsp'2, show sp.toNat - 1 + 2 = (sp - (1 : Val i64)).toNat + 2 by omega]
    rw [show sp.toNat = (sp - (1 : Val i64)).toNat + 1 by omega,
        show rpos.toNat = (rpos - (1 : Val i64)).toNat + 1 by omega] at hsem
    exact crpStackSem_step_bin hprof hopC (by rw [hstkLen]; omega) hrpos'Lt hwOp
      hbin0 hbin1 hbin2 hsem

private theorem crpLoopInv_init_single {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {targetPair nInsts : BitVec 64} {stkWs0 : List (BitVec 32)}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {m1 : Mem 64}
    (hcap : 1 ≤ stkWs0.length) (hinstsLen : insts.length = nInsts.toNat)
    (ht2None : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = true)
    (ht1 : (BitVec.setWidth 32 targetPair).toNat < d.nNodes)
    (ht1Sort : d.nodeSortExt (BitVec.setWidth 32 targetPair).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hm1 : (array (t := i32) stkBase (stkWs0.set 0 (BitVec.setWidth 32 targetPair)) ⋆ Rframe) m1) :
    CrpLoopInv d prof vmapTids insts (BitVec.setWidth 32 targetPair).toNat
      (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
      stkWs0.length stkBase Rframe (1#64, nInsts, ()) m1 := by
  refine ⟨stkWs0.set 0 (BitVec.setWidth 32 targetPair), by simp,
    by show 1 ≤ stkWs0.length; omega, by show nInsts.toNat ≤ insts.length; omega,
    fun k _ hlt => ?_, ?_, hm1⟩
  · have hk0 : k = 0 := by change k < 1 at hlt; omega
    subst hk0; simp only [List.getElem_set_self]; exact ⟨ht1, ht1Sort⟩
  · simp only [ht2None, ↓reduceIte]
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, ← hinstsLen]
    exact crpStackSem_init_single _ _ _ insts _ stkWs0 hcap

private theorem crpLoopInv_init_sub {d : DagView} {prof : Nat} {vmapTids : List UInt32}
    {insts : List (BitVec 64)} {targetPair nInsts : BitVec 64} {stkWs0 : List (BitVec 32)}
    {stkBase : BitVec 64} {Rframe : Mem 64 → Prop} {m2 : Mem 64}
    (hcap : 2 ≤ stkWs0.length) (hnPos : 1 ≤ insts.length)
    (hnm1 : (nInsts - (1 : Val i64)).toNat = insts.length - 1)
    (ht2Some : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = false)
    (hlast3 : insts[insts.length - 1]'(by omega) = 3#64)
    (ht1 : (BitVec.setWidth 32 targetPair).toNat < d.nNodes)
    (ht1Sort : d.nodeSortExt (BitVec.setWidth 32 targetPair).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (ht2Lt : (BitVec.setWidth 32 (targetPair >>> 32)).toNat < d.nNodes)
    (ht2Sort : d.nodeSortExt (BitVec.setWidth 32 (targetPair >>> 32)).toNat =
      (if prof = 0 then .bv 64 else if prof = 1 then .int else .real))
    (hm2 : (array (t := i32) stkBase ((stkWs0.set 0 (BitVec.setWidth 32 targetPair)).set 1
        (BitVec.setWidth 32 (targetPair >>> 32))) ⋆ Rframe) m2) :
    CrpLoopInv d prof vmapTids insts (BitVec.setWidth 32 targetPair).toNat
      (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
      stkWs0.length stkBase Rframe (2#64, nInsts - (1 : Val i64), ()) m2 := by
  refine ⟨(stkWs0.set 0 (BitVec.setWidth 32 targetPair)).set 1
      (BitVec.setWidth 32 (targetPair >>> 32)),
    by simp, by show 2 ≤ stkWs0.length; omega, by rw [hnm1]; omega,
    fun k _ hlt => ?_, ?_, hm2⟩
  · rcases (by change k < 2 at hlt; omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [List.getElem_set_ne (by decide), List.getElem_set_self]; exact ⟨ht1, ht1Sort⟩
    · simp only [List.getElem_set_self]; exact ⟨ht2Lt, ht2Sort⟩
  · simp only [ht2Some, Bool.false_eq_true, ↓reduceIte]
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl, hnm1]
    exact crpStackSem_init_sub _ _ _ insts _ _ stkWs0 hcap hnPos hlast3

/-- WP helper for the RPN `op = 4` (negation) branch of `cpc_crp_match_rpn`. -/
private theorem wp_crp_match_rpn_neg {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {wfMode : WfMode} {in0Ptr certPtr workPtr workLen nvAndProf sp rpos : Val i64}
    {opNeg : Val i32}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {scrOff : Nat} {Rrest F : Mem 64 → Prop}
    {stkWs0 stkWs : List (BitVec 32)} {insts : List (BitVec 64)}
    {vmapTids : List UInt32} {t1 : Nat} {t2 : Option Nat}
    {Jnext2 : Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcapLt62 : stkWs0.length < 2 ^ 62)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hstkLen : stkWs.length = stkWs0.length)
    (hspLe : sp.toNat ≤ stkWs0.length) (hrposLe : rpos.toNat ≤ insts.length)
    (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat →
      stkWs[k].toNat < (⟨p, c⟩ : DagView).nNodes ∧
        (⟨p, c⟩ : DagView).nodeSortExt stkWs[k].toNat =
          if (nvAndProf >>> 32).toNat = 0 then .bv 64
          else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (htidLt : (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat < (⟨p, c⟩ : DagView).nNodes)
    (htidSort : (⟨p, c⟩ : DagView).nodeSortExt
      (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
      if (nvAndProf >>> 32).toNat = 0 then .bv 64
      else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hop4 : (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64) = 4#64)
    (hopNeg : opNeg = crpOpNeg (nvAndProf >>> 32).toNat)
    (hret0 : Q (0#64, ()) ml)
    (hml : (array (t := i32) (workPtr + BitVec.ofNat 64 scrOff) stkWs ⋆
      (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) ml)
    (hsem : CrpStackSem ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts t1 t2
      sp.toNat rpos.toNat stkWs)
    (hJnext2 : ∀ xs mNext,
      (match xs with
       | (spNext, ()) =>
         CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts t1 t2 stkWs0.length
           (workPtr + BitVec.ofNat 64 scrOff)
           (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)
           (spNext, rpos - (1 : Val i64), ()) mNext) →
      Jnext2 xs mNext) :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
          (Arg.var (insts[(rpos - (1 : Val i64)).toNat] >>> OfNat.ofNat 8, ()).fst,
           Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
          (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr"
            (Arg.var in0Ptr, Arg.var certPtr,
             Arg.var (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt), ()) fun p =>
            .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 8, ())⟩ fun p_1 =>
            .load i32 (Arg.var p_1.fst) fun ld =>
            .let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.imm 16, ())⟩ fun p_2 =>
            .let_ ⟨OpCode.or i32, (Arg.var opNeg, Arg.var p_2.fst, ())⟩ fun p_3 =>
            .let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                (Arg.var ld, Arg.var p_3.fst, ())⟩ fun p_4 =>
            .jnz (Arg.var p_4.fst) (.ret (Arg.imm 0, ()))
              (.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                  (Arg.var (sp - (1 : Val i64)),
                   Arg.var ((workLen - BitVec.ofNat 64 scrOff) >>> OfNat.ofNat 2), ())⟩
                  fun p_5 =>
              .jnz (Arg.var p_5.fst) (.ret (Arg.imm 0, ()))
                (.let_ ⟨OpCode.mul i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 4, ())⟩ fun p_6 =>
                .let_ ⟨OpCode.add i64,
                    (Arg.var (workPtr + BitVec.ofNat 64 scrOff), Arg.var p_6.fst, ())⟩
                    fun p_7 =>
                .load i32 (Arg.var p.fst) fun ld =>
                .store (t := i32) (Arg.var ld) (Arg.var p_7.fst)
                  (.let_ ⟨OpCode.add i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 1, ())⟩
                      fun p =>
                  .jump (Jnext2, ()).fst (Arg.var p.fst, ())))))) ml := by
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hsp'Nat := CrpMatch.bv64_sub1_toNat hspPos
  c0_hstraight; refine wp_jnz_err hret0 fun harg0B => ?_
  have harg0 : (insts[(rpos - (1 : Val i64)).toNat] >>> 8) = 0#64 :=
    bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at harg0B; exact harg0B)
  have hw4 : (insts[(rpos - (1 : Val i64)).toNat]).toNat = 4 :=
    word_eq_of_op_arg0 (by decide) hop4 harg0
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  have htidRaw : (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat <
      rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]
    rw [← hinv.2.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact htidLt
  have hmBufsL : (cpcBufs true in0Ptr in0 certPtr cert ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 scrOff) stkWs ⋆
       bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F)) ml := by
    unfold cpcBufs; simp only [↓reduceIte]; framecalc using hml
  refine ⟨true, in0, cert, _, hdag, htidRaw, hmBufsL, ?_⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag htidRaw hmBufsL
  let nr := rawNodeRec in0 cert (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat
  change (bytes (rawNodeAddr in0Ptr certPtr in0 cert _) nr.toBytes ⋆ Rnode) ml at hmNode
  c0_hstraight; refine wp_load_bytes_off 8 rfl (by decide) hmNode
    (congrArg (_ + ·) rfl) (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
  c0_hstraight; refine wp_jnz_err hret0 fun hopArB => ?_
  have hopAr : nr.op_ar = (crpOpNeg (nvAndProf >>> 32).toNat ||| (1#32 <<< 16)) := by
    rw [← hopNeg]; exact bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopArB; exact hopArB)
  c0_hstraight; refine wp_jnz_err hret0 fun _ => ?_
  refine wp_load_bytes_zero rfl (by decide) hmNode rfl
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
  refine wp_store_u32_arr _ (sp - (1 : Val i64)).toNat hsp'Lt hml
    (by dsimp only [Arg.val]; exact u32_stk_addr _ _ (by omega)) fun m1 hm1 => ?_
  c0_hfast_nogrp_nobound
  rcases crp_neg_node_props hctx hprofLe htidLt htidSort hopAr with
    ⟨hc0Lt, hc0Sort, hneg0, hneg1, hneg2⟩
  exact hJnext2 ((sp - (1 : Val i64)) + 1#64, ()) m1
    (crpLoopInv_step_neg hprofLe hstkLen hspLe hrposLe hspPos hrposPos hstkOk
      hsp'Lt hrpos'Lt hw4 hc0Lt hc0Sort hneg0 hneg1 hneg2 hsem hm1)

/-- WP helper for the RPN binary opcode (`op ∈ {2, 3, 5}`) branch of `cpc_crp_match_rpn`. -/
private theorem wp_crp_match_rpn_bin {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode}
    {in0Ptr certPtr workPtr workLen nvAndProf sp rpos : Val i64}
    {opAdd opSub opMul : Val i32}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {ws : CpcWork} {scrOff : Nat} {Rrest F : Mem 64 → Prop}
    {stkWs0 stkWs : List (BitVec 32)} {insts : List (BitVec 64)}
    {vmapTids : List UInt32} {t1 : Nat} {t2 : Option Nat}
    {Jnext2 : Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcapLt62 : stkWs0.length < 2 ^ 62)
    (hprofLe : (nvAndProf >>> 32).toNat ≤ 2)
    (hcapBv : ((workLen - BitVec.ofNat 64 scrOff) >>> (2 : Nat)).toNat = stkWs0.length)
    (hstkLen : stkWs.length = stkWs0.length)
    (hrposLe : rpos.toNat ≤ insts.length)
    (hspPos : 0 < sp.toNat) (hrposPos : 0 < rpos.toNat)
    (hstkOk : ∀ k (hk : k < stkWs.length), k < sp.toNat →
      stkWs[k].toNat < (⟨p, c⟩ : DagView).nNodes ∧
        (⟨p, c⟩ : DagView).nodeSortExt stkWs[k].toNat =
          if (nvAndProf >>> 32).toNat = 0 then .bv 64
          else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length)
    (hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length)
    (htidLt : (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat < (⟨p, c⟩ : DagView).nNodes)
    (htidSort : (⟨p, c⟩ : DagView).nodeSortExt
      (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat =
      if (nvAndProf >>> 32).toNat = 0 then .bv 64
      else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hopAdd : opAdd = crpOpAdd (nvAndProf >>> 32).toNat)
    (hopSub : opSub = crpOpSub (nvAndProf >>> 32).toNat)
    (hopMul : opMul = crpOpMul (nvAndProf >>> 32).toNat)
    (hret0 : Q (0#64, ()) ml)
    (hml : (array (t := i32) (workPtr + BitVec.ofNat 64 scrOff) stkWs ⋆
      (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) ml)
    (hsem : CrpStackSem ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts t1 t2
      sp.toNat rpos.toNat stkWs)
    (hJnext2 : ∀ xs mNext,
      (match xs with
       | (spNext, ()) =>
         CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts t1 t2 stkWs0.length
           (workPtr + BitVec.ofNat 64 scrOff)
           (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)
           (spNext, rpos - (1 : Val i64), ()) mNext) →
      Jnext2 xs mNext) :
    wp Γ Q X
      (.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
              (Arg.var (insts[(rpos - (1 : Val i64)).toNat] >>> OfNat.ofNat 8, ()).fst,
               Arg.imm 0, ())⟩ fun p =>
          .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
            (.group (sig := [[i32]])
              (fun _ => Blocks.cons (fun p =>
                .call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_bin_children"
                  (Arg.var in0Ptr, Arg.var certPtr,
                   Arg.var (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt), Arg.var p.fst, ()) fun p =>
                .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                    (Arg.var p.fst, Arg.imm 18446744073709551615, ())⟩ fun p_1 =>
                .jnz (Arg.var p_1.fst) (.ret (Arg.imm 0, ()))
                  (.let_ ⟨OpCode.add i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 2, ())⟩ fun p_2 =>
                  .let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
                      (Arg.var p_2.fst,
                       Arg.var ((workLen - BitVec.ofNat 64 scrOff) >>> OfNat.ofNat 2), ())⟩
                      fun p_3 =>
                  .jnz (Arg.var p_3.fst) (.ret (Arg.imm 0, ()))
                    (.let_ ⟨OpCode.mul i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 4, ())⟩
                        fun p_4 =>
                    .let_ ⟨OpCode.add i64,
                        (Arg.var (workPtr + BitVec.ofNat 64 scrOff), Arg.var p_4.fst, ())⟩
                        fun p_5 =>
                    .let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p_6 =>
                    .store (t := i32) (Arg.var p_6.fst) (Arg.var p_5.fst)
                      (.let_ ⟨OpCode.add i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 1, ())⟩
                          fun p_7 =>
                      .let_ ⟨OpCode.mul i64, (Arg.var p_7.fst, Arg.imm 4, ())⟩ fun p_8 =>
                      .let_ ⟨OpCode.add i64,
                          (Arg.var (workPtr + BitVec.ofNat 64 scrOff), Arg.var p_8.fst, ())⟩
                          fun p_9 =>
                      .let_ ⟨OpCode.lshr i64, (Arg.var p.fst, Arg.imm 32, ())⟩ fun p =>
                      .let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p =>
                      .store (t := i32) (Arg.var p.fst) (Arg.var p_9.fst)
                        (.let_ ⟨OpCode.add i64, (Arg.var (sp - (1 : Val i64)), Arg.imm 2, ())⟩
                            fun p =>
                        .jump (Jnext2, ()).fst (Arg.var p.fst, ()))))))
                Blocks.nil)
              fun Js =>
              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                  (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
                   Arg.imm 2, ())⟩ fun p =>
              .jnz (Arg.var p.fst) (.jump Js.fst (Arg.var opAdd, ()))
                (.group (sig := [[i32]])
                  (fun _ => Blocks.cons (fun p => .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                  fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
                       Arg.imm 3, ())⟩ fun p =>
                  .jnz (Arg.var p.fst) (.jump Js.fst (Arg.var opSub, ()))
                    (.jump Js.fst (Arg.var opMul, ())))))
          Blocks.nil)
        fun Js =>
        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
            (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
             Arg.imm 2, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst ())
          (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
               Arg.imm 3, ())⟩ fun p =>
          .jnz (Arg.var p.fst) (.jump Js.fst ())
            (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                (Arg.var (insts[(rpos - (1 : Val i64)).toNat] &&& 255, ()).fst,
                 Arg.imm 5, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst ()) (.ret (Arg.imm 0, ()))))) ml := by
  refine wp_join0_same
    ((insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 2 ∨
     (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 3 ∨
     (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat = 5)
    (fun _ hopC => ?_) (fun _ hJbin => ?_)
  · have hsp'Nat := CrpMatch.bv64_sub1_toNat hspPos
    have hrpos'Nat := CrpMatch.bv64_sub1_toNat hrposPos
    dsimp only [Blocks.get_here]; c0_hstraight
    refine wp_jnz_err hret0 fun harg0B => ?_
    have harg0 : (insts[(rpos - (1 : Val i64)).toNat] >>> 8) = 0#64 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at harg0B; exact harg0B)
    have hwOp : (insts[(rpos - (1 : Val i64)).toNat]).toNat =
        (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat := by
      have hlt256 : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat < 256 := by
        rcases hopC with h | h | h <;> omega
      have hopEq : (insts[(rpos - (1 : Val i64)).toNat] &&& 0xFF#64) =
          BitVec.ofNat 64 (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)).toNat := by
        rw [BitVec.ofNat_toNat]; rfl
      exact word_eq_of_op_arg0 hlt256 hopEq harg0
    refine wp_ternary3_select 2 3 opAdd opSub opMul fun _ wantW hwant => ?_
    dsimp only [Blocks.get_here]; rw [hopAdd, hopSub, hopMul] at hwant
    change ((insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 2 ∨
            (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 3 ∨
            (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 5) at hopC
    change wantW =
      (if (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 2 then
         crpOpAdd (nvAndProf >>> 32).toNat
       else if (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64).toNat = 3 then
         crpOpSub (nvAndProf >>> 32).toNat
       else crpOpMul (nvAndProf >>> 32).toNat) at hwant
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBin
    have hwantLt16 : wantW.toNat < 2 ^ 16 := by
      rw [hwant]
      rcases hopC with ho | ho | ho <;> rw [ho] <;>
        rcases (by omega : (nvAndProf >>> 32).toNat = 0 ∨
            (nvAndProf >>> 32).toNat = 1 ∨ (nvAndProf >>> 32).toNat = 2) with hp | hp | hp <;>
        rw [hp] <;> decide
    have hmIn0CertL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 scrOff) stkWs ⋆
         bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F)) ml := by framecalc using hml
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctx, htidLt, hwantLt16, hmIn0CertL, ?_⟩
    c0_hstraight; refine wp_jnz_err hret0 fun habGoodB => ?_
    cases hbinEq : dagBinChildren? ⟨p, c⟩
        (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat (UInt16.ofNat wantW.toNat) with
    | none => dsimp only [Arg.val] at habGoodB; rw [hbinEq] at habGoodB; simp at habGoodB
    | some pair =>
      rcases pair with ⟨c0, c1⟩; dsimp only; c0_hstraight
      refine wp_jnz_err hret0 fun hsp2CapB => ?_
      have hsp'2 := bv64_sub1_add_toNat 2 hspPos (by omega)
      have hsp2Cap : (sp - (1 : Val i64)).toNat + 2 ≤ stkWs0.length := by
        dsimp only [Arg.val] at hsp2CapB
        have hnot : ¬ ((workLen - BitVec.ofNat 64 scrOff) >>> (2 : Nat)).toNat
            < ((sp - (1 : Val i64)) + 2#64).toNat := by simpa [BitVec.ult] using hsp2CapB
        rw [hcapBv, hsp'2] at hnot; omega
      rcases unpack_packed_pair64 c0 c1 with ⟨habLo, habHi, _⟩
      c0_hstraight; rw [habLo]
      refine wp_store_u32_arr _ (sp - (1 : Val i64)).toNat hsp'Lt hml
        (by dsimp only [Arg.val]; exact u32_stk_addr _ _ (by omega)) fun m1 hm1 => ?_
      c0_hstraight; rw [habHi]; have hsp'1 := bv64_sub1_add_toNat 1 hspPos (by omega)
      refine wp_store_u32_arr _ ((sp - (1 : Val i64)).toNat + 1) (by simp [hstkLen]; omega) hm1
        (by dsimp only [Arg.val]
            have h1 : ((sp - (1 : Val i64)) + (1 : Val i64)).toNat =
                (sp - (1 : Val i64)).toNat + 1 := by
              change ((sp - (1 : Val i64)) + 1#64).toNat = _; omega
            rw [u32_stk_addr _ ((sp - (1 : Val i64)) + (1 : Val i64)) (by rw [h1]; omega), h1])
        fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound; rw [hwant] at hbinEq
      rcases crp_bin_node_props hctx hprofLe hopC htidLt htidSort hbinEq with
        ⟨hc0Lt, hc1Lt, hc0Sort, hc1Sort, hbin0, hbin1, hbin2⟩
      exact hJnext2 ((sp - (1 : Val i64)) + 2#64, ()) m2
        (crpLoopInv_step_bin hprofLe hopC hstkLen hrposLe hspPos hrposPos hsp2Cap (by omega)
          hstkOk hsp'Lt hrpos'Lt hwOp hc0Lt hc1Lt hc0Sort hc1Sort hbin0 hbin1 hbin2 hsem hm2)
  · c0_hstraight; refine wp_jnz_split' (fun h2B => ?_) (fun _ => ?_)
    · c0_hfast_nogrp_nobound
      have heq : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)) = 2#64 :=
        of_decide_eq_true (by dsimp only [Arg.val] at h2B; exact h2B)
      exact hJbin (Or.inl (by rw [heq]; rfl))
    · c0_hstraight; refine wp_jnz_split' (fun h3B => ?_) (fun _ => ?_)
      · c0_hfast_nogrp_nobound
        have heq : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)) = 3#64 :=
          of_decide_eq_true (by dsimp only [Arg.val] at h3B; exact h3B)
        exact hJbin (Or.inr (Or.inl (by rw [heq]; rfl)))
      · c0_hstraight; refine wp_jnz_split' (fun h5B => ?_) (fun _ => ?_)
        · c0_hfast_nogrp_nobound
          have heq : (insts[(rpos - (1 : Val i64)).toNat] &&& (255 : Val i64)) = 5#64 :=
            of_decide_eq_true (by dsimp only [Arg.val] at h5B; exact h5B)
          exact hJbin (Or.inr (Or.inr (by rw [heq]; rfl)))
        · c0_hfast_nogrp_nobound; exact hret0

/-- WP helper for initial stack setup (`target2` single vs pair) in `cpc_crp_match_rpn`. -/
private theorem wp_crp_match_rpn_init {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {in0Ptr certPtr rpnPtr workPtr nInsts nvAndProf targetPair : Val i64}
    {cert in0 : List UInt8} {p : Prob} {c : Cert}
    {ws : CpcWork} {rpnOff scrOff : Nat} {Rrest F : Mem 64 → Prop}
    {stkWs0 : List (BitVec 32)} {insts : List (Val i64)} {vmapTids : List UInt32}
    {Jinit : Cont [i64, i64]}
    (herr0 : Q (0#64, ()) m)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hrpnPtr : rpnPtr = certPtr + BitVec.ofNat 64 rpnOff)
    (hinstsLen : insts.length = nInsts.toNat)
    (hrpnBnd : rpnOff + 8 * insts.length ≤ cert.length)
    (hrpnBytes : bytesOf insts = (cert.drop rpnOff).take (8 * insts.length))
    (hcapGe4 : 4 ≤ stkWs0.length) (hnPos : 1 ≤ insts.length)
    (ht1 : (BitVec.setWidth 32 targetPair).toNat < (⟨p, c⟩ : DagView).nNodes)
    (ht1Sort : (⟨p, c⟩ : DagView).nodeSortExt (BitVec.setWidth 32 targetPair).toNat =
      if (nvAndProf >>> 32).toNat = 0 then .bv 64
      else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (ht2Opt : ∀ t2,
      (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
       else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat) = some t2 →
      t2 < (⟨p, c⟩ : DagView).nNodes ∧
        (⟨p, c⟩ : DagView).nodeSortExt t2 =
          if (nvAndProf >>> 32).toNat = 0 then .bv 64
          else if (nvAndProf >>> 32).toNat = 1 then .int else .real)
    (hmArr0 : (array (t := i32) (workPtr + BitVec.ofNat 64 scrOff) stkWs0 ⋆
      (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m)
    (hJinit : ∀ xs mInit,
      (match xs with
       | (sp0, rpos0, ()) =>
         CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat vmapTids insts
           (BitVec.setWidth 32 targetPair).toNat
           (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
            else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
           stkWs0.length (workPtr + BitVec.ofNat 64 scrOff)
           (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)
           (sp0, rpos0, ()) mInit) →
      Jinit xs mInit) :
    wp Γ Q X
      (.jnz (Arg.var (BitVec.setWidth 32 (targetPair >>> OfNat.ofNat 32) == 4294967295, ()).fst)
        (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p =>
          .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
          .let_ ⟨OpCode.add i64,
              (Arg.var (workPtr + BitVec.ofNat 64 scrOff, ()).fst, Arg.var p.fst, ())⟩ fun p =>
          .store (t := i32) (Arg.var (BitVec.setWidth 32 targetPair, ()).fst) (Arg.var p.fst)
            (.jump (Jinit, ()).fst (Arg.imm 1, Arg.var nInsts, ())))
        (.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
            (Arg.var nInsts, Arg.imm 3, ())⟩ fun p =>
          .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
            (.let_ ⟨OpCode.sub i64, (Arg.var nInsts, Arg.imm 1, ())⟩ fun p =>
            .let_ ⟨OpCode.shl i64, (Arg.var p.fst, Arg.imm 3, ())⟩ fun p =>
            .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64"
                (Arg.var rpnPtr, Arg.var p.fst, ()) fun p =>
            .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by decide), (Arg.var p.fst, Arg.imm 3, ())⟩
                fun p =>
            .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
              (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p =>
              .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
              .let_ ⟨OpCode.add i64,
                  (Arg.var (workPtr + BitVec.ofNat 64 scrOff, ()).fst, Arg.var p.fst, ())⟩
                  fun p =>
              .store (t := i32) (Arg.var (BitVec.setWidth 32 targetPair, ()).fst) (Arg.var p.fst)
                (.let_ ⟨OpCode.sext 32 64, (Arg.imm 1, ())⟩ fun p =>
                .let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
                .let_ ⟨OpCode.add i64,
                    (Arg.var (workPtr + BitVec.ofNat 64 scrOff, ()).fst, Arg.var p.fst, ())⟩
                    fun p =>
                .store (t := i32)
                    (Arg.var (BitVec.setWidth 32 (targetPair >>> OfNat.ofNat 32), ()).fst)
                    (Arg.var p.fst)
                  (.let_ ⟨OpCode.sub i64, (Arg.var nInsts, Arg.imm 1, ())⟩ fun p =>
                  .jump (Jinit, ()).fst (Arg.imm 2, Arg.var p.fst, ()))))))) m := by
  c0_hstraight; refine wp_jnz_split' (fun ht2NoneB => ?_) (fun ht2SomeB => ?_)
  · have ht2None : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = true := by
      dsimp only [Arg.val] at ht2NoneB; exact beq_iff_eq.mpr (of_decide_eq_true ht2NoneB)
    c0_hstraight
    refine wp_store_u32_arr _ 0 (by omega) hmArr0
      (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_
    c0_hfast_nogrp_nobound
    exact hJinit (1#64, nInsts, ()) m1
      (crpLoopInv_init_single (by omega) hinstsLen ht2None ht1 ht1Sort hm1)
  · have ht2Some : (BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32) = false := by
      dsimp only [Arg.val] at ht2SomeB
      exact Bool.eq_false_iff.mpr fun h => of_decide_eq_false ht2SomeB (beq_iff_eq.mp h)
    rcases ht2Opt (BitVec.setWidth 32 (targetPair >>> 32)).toNat (by simp [ht2Some]) with
      ⟨ht2Lt, ht2Sort⟩
    c0_hstraight; refine wp_jnz_err herr0 fun hnGe3B => ?_
    have hnGe3 : 3 ≤ insts.length := by
      dsimp only [Arg.val] at hnGe3B
      have : ¬ nInsts.toNat < 3 := by simpa [BitVec.ult] using hnGe3B
      omega
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
    have hnm1 : (nInsts - (1 : Val i64)).toNat = insts.length - 1 := by
      rw [CrpMatch.bv64_sub1_toNat (by omega), hinstsLen]
    have hnm1Shl : ((nInsts - (1 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat =
        8 * (insts.length - 1) := by
      change ((nInsts - (1 : Val i64)) <<< (3 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, hnm1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hmCert0 : (bytes certPtr cert ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 scrOff) stkWs0 ⋆
         bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ F)) m := by
      framecalc using hmArr0
    refine ⟨certPtr, cert, rpnOff, _, hrpnPtr, hcertFit, by rw [hnm1Shl]; omega, hmCert0, ?_⟩
    rw [hnm1Shl, auxRd64_slice_i64 hrpnBnd hrpnBytes (by omega)]; c0_hstraight
    refine wp_jnz_err herr0 fun hlast3B => ?_
    have hlast3 : insts[insts.length - 1]'(by omega) = 3#64 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hlast3B; exact hlast3B)
    c0_hstraight
    refine wp_store_u32_arr _ 0 (by omega) hmArr0
      (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_
    c0_hstraight
    refine wp_store_u32_arr _ 1 (by simp; omega) hm1
      (by dsimp only [Arg.val]; rfl) fun m2 hm2 => ?_
    c0_hfast_nogrp_nobound
    exact hJinit (2#64, nInsts - (1 : Val i64), ()) m2
      (crpLoopInv_init_sub (by omega) hnPos hnm1 ht2Some hlast3 ht1 ht1Sort ht2Lt ht2Sort hm2)

/-- WP correctness theorem for `cpc_crp_match_rpn`. -/
public theorem cpc_crp_match_rpn_wp (Γ : Env) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hConst : Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) :
    ∀ xs m Q X, cpcCrpMatchRpnSpec xs m Q X → Func.wp Γ cpc_crp_match_rpn_body xs m Q X := by
  rintro ⟨workPtr, rpnPtr, nInsts, vmapPtr, nvAndProf, targetPair, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, rpnOff, vmapOff, insts, F,
     hctx, hworkFit, hwlLe, hstEq, hnVarsLe, hprofLe, ht1, ht1Sort, ht2Opt,
     hrpnPtr, hinstsLen, hrpnBnd, hrpnBytes, hvmapPtr, hvmapBnd, hvmapOk, hm, hQ⟩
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
    cpcWork_carve_scratch_u32 htotN32 hworkFit hwlLe hmWorkFront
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
  unfold Func.wp cpc_crp_match_rpn_body; refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  c0_hstraight; rw [hstIn0, hstCert]; refine wp_jnz_err herr0 fun hnNzB => ?_
  have hnPos : 1 ≤ insts.length := by
    have hne : nInsts ≠ 0#64 := of_decide_eq_false (by dsimp only [Arg.val] at hnNzB; exact hnNzB)
    have : nInsts.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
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
  refine wp_jnz_err herr0 fun hcapGe4B => ?_
  have hcapGe4 : 4 ≤ stkWs0.length := by
    dsimp only [Arg.val] at hcapGe4B
    have : ¬ ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat < 4 := by
      simpa [BitVec.ult] using hcapGe4B
    omega
  refine wp_ternary3_select 0 1 73#32 34#32 53#32 fun _ opAdd hopAdd => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 74#32 35#32 54#32 fun _ opSub hopSub => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 65#32 32#32 51#32 fun _ opNeg hopNeg => ?_
  dsimp only [Blocks.get_here]
  refine wp_ternary3_select 0 1 75#32 36#32 55#32 fun _ opMul hopMul => ?_
  dsimp only [Blocks.get_here]; change opAdd = crpOpAdd (nvAndProf >>> 32).toNat at hopAdd
  change opSub = crpOpSub (nvAndProf >>> 32).toNat at hopSub
  change opNeg = crpOpNeg (nvAndProf >>> 32).toNat at hopNeg
  change opMul = crpOpMul (nvAndProf >>> 32).toNat at hopMul; c0_hstraight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  c0_hstraight; rw [hstScr]
  let LoopInv := CrpLoopInv ⟨p, c⟩ (nvAndProf >>> 32).toNat
    (auxVmapTids (cert.drop vmapOff) 0 (nvAndProf &&& 0xFFFFFFFF#64).toNat)
    insts (BitVec.setWidth 32 targetPair).toNat
    (if BitVec.setWidth 32 (targetPair >>> 32) == 0xFFFFFFFF#32 then none
     else some (BitVec.setWidth 32 (targetPair >>> 32)).toNat)
    stkWs0.length (workPtr + BitVec.ofNat 64 wl.scratchOff)
    (bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)
  refine wp_join_group LoopInv (fun _ ⟨sp0, rpos0, ⟨⟩⟩ mInit hInit => ?_) (fun _ hJinit => ?_)
  · dsimp only [Blocks.get_here]
    refine wp_loop_inv (ts := [i64, i64]) LoopInv (fun (_, rpos, ()) _ => rpos.toNat)
      (fun _ hJloop => by c0_hfast_nogrp_nobound; exact hJloop (sp0, rpos0, ()) mInit hInit)
      (fun _ ⟨sp, rpos, ⟨⟩⟩ ml hinvL ih => ?_)
    dsimp only [Blocks.get_here]
    rcases hinvL with ⟨stkWs, hstkLen, hspLe, hrposLe, hstkOk, hsem, hml⟩
    refine wp_join0_same (sp = 0#64 ∨ rpos = 0#64) (fun _ _ => ?_) (fun _ hJexit => ?_)
    · dsimp only [Blocks.get_here]; c0_hfast_nobound
      · subst sp rpos; change CrpStackSem _ _ _ _ _ _ 0 0 stkWs at hsem
        have hml1 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
            bytes workPtr ws.state.toBytes ⋆ Rrest ⋆
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) ml := by framecalc using hml
        exact hQ 1#64 ml (Or.inr rfl)
          (sep_cast (hRestore stkWs ml (hstkLen.trans hstk0Len) hml1) (by ac_rfl))
          (fun _ => crpRpnMatchesDag_of_sem_zero hnPos hsem)
      · exact hret0 stkWs ml hstkLen hml
      · exact hret0 stkWs ml hstkLen hml
    · c0_hstraight; refine wp_jnz_split' (fun hspPosB => ?_) (fun hsp0B => ?_)
      · c0_hstraight; refine wp_jnz_split' (fun hrposPosB => ?_) (fun hrpos0B => ?_)
        · have hspPos : 0 < sp.toNat := by
            dsimp only [Arg.val] at hspPosB; simpa [BitVec.ult] using hspPosB
          have hrposPos : 0 < rpos.toNat := by
            dsimp only [Arg.val] at hrposPosB; simpa [BitVec.ult] using hrposPosB
          have hsp'Nat := CrpMatch.bv64_sub1_toNat hspPos
          have hrpos'Nat := CrpMatch.bv64_sub1_toNat hrposPos
          have hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length := by omega
          have hrpos'Lt : (rpos - (1 : Val i64)).toNat < insts.length := by omega
          c0_hstraight; refine wp_load_u32_arr _ (sp - (1 : Val i64)).toNat hsp'Lt hml
            (by dsimp only [Arg.val]; exact u32_stk_addr _ _ (by omega)) ?_
          c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
          have hrposShl : ((rpos - (1 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat =
              8 * (rpos - (1 : Val i64)).toNat := by
            change ((rpos - (1 : Val i64)) <<< (3 : Nat)).toNat = _
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
          have hmCertL : (bytes certPtr cert ⋆
              (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
               bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ bytes in0Ptr in0 ⋆ F)) ml := by
            framecalc using hml
          refine ⟨certPtr, cert, rpnOff, _, hrpnPtr, hcertFit, by rw [hrposShl]; omega, hmCertL, ?_⟩
          rw [hrposShl, auxRd64_slice_i64 hrpnBnd hrpnBytes hrpos'Lt]
          rcases hstkOk _ hsp'Lt (by omega) with ⟨htidLt, htidSort⟩
          have hsp'Succ : (sp - (1 : Val i64)).toNat + 1 = sp.toNat := by omega
          have hrpos'Succ : (rpos - (1 : Val i64)).toNat + 1 = rpos.toNat := by omega
          c0_hstraight; refine wp_join_group
            (fun (spNext, ()) mNext => LoopInv (spNext, rpos - (1 : Val i64), ()) mNext)
            (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
              dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
              exact ih (spNext, rpos - (1 : Val i64), ()) mNext (by dsimp only; omega) hNext)
            (fun _ hJnext => ?_)
          c0_hstraight; refine wp_jnz_split' (fun hop0B => ?_) (fun _ => ?_)
          · have hop0 : (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64) = 0#64 :=
              of_decide_eq_true (by dsimp only [Arg.val] at hop0B; exact hop0B)
            c0_hstraight; refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun hargLtB => ?_
            have hargLt : (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat <
                (nvAndProf &&& 0xFFFFFFFF#64).toNat := by
              dsimp only [Arg.val] at hargLtB; simpa [BitVec.ule] using hargLtB
            c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
            have hvmapIdx :
                (((1 : Val i64) + (insts[(rpos - (1 : Val i64)).toNat] >>> (OfNat.ofNat 8 : Nat)))
                  <<< (OfNat.ofNat 2 : Nat)).toNat =
                4 * (1 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat) := by
              change ((1#64 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8)) <<< (2 : Nat)).toNat = _
              have h1 : (1#64 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8)).toNat =
                  1 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
            refine ⟨certPtr, cert, vmapOff, _, hvmapPtr, hcertFit,
              by rw [hvmapIdx]; omega, hmCertL, ?_⟩
            rw [hvmapIdx]; c0_hstraight
            refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun hvEqB => ?_
            have hvEq : auxRd32 cert
                (vmapOff + 4 * (1 + (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat)) =
                BitVec.setWidth 64 (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt) :=
              bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hvEqB; exact hvEqB)
            c0_hfast_nogrp_nobound
            refine hJnext (sp - (1 : Val i64), ()) ml ⟨stkWs, hstkLen, by omega, by omega,
              fun k hk hlt => hstkOk k hk (by omega), ?_, hml⟩
            rw [← hsp'Succ, ← hrpos'Succ] at hsem
            exact crpStackSem_step_var hprofLe hsp'Lt hrpos'Lt hop0 hargLt hvEq hsem
          · refine wp_join_group
              (fun (spNext, ()) mNext => LoopInv (spNext, rpos - (1 : Val i64), ()) mNext)
              (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
                dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
                exact hJnext (spNext, ()) mNext hNext) (fun _ hJnext1 => ?_)
            c0_hstraight; refine wp_jnz_split' (fun hop1B => ?_) (fun _ => ?_)
            · have hop1 : (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64) = 1#64 :=
                of_decide_eq_true (by dsimp only [Arg.val] at hop1B; exact hop1B)
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hConst
              have harg56 :
                  (insts[(rpos - (1 : Val i64)).toNat] >>> (OfNat.ofNat 8 : Nat)).toNat <
                  2 ^ 56 := by
                change (insts[(rpos - (1 : Val i64)).toNat] >>> 8).toNat < 2 ^ 56
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                have := (insts[(rpos - (1 : Val i64)).toNat]).isLt; omega
              have hmIn0CertL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
                  (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scratchOff) stkWs ⋆
                   bytes workPtr ws.state.toBytes ⋆ Rrest ⋆ F)) ml := by framecalc using hml
              refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
                hctx, htidLt, harg56, hprofLe, htidSort, hmIn0CertL, fun rc hrc01 hrcOk => ?_⟩
              c0_hstraight; refine wp_jnz_err (hret0 stkWs ml hstkLen hml) fun hrcNzB => ?_
              have hrc1 : rc = 1#64 := by
                rcases hrc01 with rfl | rfl
                · dsimp only [Arg.val] at hrcNzB; simp at hrcNzB
                · rfl
              c0_hfast_nogrp_nobound
              refine hJnext1 (sp - (1 : Val i64), ()) ml ⟨stkWs, hstkLen, by omega, by omega,
                fun k hk hlt => hstkOk k hk (by omega), ?_, hml⟩
              rw [← hsp'Succ, ← hrpos'Succ] at hsem
              exact crpStackSem_step_const hprofLe hsp'Lt hrpos'Lt hop1 (hrcOk hrc1) hsem
            · refine wp_join_group
                (fun (spNext, ()) mNext => LoopInv (spNext, rpos - (1 : Val i64), ()) mNext)
                (fun _ ⟨spNext, ⟨⟩⟩ mNext hNext => by
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
                  exact hJnext1 (spNext, ()) mNext hNext) (fun _ hJnext2 => ?_)
              · refine wp_jnz_split' (fun hop4B => ?_) (fun _ => ?_)
                · have hop4 : (insts[(rpos - (1 : Val i64)).toNat] &&& 255#64) = 4#64 :=
                    of_decide_eq_true (by dsimp only [Arg.val] at hop4B; exact hop4B)
                  exact wp_crp_match_rpn_neg hAddr hctx hcapLt62 hprofLe hstkLen hspLe hrposLe
                    hspPos hrposPos hstkOk hsp'Lt hrpos'Lt htidLt htidSort hop4 hopNeg
                    (hret0 stkWs ml hstkLen hml) hml hsem hJnext2
                · exact wp_crp_match_rpn_bin hBin hctx hcapLt62 hprofLe hcapBv hstkLen hrposLe
                    hspPos hrposPos hstkOk hsp'Lt hrpos'Lt htidLt htidSort hopAdd hopSub hopMul
                    (hret0 stkWs ml hstkLen hml) hml hsem hJnext2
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
  · exact wp_crp_match_rpn_init hAux64 herr0 hcertFit hrpnPtr hinstsLen hrpnBnd hrpnBytes
      hcapGe4 hnPos ht1 ht1Sort ht2Opt hmArr0 hJinit

#assert_std3 cpc_crp_match_rpn_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
