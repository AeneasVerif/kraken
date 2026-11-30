/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_ttsim
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `ar_ttsim` (`Arisca.Proofs.Driver.ar_ttsim`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

/-! ## 1. Truth-Table Bitmask & Memory-Packing Helpers -/

private abbrev padU32 (a : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  region (a + BitVec.ofNat 64 (4 * n)) (align8 (4 * n) - 4 * n)

private theorem litVal_cond_mask (g : Aig) (ρ : Nat → Bool) (lit : BitVec 32)
    (v all : BitVec 64) {t : Nat} (ht : t < 64) (hall : all.toNat.testBit t = true)
    (hv : v.toNat.testBit t = g.nodeVal ρ (lit >>> 1).toNat) :
    (if lit &&& 1 ≠ 0#32 then ~~~v &&& all else v).toNat.testBit t =
      g.litVal ρ lit.toNat := by
  rw [Aig.litVal, ← bv32_ushr1 lit, ← hv]
  by_cases h : lit &&& 1 ≠ 0#32
  · rw [ite_eq_left h, (bv32_and1_ne lit).mp h, bv64_not_and_testBit v all ht hall]; simp
  · have h0 : lit.toNat % 2 ≠ 1 := fun h1 => h ((bv32_and1_ne lit).mpr h1)
    rw [ite_eq_right h, show (lit.toNat % 2 == 1) = false from by simp [h0]]; simp

private def NodeMaskOk (g : Aig) (nleaf : Nat) (lnode : List (BitVec 32))
    (lmask : List (BitVec 64)) (all : BitVec 64) (nd : Nat) (v : BitVec 64) : Prop :=
  ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
    (∀ j < nleaf, (lmask.getD j 0#64).toNat.testBit t = g.nodeVal ρ (lnode.getD j 0#32).toNat) →
    v.toNat.testBit t = g.nodeVal ρ nd

private theorem nodeMaskOk_zero {g : Aig} {nleaf : Nat} {lnode : List (BitVec 32)}
    {lmask : List (BitVec 64)} {all : BitVec 64} :
    NodeMaskOk g nleaf lnode lmask all 0 0#64 := fun _ ρ _ _ _ => by
  rw [g.nodeVal_zero ρ]; simp

private theorem nodeMaskOk_lnode {g : Aig} {nleaf j : Nat} {lnode : List (BitVec 32)}
    {lmask : List (BitVec 64)} {all : BitVec 64} (hj : j < nleaf) :
    NodeMaskOk g nleaf lnode lmask all (lnode.getD j 0#32).toNat (lmask.getD j 0#64) :=
  fun _ _ _ _ hl => hl j hj

private theorem nodeMaskOk_memo {g : Aig} {nleaf nm k : Nat} {lnode mn : List (BitVec 32)}
    {lmask mv : List (BitVec 64)} {all : BitVec 64}
    (hm : TtMemoOk g nleaf lnode lmask all nm mn mv) (hk : k < nm) :
    NodeMaskOk g nleaf lnode lmask all (mn.getD k 0#32).toNat (mv.getD k 0#64) :=
  fun t ρ ht hall hl => hm t ρ ht hall hl k hk

private theorem nodeMaskOk_and {g : Aig} {aig : List (BitVec 64)} {olit : List (BitVec 32)}
    {nleaf : Nat} {lnode : List (BitVec 32)} {lmask : List (BitVec 64)} {all : BitVec 64}
    {nd : BitVec 32} {va vb : BitVec 64} (ha : AigRep g aig olit)
    (hgt : g.I < nd.toNat) (hle : nd.toNat ≤ g.M)
    (ha0 : NodeMaskOk g nleaf lnode lmask all
      ((aigLo32 (aig.getD nd.toNat 0#64)) >>> 1).toNat va)
    (hb0 : NodeMaskOk g nleaf lnode lmask all
      ((aigHi32 (aig.getD nd.toNat 0#64)) >>> 1).toNat vb) :
    NodeMaskOk g nleaf lnode lmask all nd.toNat
      ((if aigLo32 (aig.getD nd.toNat 0#64) &&& 1 ≠ 0#32 then ~~~va &&& all else va) &&&
       (if aigHi32 (aig.getD nd.toNat 0#64) &&& 1 ≠ 0#32 then ~~~vb &&& all else vb)) := by
  intro t ρ ht hall hleaf
  rw [bv64_and_testBit _ _ ht, ha.nodeVal_and ρ hgt hle,
    litVal_cond_mask g ρ _ va all ht hall (ha0 t ρ ht hall hleaf),
    litVal_cond_mask g ρ _ vb all ht hall (hb0 t ρ ht hall hleaf)]

private theorem ttMemoOk_set {g : Aig} {nleaf nm : Nat} {lnode mn : List (BitVec 32)}
    {lmask mv : List (BitVec 64)} {all : BitVec 64}
    (hm : TtMemoOk g nleaf lnode lmask all nm mn mv)
    {nd : BitVec 32} {v : BitVec 64} (hmn : nm < mn.length) (hmv : nm < mv.length)
    (hv : NodeMaskOk g nleaf lnode lmask all nd.toNat v) :
    TtMemoOk g nleaf lnode lmask all (nm + 1) (mn.set nm nd) (mv.set nm v) := by
  intro t ρ ht hall hleaf k hk
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
  · rw [d_getD_set_eq mv 0#64 v hmv, d_getD_set_eq mn 0#32 nd hmn]; exact hv t ρ ht hall hleaf
  · rw [getD_set_ne mv 0#64 v (Nat.ne_of_lt hlt), getD_set_ne mn 0#32 nd (Nat.ne_of_lt hlt)]
    exact hm t ρ ht hall hleaf k hlt

private abbrev TtsimRest (s : ArCtxState) (olit stkN0 stkP0 memoN0 : List (BitVec 32))
    (dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  arrayPad i32 s.olit olit ⋆ array64 s.dense dense ⋆ arrayPad i32 s.gsy gsy ⋆
    array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ padU32 s.stk_n stkN0.length ⋆
    padU32 s.stk_p stkP0.length ⋆ padU32 s.memo_n memoN0.length ⋆ R

private abbrev TtsimMem (cx : Val i64) (s : ArCtxState) (aig : List (BitVec 64))
    (stkN stkP memoN : List (BitVec 32)) (memoV : List (BitVec 64))
    (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  arCtxMem cx s ⋆ array64 s.aig aig ⋆
    array (t := i32) s.stk_n stkN ⋆ array (t := i32) s.stk_p stkP ⋆
    array (t := i32) s.memo_n memoN ⋆ array64 s.memo_v memoV ⋆ Rrest

private abbrev TtsimQ (cx : Val i64) (lit nleaf : Val i32) (all : Val i64)
    (s : ArCtxState) (g : Aig) (aig : List (BitVec 64))
    (olit stkN0 stkP0 memoN0 : List (BitVec 32))
    (memoV0 dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Post [.bool, i64]) : Prop :=
  ∀ (ok : Bool) (v : BitVec 64) (stkN' stkP' memoN' : List (BitVec 32))
    (memoV' : List (BitVec 64)) (m' : Mem 64),
    stkN'.length = stkN0.length → stkP'.length = stkP0.length →
    memoN'.length = memoN0.length → memoV'.length = memoV0.length →
    (ok = true → ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
      (∀ j < nleaf.toNat,
        (s.g_lmask.getD j 0#64).toNat.testBit t = g.nodeVal ρ (s.g_lnode.getD j 0#32).toNat) →
      v.toNat.testBit t = g.litVal ρ lit.toNat) →
    (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
     gateScratchMem s stkN' stkP' memoN' memoV' dense gsy gcl gch ⋆ R) m' → Q (ok, v, ⟨⟩) m'

private abbrev TtsimG28Inv (cx : Val i64) (nleaf : Val i32) (all : Val i64)
    (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (stkN0 stkP0 memoN0 : List (BitVec 32))
    (memoV0 : List (BitVec 64)) (Rrest : Mem 64 → Prop) (bound : Nat) :
    Tup Val [i32, i32, i32, i32] → Mem 64 → Prop
  | (sp2, nm2, nexp2, _u2, PUnit.unit), m2 =>
    sp2.toNat ≤ 160 ∧ nm2.toNat ≤ 64 ∧ nexp2.toNat ≤ 64 ∧
    3 * (64 - nexp2.toNat) + sp2.toNat < bound ∧ ∃ stkN2 stkP2 memoN2 memoV2,
      stkN2.length = stkN0.length ∧ stkP2.length = stkP0.length ∧
      memoN2.length = memoN0.length ∧ memoV2.length = memoV0.length ∧
      TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nm2.toNat memoN2 memoV2 ∧
      TtsimMem cx s aig stkN2 stkP2 memoN2 memoV2 Rrest m2

private abbrev TtsimNmInv (g : Aig) (nleaf : Val i32) (s : ArCtxState) (all : Val i64)
    (nd : Nat) (ms : Mem 64) : Tup Val [i64, Ty.bool] → Mem 64 → Prop
  | (v, f, PUnit.unit), m =>
    m = ms ∧ (f = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all nd v)

private theorem arrayPad_u32_def (a : BitVec 64) (xs : List (BitVec 32)) :
    arrayPad i32 a xs = (array (t := i32) a xs ⋆ padU32 a xs.length) := by
  rw [arrayPad, SlabSeg.ofArrayAlign8, SlabSeg.ofArray]
  dsimp only [Ty.bytes, Ty.size, Nat.reduceDiv, Nat.reduceAdd]

private theorem ttsim_unpack_mem {cx : BitVec 64} {s : ArCtxState} {aig : List (BitVec 64)}
    {olit stkN0 stkP0 memoN0 : List (BitVec 32)}
    {memoV0 dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
      gateScratchMem s stkN0 stkP0 memoN0 memoV0 dense gsy gcl gch ⋆ R) m) :
    TtsimMem cx s aig stkN0 stkP0 memoN0 memoV0
      (TtsimRest s olit stkN0 stkP0 memoN0 dense gsy gcl gch R) m := by
  rw [aigArraysMem, gateScratchMem,
    arrayPad_u32_def s.stk_n stkN0, arrayPad_u32_def s.stk_p stkP0,
    arrayPad_u32_def s.memo_n memoN0] at hm
  dsimp only [TtsimMem, TtsimRest, padU32]; framecalc

private theorem ttsim_repack_mem {cx : BitVec 64} {s : ArCtxState} {aig : List (BitVec 64)}
    {olit stkN0 stkP0 memoN0 stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hsn : stkN.length = stkN0.length) (hsp : stkP.length = stkP0.length)
    (hmn : memoN.length = memoN0.length)
    (hm : (arCtxMem cx s ⋆ array64 s.aig aig ⋆
      array (t := i32) s.stk_n stkN ⋆ array (t := i32) s.stk_p stkP ⋆
      array (t := i32) s.memo_n memoN ⋆ array64 s.memo_v memoV ⋆
      TtsimRest s olit stkN0 stkP0 memoN0 dense gsy gcl gch R) m) :
    (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R) m := by
  rw [aigArraysMem, gateScratchMem,
    arrayPad_u32_def s.stk_n stkN, arrayPad_u32_def s.stk_p stkP, arrayPad_u32_def s.memo_n memoN,
    hsn, hsp, hmn]
  dsimp only [TtsimRest, padU32] at hm; dsimp only [padU32]; framecalc

private theorem nodeMaskOk_lnode_idx {g : Aig} {nleaf : Nat} {lnode : List (BitVec 32)}
    {lmask : List (BitVec 64)} {all : BitVec 64} {j : Nat} {nd : BitVec 32}
    (hj : j < nleaf) (hln : j < lnode.length) (hlm : j < lmask.length) (heq : lnode[j]'hln = nd) :
    NodeMaskOk g nleaf lnode lmask all nd.toNat (lmask[j]'hlm) := by
  rw [getElem_eq_getD 0#64 hlm rfl, ← heq, ← d_getD_eq_getElem lnode 0#32 hln]
  exact nodeMaskOk_lnode hj

private theorem nodeMaskOk_memo_sw {g : Aig} {nleaf nm : Nat} {lnode mn : List (BitVec 32)}
    {lmask mv : List (BitVec 64)} {all : BitVec 64} {j nd : BitVec 32}
    (hm : TtMemoOk g nleaf lnode lmask all nm mn mv) (hj : j.toNat < nm)
    (hmn : (BitVec.setWidth 64 j).toNat < mn.length)
    (hmv : (BitVec.setWidth 64 j).toNat < mv.length)
    (heq : mn[(BitVec.setWidth 64 j).toNat]'hmn = nd) :
    NodeMaskOk g nleaf lnode lmask all nd.toNat (mv[(BitVec.setWidth 64 j).toNat]'hmv) := by
  rw [getElem_eq_getD 0#64 hmv bv64_sw_toNat, ← heq, getElem_eq_getD 0#32 hmn bv64_sw_toNat]
  exact nodeMaskOk_memo hm hj

private theorem ttsim_neg_branch_t {v all : BitVec 64} {x : BitVec 32} (hc : x &&& 1 ≠ 0#32) :
    (~~~v &&& all) = if x &&& 1 ≠ 0#32 then ~~~v &&& all else v := by rw [ite_eq_left hc]

private theorem ttsim_neg_branch_f {v all : BitVec 64} {x : BitVec 32} (hc : x &&& 1 = 0#32) :
    v = if x &&& 1 ≠ 0#32 then ~~~v &&& all else v := by rw [ite_eq_right (fun h => h hc)]

/-! ## 2. IR Slicing & Branch Sub-Proofs -/

private def evalTtsimOp : {rs : List Ty} → Op Val rs → Option (Tup Val rs)
  | [.bits 64], ⟨.sext 32 64, (a, ())⟩ => some (BitVec.signExtend 64 a.val, ())
  | [.bits 64], ⟨.zext 32 64, (a, ())⟩ => some (BitVec.setWidth 64 a.val, ())
  | [.bits 64], ⟨.add (.bits 64), (a, b, ())⟩ => some (a.val + b.val, ())
  | [.bits 64], ⟨.mul (.bits 64), (a, b, ())⟩ => some (a.val * b.val, ())
  | [.bits 64], ⟨.and (.bits 64), (a, b, ())⟩ => some (a.val &&& b.val, ())
  | [.bits 64], ⟨.lshr (.bits 64), (a, b, ())⟩ => some (a.val >>> (b.val.toNat % 64), ())
  | [.bits 32], ⟨.trunc 64 32, (a, ())⟩ => some (BitVec.setWidth 32 a.val, ())
  | [.bits 32], ⟨.sub (.bits 32), (a, b, ())⟩ => some (a.val - b.val, ())
  | [.bits 32], ⟨.lshr (.bits 32), (a, b, ())⟩ => some (a.val >>> b.val.toNat, ())
  | _, _ => none

private def ttsimOuterGo (sn sph mn mv : Val i64) :
    Nat → Nat → Expr Val Cont [.bool, i64] → Expr Val Cont [.bool, i64]
  | lds, sts, .let_ op k =>
    match evalTtsimOp op with
    | some r => ttsimOuterGo sn sph mn mv lds sts (k r)
    | none => .hlt
  | 0, sts, .load (.bits 64) _ k => ttsimOuterGo sn sph mn mv 1 sts (k sn)
  | 1, sts, .load (.bits 64) _ k => ttsimOuterGo sn sph mn mv 2 sts (k sph)
  | 2, sts, .load (.bits 64) _ k => ttsimOuterGo sn sph mn mv 3 sts (k mn)
  | 3, sts, .load (.bits 64) _ k => ttsimOuterGo sn sph mn mv 4 sts (k mv)
  | lds, sts, .store _ _ k => ttsimOuterGo sn sph mn mv lds (sts + 1) k
  | _, _, e => e

private def ttsimOuter (cx : Val i64) (lit nleaf : Val i32) (all sn sph mn mv : Val i64) :
    Expr Val Cont [.bool, i64] :=
  ttsimOuterGo sn sph mn mv 0 0 (ar_ttsim_body Val Cont (cx, lit, nleaf, all, ()))

private def ttsimExit (cx : Val i64) (lit nleaf : Val i32) (all sn sph mn mv : Val i64)
    (sp nm nexp : Val i32) : Expr Val Cont [.bool, i64] :=
  match ttsimOuter cx lit nleaf all sn sph mn mv with
  | @Expr.group _ _ _ [[.bits 32, .bits 32, .bits 32]] bs _ =>
    match bs (fun _ _ => False, ()) with
    | .cons b _ => match b (sp, nm, nexp, ()) with
      | @Expr.let_ _ _ _ [.bool] _ kc =>
        match kc (false, ()) with | .jnz _ _ f => f | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  | _ => .hlt

private theorem ar_ttsim_exit {Γ : LeanQbe.T.Env}
    {cx : Val i64} {lit nleaf sp nm nexp : Val i32} {all : Val i64} {s : ArCtxState} {g : Aig}
    {aig : List (BitVec 64)} {olit stkN0 stkP0 memoN0 stkN stkP memoN : List (BitVec 32)}
    {memoV0 memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R Rrest : Mem 64 → Prop} {Q : Post [.bool, i64]} {X : XPost} {m : Mem 64}
    (hRrest : Rrest = TtsimRest s olit stkN0 stkP0 memoN0 dense gsy gcl gch R)
    (hnl : nleaf.toNat ≤ 6) (hmn_len : 64 ≤ memoN0.length) (hmv_len : 64 ≤ memoV0.length)
    (hsn : stkN.length = stkN0.length) (hsp : stkP.length = stkP0.length)
    (hmn : memoN.length = memoN0.length) (hmv : memoV.length = memoV0.length)
    (hnm : nm.toNat ≤ 64)
    (hmemo : TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nm.toNat memoN memoV)
    (hm : TtsimMem cx s aig stkN stkP memoN memoV Rrest m)
    (hQ : TtsimQ cx lit nleaf all s g aig olit
      stkN0 stkP0 memoN0 memoV0 dense gsy gcl gch R Q) :
    wp Γ Q X (ttsimExit cx lit nleaf all s.stk_n s.stk_p s.memo_n s.memo_v sp nm nexp) m := by
  dsimp only [TtsimMem] at hm; unfold ttsimExit ttsimOuter
  have hm' : (arCtxMem cx s ⋆ (array64 s.aig aig ⋆ array (t := i32) s.stk_n stkN ⋆
      array (t := i32) s.stk_p stkP ⋆ array (t := i32) s.memo_n memoN ⋆
      array64 s.memo_v memoV ⋆ Rrest)) m := by framecalc using hm
  have hlens := arCtxLengths_of_mem hm'
  have hlnode_len := hlens.g_lnode; have hlmask_len := hlens.g_lmask; c0_hsteps_nogrp
  refine wp_loop_group (fun rem ⟨fV, vV, jV, ⟨⟩⟩ m1 =>
      jV.toNat ≤ nleaf.toNat ∧ rem = nleaf.toNat - jV.toNat ∧ m1 = m ∧
      (fV = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all (lit >>> 1).toNat vV)) ?_ ?_
  · intro J1 rem ⟨fV, vV, jV, ⟨⟩⟩ m1 hrec1 ⟨hj_le, _, hm1, hf1⟩; subst m1; c0_hsteps_nogrp
    · have hj_lt : jV.toNat < nleaf.toNat := hc
      have hjp1 := bv32_add1_toNat (by omega : jV.toNat + 1 < 2 ^ 32)
      refine wp_join_group (fun ⟨f', v', ⟨⟩⟩ m2 => m2 = m ∧
          (f' = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all (lit >>> 1).toNat v'))
        (fun _ ⟨f', v', ⟨⟩⟩ m2 ⟨hm2, hf'⟩ => by
          subst m2; c0_hsteps
          exact hrec1 (nleaf.toNat - (jV + 1).toNat) (f', v', jV + 1, ⟨⟩) m
            (by omega) ⟨by omega, rfl, rfl, hf'⟩)
        (fun Jj hJj => by
          c0_hsteps_nogrp
          · exact hJj (fV, vV, ⟨⟩) m ⟨rfl, hf1⟩
          · exact hJj (true, s.g_lmask[jV.toNat]'(by omega), ⟨⟩) m
              ⟨rfl, fun _ => nodeMaskOk_lnode_idx hj_lt (by omega) (by omega) hc⟩
          · exact hJj (fV, vV, ⟨⟩) m ⟨rfl, hf1⟩)
    · refine wp_join_group (fun ⟨f2, v2, ⟨⟩⟩ m2 => m2 = m ∧
          (f2 = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all (lit >>> 1).toNat v2))
        (fun _ ⟨f2, v2, ⟨⟩⟩ m2 ⟨hm2, hf2⟩ => by
          subst m2; c0_hsteps_nogrp
          refine wp_loop_group (fun rem2 ⟨fM, vM, jM, ⟨⟩⟩ m3 =>
              jM.toNat ≤ nm.toNat ∧ rem2 = nm.toNat - jM.toNat ∧ m3 = m ∧ (fM = true →
                NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all (lit >>> 1).toNat vM)) ?_ ?_
          · intro J2 rem2 ⟨fM, vM, jM, ⟨⟩⟩ m3 hrec2 ⟨hjM_le, _, hm3, hfM⟩; subst m3
            c0_hsteps_nogrp
            · have hjM_lt : jM.toNat < nm.toNat := hc
              have hjMp1 := bv32_add1_toNat (by omega : jM.toNat + 1 < 2 ^ 32)
              refine wp_join_group (fun ⟨f', v', ⟨⟩⟩ m4 => m4 = m ∧ (f' = true →
                    NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all (lit >>> 1).toNat v'))
                (fun _ ⟨f', v', ⟨⟩⟩ m4 ⟨hm4, hf'⟩ => by
                  subst m4; c0_hsteps
                  exact hrec2 (nm.toNat - (jM + 1).toNat) (f', v', jM + 1, ⟨⟩) m
                    (by omega) ⟨by omega, rfl, rfl, hf'⟩)
                (fun Jj2 hJj2 => by
                  c0_hsteps_nogrp
                  · exact hJj2 (fM, vM, ⟨⟩) m ⟨rfl, hfM⟩
                  · have hmn_j : (BitVec.setWidth 64 jM).toNat < memoN.length := by
                      rw [bv64_sw_toNat]; omega
                    have hmv_j : (BitVec.setWidth 64 jM).toNat < memoV.length := by
                      rw [bv64_sw_toNat]; omega
                    exact hJj2 (true, memoV[(BitVec.setWidth 64 jM).toNat]'hmv_j, ⟨⟩) m
                      ⟨rfl, fun _ => nodeMaskOk_memo_sw hmemo hjM_lt hmn_j hmv_j hc⟩
                  · exact hJj2 (fM, vM, ⟨⟩) m ⟨rfl, hfM⟩)
            · have hfM_t : fM = true := hc; clear hc
              refine wp_join_group (fun ⟨vOut, ⟨⟩⟩ m4 => m4 = m ∧
                  ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
                    (∀ j < nleaf.toNat, (s.g_lmask.getD j 0#64).toNat.testBit t =
                        g.nodeVal ρ (s.g_lnode.getD j 0#32).toNat) →
                    vOut.toNat.testBit t = g.litVal ρ lit.toNat)
                (fun _ ⟨vOut, ⟨⟩⟩ m4 ⟨hm4, hvOut⟩ => by
                  subst m4; c0_hsteps; rw [hRrest] at hm
                  exact hQ true vOut stkN stkP memoN memoV m hsn hsp hmn hmv (fun _ => hvOut)
                    (ttsim_repack_mem hsn hsp hmn hm))
                (fun Jo hJo => by
                  c0_hsteps_nogrp
                  · refine hJo (~~~vM &&& all, ⟨⟩) m ⟨rfl, fun t ρ ht hall hleaf => ?_⟩
                    have hl := litVal_cond_mask g ρ lit vM all ht hall
                      (hfM hfM_t t ρ ht hall hleaf)
                    have hne : lit &&& 1 ≠ 0#32 := by assumption
                    rw [ite_eq_left hne] at hl; exact hl
                  · refine hJo (vM, ⟨⟩) m ⟨rfl, fun t ρ ht hall hleaf => ?_⟩
                    have hl := litVal_cond_mask g ρ lit vM all ht hall
                      (hfM hfM_t t ρ ht hall hleaf)
                    have heq0 : ¬ (lit &&& 1 ≠ 0#32) := fun hne => hne (by assumption)
                    rw [ite_eq_right heq0] at hl; exact hl)
            · rw [hRrest] at hm
              exact hQ false 0#64 stkN stkP memoN memoV m hsn hsp hmn hmv (fun h => by cases h)
                (ttsim_repack_mem hsn hsp hmn hm)
          · intro J2 hJ2; c0_hsteps
            exact hJ2 nm.toNat (f2, v2, 0#32, ⟨⟩) m ⟨Nat.zero_le _, rfl, rfl, hf2⟩)
        (fun J0 hJ0 => by
          c0_hsteps_nogrp
          · exact hJ0 (fV, vV, ⟨⟩) m ⟨rfl, hf1⟩
          · exact hJ0 (true, 0#64, ⟨⟩) m ⟨rfl, fun _ => by rw [hc]; exact nodeMaskOk_zero⟩
          · exact hJ0 (fV, vV, ⟨⟩) m ⟨rfl, hf1⟩)
  · intro J1 hJ1; c0_hsteps
    exact hJ1 nleaf.toNat (false, 0#64, 0#32, ⟨⟩) m
      ⟨Nat.zero_le _, rfl, rfl, fun h => by cases h⟩

private def ttsimGoSeq : List (Val i32) → List (Val i64) → Expr Val Cont [.bool, i64] →
    Expr Val Cont [.bool, i64]
  | v32s, v64s, e@(@Expr.let_ _ _ _ rs op k) => match rs with
    | [.bool] => e
    | _ => match evalTtsimOp op with | some r => ttsimGoSeq v32s v64s (k r) | none => .hlt
  | v :: v32s, v64s, .load (.bits 32) _ k => ttsimGoSeq v32s v64s (k v)
  | v32s, v :: v64s, .load (.bits 64) _ k => ttsimGoSeq v32s v64s (k v)
  | _, _, e => e

private theorem aigLo32_mask (e : BitVec 64) :
    (e &&& 0xFFFFFFFF#64).setWidth 32 = aigLo32 e := by
  have hmask : ∀ (k : Nat) (hk : k < 32), (0xFFFFFFFF#32 : BitVec 32)[k] = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [aigLo32, hi]; intro _; exact hmask i hi

private theorem aigHi32_shr (e : BitVec 64) :
    (e >>> ((32#64 : BitVec 64).toNat % 64)).setWidth 32 = aigHi32 e := by
  rw [show ((32#64 : BitVec 64).toNat % 64) = 32 from rfl]; rfl

private def ttsimEval (cx : Val i64) (lit nleaf : Val i32) (all sn sph mn mv : Val i64)
    (spV nmV nexpV nd sI sM : Val i32) (aigp entry : Val i64)
    (G28 : Cont [i32, i32, i32, i32]) : Expr Val Cont [.bool, i64] :=
  let afterSp : Expr Val Cont [.bool, i64] :=
    match ttsimOuter cx lit nleaf all sn sph mn mv with
    | @Expr.group _ _ _ [[.bits 32, .bits 32, .bits 32]] bs _ =>
      match bs (fun _ _ => False, ()) with
      | .cons b _ => match b (spV, nmV, nexpV, ()) with
        | @Expr.let_ _ _ _ [.bool] _ kc =>
          match kc (true, ()) with | .jnz _ t _ => ttsimGoSeq [nd] [] t | _ => .hlt
        | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  let afterKnown : Expr Val Cont [.bool, i64] := match afterSp with
    | @Expr.group _ _ _ [[.bool, .bits 32]] bs _ => match bs (fun _ _ => False, ()) with
      | .cons b _ => match b (false, 0#32, ()) with
        | @Expr.let_ _ _ _ [.bool] _ kc =>
          match kc (false, ()) with | .jnz _ _ f => f | _ => .hlt
        | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  let afterJm : Expr Val Cont [.bool, i64] := match afterKnown with
    | @Expr.group _ _ _ [[.bool]] bs0 _ => match bs0 (fun _ _ => False, ()) with
      | .cons b0f _ => match b0f (false, ()) with
        | @Expr.group _ _ _ [[.bool, .bits 32]] bs1 _ => match bs1 (fun _ _ => False, ()) with
          | .cons b1f _ => match b1f (false, 0#32, ()) with | .jnz _ _ f => f | _ => .hlt
          | _ => .hlt
        | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  let beforeG28 : Expr Val Cont [.bool, i64] := match ttsimGoSeq [sI] [] afterJm with
    | @Expr.let_ _ _ _ [.bool] _ kc1 => match kc1 (false, ()) with
      | .jnz _ _ f1 => match ttsimGoSeq [sM] [] f1 with
        | @Expr.let_ _ _ _ [.bool] _ kc2 => match kc2 (false, ()) with
          | .jnz _ _ f2 => ttsimGoSeq [] [aigp, entry] f2
          | _ => .hlt
        | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  match beforeG28 with
  | @Expr.group _ _ _ [[.bits 32, .bits 32, .bits 32, .bits 32]] _ k =>
    match ttsimGoSeq [0#32] [] (k (G28, ())) with
    | @Expr.let_ _ _ _ [.bool] _ kc3 => match kc3 (false, ()) with
      | .jnz _ _ f3 => match f3 with
        | @Expr.let_ _ _ _ _rs1 op1 k1 => match evalTtsimOp op1 with
          | some r1 => match k1 r1 with
            | @Expr.let_ _ _ _ _rs2 op2 k2 =>
              match evalTtsimOp op2 with | some r2 => k2 r2 | none => .hlt
            | _ => .hlt
          | none => .hlt
        | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  | _ => .hlt

private def ttsimEvalMemo (cx : Val i64) (lit nleaf : Val i32) (all sn sph mn mv : Val i64)
    (spV nmV nexpV nd sI sM : Val i32) (aigp entry : Val i64)
    (G28 : Cont [i32, i32, i32, i32]) (va1 vb1 : Val i64) (fa1 fb1 : Val Ty.bool) :
    Expr Val Cont [.bool, i64] :=
  match ttsimEval cx lit nleaf all sn sph mn mv spV nmV nexpV nd sI sM aigp entry G28 with
  | @Expr.group _ _ _ [[.bits 32, .bits 64, .bits 64, .bool, .bool]] bs _ =>
    match bs (fun _ _ => False, ()) with
    | .cons b _ => match ttsimGoSeq [] [] (b (0#32, 0#64, 0#64, false, false, ())) with
      | @Expr.let_ _ _ _ [.bool] _ kc => match kc (false, ()) with
        | .jnz _ _ f => match f with
          | @Expr.group _ _ _ [[.bits 64, .bool]] bs1 _ => match bs1 (fun _ _ => False, ()) with
            | .cons b1 _ => match b1 (va1, fa1, ()) with
              | @Expr.group _ _ _ [[.bits 64, .bool]] bs2 _ =>
                match bs2 (fun _ _ => False, ()) with
                | .cons b2 _ => b2 (vb1, fb1, ())
                | _ => .hlt
              | _ => .hlt
            | _ => .hlt
          | _ => .hlt
        | _ => .hlt
      | _ => .hlt
    | _ => .hlt
  | _ => .hlt

private theorem ar_ttsim_memo {Γ : LeanQbe.T.Env}
    {cx : Val i64} {lit nleaf spV nmV nexpV nd : Val i32} {all entry : Val i64}
    {s : ArCtxState} {g : Aig}
    {aig : List (BitVec 64)} {olit stkN0 stkP0 memoN0 stkN stkP memoN : List (BitVec 32)}
    {memoV0 memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R Rrest : Mem 64 → Prop} {Q : Post [.bool, i64]} {X : XPost} {ms : Mem 64}
    {G28 : Cont [i32, i32, i32, i32]} {va1 vb1 : Val i64} {fa1 fb1 : Val Ty.bool}
    (hRrest : Rrest = TtsimRest s olit stkN0 stkP0 memoN0 dense gsy gcl gch R)
    (ha : AigRep g aig olit) (hmn_len : 64 ≤ memoN0.length) (hmv_len : 64 ≤ memoV0.length)
    (hsn : stkN.length = stkN0.length) (hsp : stkP.length = stkP0.length)
    (hmn : memoN.length = memoN0.length) (hmv : memoV.length = memoV0.length)
    (hsp_pos : 0 < spV.toNat) (hsp_le : spV.toNat ≤ 160)
    (hnm_le : nmV.toNat ≤ 64) (hnexp_le : nexpV.toNat ≤ 64)
    (hnd_gt : g.I < nd.toNat) (hnd_le : nd.toNat ≤ g.M)
    (hentry : entry = aig.getD nd.toNat 0#64)
    (hmemo : TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nmV.toNat memoN memoV)
    (hfa1 : fa1 = true →
      NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all ((aigLo32 entry) >>> 1).toNat va1)
    (hfb1 : fb1 = true →
      NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all ((aigHi32 entry) >>> 1).toNat vb1)
    (hms : TtsimMem cx s aig stkN stkP memoN memoV Rrest ms)
    (hQ : TtsimQ cx lit nleaf all s g aig olit
      stkN0 stkP0 memoN0 memoV0 dense gsy gcl gch R Q)
    (hG28 : ∀ xs m2, TtsimG28Inv cx nleaf all s g aig
      stkN0 stkP0 memoN0 memoV0 Rrest
      (3 * (64 - nexpV.toNat) + spV.toNat) xs m2 → G28 xs m2) :
    wp Γ Q X (ttsimEvalMemo cx lit nleaf all s.stk_n s.stk_p s.memo_n s.memo_v
      spV nmV nexpV nd s.I s.M s.aig entry G28 va1 vb1 fa1 fb1) ms := by
  unfold ttsimEvalMemo ttsimEval ttsimOuter ttsimOuterGo ttsimGoSeq evalTtsimOp; dsimp only
  dsimp only [TtsimMem] at hms
  let a0 : BitVec 32 := (entry &&& 0xFFFFFFFF#64).setWidth 32
  let b0 : BitVec 32 := (entry >>> ((32#64 : BitVec 64).toNat % 64)).setWidth 32
  have ha0_eq : a0 = aigLo32 entry := aigLo32_mask entry
  have hb0_eq : b0 = aigHi32 entry := aigHi32_shr entry
  let an := a0 >>> 1; let bn := b0 >>> 1; c0_hsteps_nogrp
  refine wp_loop_group (fun remm (xs : Tup Val [i32, i64, i64, Ty.bool, Ty.bool]) mm =>
      match xs with
      | (jm, vaM, vbM, faM, fbM, PUnit.unit) =>
        jm.toNat ≤ nmV.toNat ∧ remm = nmV.toNat - jm.toNat ∧ mm = ms ∧
        (faM = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all an.toNat vaM) ∧
        (fbM = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all bn.toNat vbM)) ?_ ?_
  · intro Jm remm ⟨jm, vaM, vbM, faM, fbM, ⟨⟩⟩ mm hrecm ⟨hjm_le, _, hmm, hfaM, hfbM⟩
    subst mm; c0_hsteps_nogrp
    · have hjm_lt : jm.toNat < nmV.toNat := hc
      have hjmp1 := bv32_add1_toNat (by omega : jm.toNat + 1 < 2 ^ 32)
      refine wp_join_group (TtsimNmInv g nleaf s all an.toNat ms) ?_ ?_
      · rintro _ ⟨va', fa', ⟨⟩⟩ m3 ⟨hm3, hfa'⟩; subst m3
        refine wp_join_group (TtsimNmInv g nleaf s all bn.toNat ms) ?_ ?_
        · rintro _ ⟨vb', fb', ⟨⟩⟩ m4 ⟨hm4, hfb'⟩; subst m4; c0_hsteps
          exact hrecm (nmV.toNat - (jm + 1).toNat) (jm + 1, va', vb', fa', fb', ⟨⟩) ms
            (by omega) ⟨by omega, rfl, rfl, hfa', hfb'⟩
        · intro Jmb hJmb
          have hmn_j : (BitVec.setWidth 64 jm).toNat < memoN.length := by
            rw [bv64_sw_toNat]; omega
          have hmv_j : (BitVec.setWidth 64 jm).toNat < memoV.length := by
            rw [bv64_sw_toNat]; omega
          c0_hsteps_nogrp
          · exact hJmb (vbM, fbM, ⟨⟩) ms ⟨rfl, hfbM⟩
          · exact hJmb (memoV[(BitVec.setWidth 64 jm).toNat]'hmv_j, true, ⟨⟩) ms
              ⟨rfl, fun _ => nodeMaskOk_memo_sw hmemo hjm_lt hmn_j hmv_j hc⟩
          · exact hJmb (vbM, fbM, ⟨⟩) ms ⟨rfl, hfbM⟩
      · intro Jma hJma
        have hmn_j : (BitVec.setWidth 64 jm).toNat < memoN.length := by
          rw [bv64_sw_toNat]; omega
        have hmv_j : (BitVec.setWidth 64 jm).toNat < memoV.length := by
          rw [bv64_sw_toNat]; omega
        c0_hsteps_nogrp
        · exact hJma (vaM, faM, ⟨⟩) ms ⟨rfl, hfaM⟩
        · exact hJma (memoV[(BitVec.setWidth 64 jm).toNat]'hmv_j, true, ⟨⟩) ms
            ⟨rfl, fun _ => nodeMaskOk_memo_sw hmemo hjm_lt hmn_j hmv_j hc⟩
        · exact hJma (vaM, faM, ⟨⟩) ms ⟨rfl, hfaM⟩
    · have hfaT : faM = true := by assumption
      have hfbT : fbM = true := hc; clear hc
      refine wp_join_group (fun (xs : Tup Val [i64]) m3 =>
          match xs with
          | (vaF, PUnit.unit) =>
            m3 = ms ∧ vaF = if a0 &&& 1 ≠ 0#32 then ~~~vaM &&& all else vaM) ?_ ?_
      · rintro _ ⟨vaF, ⟨⟩⟩ m3 ⟨hm3, hvaF⟩; subst m3
        refine wp_join_group (fun (xs : Tup Val [i64]) m4 =>
            match xs with
            | (vbF, PUnit.unit) =>
              m4 = ms ∧ vbF = if b0 &&& 1 ≠ 0#32 then ~~~vbM &&& all else vbM) ?_ ?_
        · rintro _ ⟨vbF, ⟨⟩⟩ m4 ⟨hm4, hvbF⟩; subst m4; c0_hsteps_nogrp
          · rw [hRrest] at hms
            exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
              (fun h => by cases h) (ttsim_repack_mem hsn hsp hmn hms)
          · have hnm_lt : nmV.toNat < 64 := by
              rw [show BitVec.toNat (64 : BitVec 32) = 64 from rfl] at hc; omega
            have hspm1 := bv32_sub1_toNat hsp_pos
            have hnmp1 := bv32_add1_toNat (by omega : nmV.toNat + 1 < 2 ^ 32)
            have hmn_nm : (BitVec.setWidth 64 nmV).toNat < memoN.length := by
              rw [bv64_sw_toNat]; omega
            have hmv_nm : (BitVec.setWidth 64 nmV).toNat < memoV.length := by
              rw [bv64_sw_toNat]; omega
            c0_hsteps
            refine hG28 (spV - 1, nmV + 1, nexpV, jm, ⟨⟩) _
              ⟨by rw [hspm1]; omega, by rw [hnmp1]; omega, hnexp_le, by rw [hspm1]; omega,
               stkN, stkP, memoN.set (BitVec.setWidth 64 nmV).toNat nd,
               memoV.set (BitVec.setWidth 64 nmV).toNat (vaF &&& vbF),
               hsn, hsp, by simp [hmn], by simp [hmv], ?_, by dsimp only [TtsimMem]; framecalc⟩
            rw [hnmp1, set_eq_of_eq (j := nmV.toNat) (w := nd) bv64_sw_toNat rfl,
                set_eq_of_eq (j := nmV.toNat) (w := vaF &&& vbF) bv64_sw_toNat rfl]
            refine ttMemoOk_set hmemo (by omega) (by omega) ?_
            rw [hvaF, hvbF, ha0_eq, hb0_eq, hentry]
            exact nodeMaskOk_and ha hnd_gt hnd_le
              (by rw [← hentry, ← ha0_eq]; exact hfaM hfaT)
              (by rw [← hentry, ← hb0_eq]; exact hfbM hfbT)
        · intro Jb2 hJb2; c0_hsteps_nogrp
          · exact hJb2 (~~~vbM &&& all, ⟨⟩) ms ⟨rfl, ttsim_neg_branch_t hc⟩
          · exact hJb2 (vbM, ⟨⟩) ms ⟨rfl, ttsim_neg_branch_f hc⟩
      · intro Ja2 hJa2; c0_hsteps_nogrp
        · exact hJa2 (~~~vaM &&& all, ⟨⟩) ms ⟨rfl, ttsim_neg_branch_t hc⟩
        · exact hJa2 (vaM, ⟨⟩) ms ⟨rfl, ttsim_neg_branch_f hc⟩
    · rw [hRrest] at hms
      exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
        (fun h => by cases h) (ttsim_repack_mem hsn hsp hmn hms)
    · rw [hRrest] at hms
      exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
        (fun h => by cases h) (ttsim_repack_mem hsn hsp hmn hms)
  · intro Jm hJm; c0_hsteps
    exact hJm nmV.toNat (0#32, va1, vb1, fa1, fb1, ⟨⟩) ms
      ⟨Nat.zero_le _, rfl, rfl,
       fun h => by dsimp only [an]; rw [ha0_eq]; exact hfa1 h,
       fun h => by dsimp only [bn]; rw [hb0_eq]; exact hfb1 h⟩

private theorem ar_ttsim_eval {Γ : LeanQbe.T.Env}
    {cx : Val i64} {lit nleaf spV nmV nexpV nd : Val i32} {all entry : Val i64}
    {s : ArCtxState} {g : Aig}
    {aig : List (BitVec 64)} {olit stkN0 stkP0 memoN0 stkN stkP memoN : List (BitVec 32)}
    {memoV0 memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R Rrest : Mem 64 → Prop} {Q : Post [.bool, i64]} {X : XPost} {ms : Mem 64}
    {G28 : Cont [i32, i32, i32, i32]}
    (hRrest : Rrest = TtsimRest s olit stkN0 stkP0 memoN0 dense gsy gcl gch R)
    (ha : AigRep g aig olit)
    (hnl : nleaf.toNat ≤ 6) (hmn_len : 64 ≤ memoN0.length) (hmv_len : 64 ≤ memoV0.length)
    (hsn : stkN.length = stkN0.length) (hsp : stkP.length = stkP0.length)
    (hmn : memoN.length = memoN0.length) (hmv : memoV.length = memoV0.length)
    (hsp_pos : 0 < spV.toNat) (hsp_le : spV.toNat ≤ 160)
    (hnm_le : nmV.toNat ≤ 64) (hnexp_le : nexpV.toNat ≤ 64)
    (hnd_gt : g.I < nd.toNat) (hnd_le : nd.toNat ≤ g.M)
    (hentry : entry = aig.getD nd.toNat 0#64)
    (hmemo : TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nmV.toNat memoN memoV)
    (hms : TtsimMem cx s aig stkN stkP memoN memoV Rrest ms)
    (hQ : TtsimQ cx lit nleaf all s g aig olit
      stkN0 stkP0 memoN0 memoV0 dense gsy gcl gch R Q)
    (hG28 : ∀ xs m2, TtsimG28Inv cx nleaf all s g aig
      stkN0 stkP0 memoN0 memoV0 Rrest
      (3 * (64 - nexpV.toNat) + spV.toNat) xs m2 → G28 xs m2) :
    wp Γ Q X (ttsimEval cx lit nleaf all s.stk_n s.stk_p s.memo_n s.memo_v
      spV nmV nexpV nd s.I s.M s.aig entry G28) ms := by
  unfold ttsimEval ttsimOuter ttsimOuterGo ttsimGoSeq evalTtsimOp; dsimp only
  dsimp only [TtsimMem] at hms
  have hm' : (arCtxMem cx s ⋆ (array64 s.aig aig ⋆ array (t := i32) s.stk_n stkN ⋆
      array (t := i32) s.stk_p stkP ⋆ array (t := i32) s.memo_n memoN ⋆
      array64 s.memo_v memoV ⋆ Rrest)) ms := by framecalc using hms
  have hlens := arCtxLengths_of_mem hm'
  have hlnode_len := hlens.g_lnode; have hlmask_len := hlens.g_lmask
  let a0 : BitVec 32 := (entry &&& 0xFFFFFFFF#64).setWidth 32
  let b0 : BitVec 32 := (entry >>> ((32#64 : BitVec 64).toNat % 64)).setWidth 32
  have ha0_eq : a0 = aigLo32 entry := aigLo32_mask entry
  have hb0_eq : b0 = aigHi32 entry := aigHi32_shr entry
  let an := a0 >>> 1; let bn := b0 >>> 1
  refine wp_loop_group (fun reme (xs : Tup Val [i32, i64, i64, Ty.bool, Ty.bool]) me =>
      match xs with
      | (jE, va, vb, fa, fb, PUnit.unit) =>
        jE.toNat ≤ nleaf.toNat ∧ reme = nleaf.toNat - jE.toNat ∧ me = ms ∧
        (fa = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all an.toNat va) ∧
        (fb = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all bn.toNat vb)) ?_ ?_
  · intro Je reme ⟨jE, va, vb, fa, fb, ⟨⟩⟩ me hrece ⟨hjE_le, _, hme, hfa, hfb⟩
    subst me; c0_hsteps_nogrp
    · have hjE_lt : jE.toNat < nleaf.toNat := hc
      have hjEp1 := bv32_add1_toNat (by omega : jE.toNat + 1 < 2 ^ 32)
      refine wp_join_group (TtsimNmInv g nleaf s all an.toNat ms) ?_ ?_
      · rintro _ ⟨va', fa', ⟨⟩⟩ m1 ⟨hm1, hfa'⟩; subst m1
        refine wp_join_group (TtsimNmInv g nleaf s all bn.toNat ms) ?_ ?_
        · rintro _ ⟨vb', fb', ⟨⟩⟩ m2 ⟨hm2, hfb'⟩; subst m2; c0_hsteps
          exact hrece (nleaf.toNat - (jE + 1).toNat)
            (jE + 1, va', vb', fa', fb', ⟨⟩) ms (by omega) ⟨by omega, rfl, rfl, hfa', hfb'⟩
        · intro Jb hJb
          have hjE_ln : (BitVec.setWidth 64 jE).toNat < s.g_lnode.length := by
            rw [bv64_sw_toNat]; omega
          have hjE_lm : (BitVec.setWidth 64 jE).toNat < s.g_lmask.length := by
            rw [bv64_sw_toNat]; omega
          c0_hsteps_nogrp
          · exact hJb (vb, fb, ⟨⟩) ms ⟨rfl, hfb⟩
          · exact hJb (s.g_lmask[jE.toNat]'(by omega), true, ⟨⟩) ms
              ⟨rfl, fun _ => nodeMaskOk_lnode_idx hjE_lt (by omega) (by omega) hc⟩
          · exact hJb (vb, fb, ⟨⟩) ms ⟨rfl, hfb⟩
      · intro Ja hJa
        have hjE_ln : (BitVec.setWidth 64 jE).toNat < s.g_lnode.length := by
          rw [bv64_sw_toNat]; omega
        have hjE_lm : (BitVec.setWidth 64 jE).toNat < s.g_lmask.length := by
          rw [bv64_sw_toNat]; omega
        c0_hsteps_nogrp
        · exact hJa (va, fa, ⟨⟩) ms ⟨rfl, hfa⟩
        · exact hJa (s.g_lmask[jE.toNat]'(by omega), true, ⟨⟩) ms
            ⟨rfl, fun _ => nodeMaskOk_lnode_idx hjE_lt (by omega) (by omega) hc⟩
        · exact hJa (va, fa, ⟨⟩) ms ⟨rfl, hfa⟩
    · refine wp_join_group (TtsimNmInv g nleaf s all an.toNat ms) ?_ ?_
      · rintro _ ⟨va1, fa1, ⟨⟩⟩ m1 ⟨hm1, hfa1⟩; subst m1
        refine wp_join_group (TtsimNmInv g nleaf s all bn.toNat ms) ?_ ?_
        · rintro _ ⟨vb1, fb1, ⟨⟩⟩ m2 ⟨hm2, hfb1⟩; subst m2
          change wp Γ Q X (ttsimEvalMemo cx lit nleaf all s.stk_n s.stk_p s.memo_n s.memo_v
            spV nmV nexpV nd s.I s.M s.aig entry G28 va1 vb1 fa1 fb1) ms
          exact ar_ttsim_memo hRrest ha hmn_len hmv_len hsn hsp hmn hmv hsp_pos hsp_le
            hnm_le hnexp_le hnd_gt hnd_le hentry hmemo
            (fun h => ha0_eq ▸ hfa1 h) (fun h => hb0_eq ▸ hfb1 h) hms hQ hG28
        · intro Jb0 hJb0; c0_hsteps_nogrp
          · exact hJb0 (vb, fb, ⟨⟩) ms ⟨rfl, hfb⟩
          · have hbn0 : bn = 0#32 := hc
            exact hJb0 (0#64, true, ⟨⟩) ms ⟨rfl, fun _ => by rw [hbn0]; exact nodeMaskOk_zero⟩
          · exact hJb0 (vb, fb, ⟨⟩) ms ⟨rfl, hfb⟩
      · intro Ja0 hJa0; c0_hsteps_nogrp
        · exact hJa0 (va, fa, ⟨⟩) ms ⟨rfl, hfa⟩
        · have han0 : an = 0#32 := hc
          exact hJa0 (0#64, true, ⟨⟩) ms ⟨rfl, fun _ => by rw [han0]; exact nodeMaskOk_zero⟩
        · exact hJa0 (va, fa, ⟨⟩) ms ⟨rfl, hfa⟩
  · intro Je hJe; c0_hsteps
    exact hJe nleaf.toNat (0#32, 0#64, 0#64, false, false, ⟨⟩) ms
      ⟨Nat.zero_le _, rfl, rfl, (fun h => by cases h), (fun h => by cases h)⟩

/-! ## 3. Main Theorem `ar_ttsim_wp` -/

/-- WP soundness proof for `ar_ttsim` against `arTtsimSpec`. -/
public theorem ar_ttsim_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arTtsimSpec xs m Q X → Func.wp Γ ar_ttsim_body xs m Q X := by
  rintro ⟨cx, lit, nleaf, all, ⟨⟩⟩ m Q X
    ⟨s, g, aig, olit, stkN0, stkP0, memoN0, memoV0, dense, gsy, gcl, gch, R,
     hI_eq, hM_eq, ha, hnl, hsn_len, hsp_len, hmn_len, hmv_len, hm, hQ⟩
  let Rrest := TtsimRest s olit stkN0 stkP0 memoN0 dense gsy gcl gch R
  have hRrest : Rrest = TtsimRest s olit stkN0 stkP0 memoN0 dense gsy gcl gch R := rfl
  have hm0 : TtsimMem cx s aig stkN0 stkP0 memoN0 memoV0 Rrest m := ttsim_unpack_mem hm
  dsimp only [TtsimMem] at hm0
  have hm0' : (arCtxMem cx s ⋆ (array64 s.aig aig ⋆ array (t := i32) s.stk_n stkN0 ⋆
      array (t := i32) s.stk_p stkP0 ⋆ array (t := i32) s.memo_n memoN0 ⋆
      array64 s.memo_v memoV0 ⋆ Rrest)) m := by framecalc using hm0
  have hlens := arCtxLengths_of_mem hm0'
  have hlnode_len := hlens.g_lnode; have hlmask_len := hlens.g_lmask
  have h0_sn : (BitVec.signExtend 64 0#32).toNat < stkN0.length := by
    rw [show (BitVec.signExtend 64 0#32).toNat = 0 from rfl]; omega
  have h0_sp : (BitVec.signExtend 64 0#32).toNat < stkP0.length := by
    rw [show (BitVec.signExtend 64 0#32).toNat = 0 from rfl]; omega
  c0_hsteps_nogrp
  refine wp_loop_group (fun rem ⟨spV, nmV, nexpV, ⟨⟩⟩ ms =>
      spV.toNat ≤ 160 ∧ nmV.toNat ≤ 64 ∧ nexpV.toNat ≤ 64 ∧
      rem = 3 * (64 - nexpV.toNat) + spV.toNat ∧
      ∃ stkN stkP memoN memoV, stkN.length = stkN0.length ∧ stkP.length = stkP0.length ∧
        memoN.length = memoN0.length ∧ memoV.length = memoV0.length ∧
        TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nmV.toNat memoN memoV ∧
        (arCtxMem cx s ⋆ array64 s.aig aig ⋆
          array (t := i32) s.stk_n stkN ⋆ array (t := i32) s.stk_p stkP ⋆
          array (t := i32) s.memo_n memoN ⋆ array64 s.memo_v memoV ⋆ Rrest) ms) ?_ ?_
  · intro Jw rem ⟨spV, nmV, nexpV, ⟨⟩⟩ ms hrec
      ⟨hsp_le, hnm_le, hnexp_le, hrem_eq, stkN, stkP, memoN, memoV, hsn, hsp, hmn, hmv, hmemo, hms⟩
    c0_hsteps_nogrp
    · have hsp_pos : 0 < spV.toNat := hc; have hspm1 := bv32_sub1_toNat hsp_pos
      have hsn_sp : (BitVec.setWidth 64 (spV - 1)).toNat < stkN.length := by
        rw [bv64_sw_toNat, hspm1]; omega
      c0_hsteps_nogrp
      let nd := stkN[(BitVec.setWidth 64 (spV - 1)).toNat]'hsn_sp
      refine wp_loop_group (fun remk ⟨known, j, ⟨⟩⟩ mk =>
          j.toNat ≤ nleaf.toNat ∧ remk = nleaf.toNat - j.toNat ∧ mk = ms) ?_ ?_
      · intro Jk remk ⟨known, j, ⟨⟩⟩ mk hreck ⟨hj_le, _, hmk⟩; subst mk; c0_hsteps_nogrp
        · have hj_lt : j.toNat < nleaf.toNat := hc
          have hjp1 := bv32_add1_toNat (by omega : j.toNat + 1 < 2 ^ 32)
          have hj6 : (BitVec.setWidth 64 j).toNat < 6 := by rw [bv64_sw_toNat]; omega
          refine wp_join_group (fun ⟨_known', ⟨⟩⟩ mk' => mk' = ms)
            (fun _ ⟨known', ⟨⟩⟩ mk' hmk' => by
              subst mk'; c0_hsteps
              exact hreck (nleaf.toNat - (j + 1).toNat) (known', j + 1, ⟨⟩) ms
                (by omega) ⟨by omega, rfl, rfl⟩)
            (fun Jj hJj => by
              c0_hsteps_nogrp
              · exact hJj (true, ⟨⟩) ms rfl
              · exact hJj (known, ⟨⟩) ms rfl)
        · refine wp_join_group (fun (_ : Tup Val [Ty.bool]) mk' => mk' = ms)
            (fun _ (xs1 : Tup Val [Ty.bool]) mk' hmk' => by
              rcases xs1 with ⟨known', ⟨⟩⟩; subst mk'
              refine wp_join_group (fun (_ : Tup Val [Ty.bool, i32]) mk'' => mk'' = ms)
                (fun _ (xs2 : Tup Val [Ty.bool, i32]) mk'' hmk'' => by
                  rcases xs2 with ⟨known'', _j2, ⟨⟩⟩
                  subst mk''; c0_hsteps_nogrp
                  · exact hrec (3 * (64 - nexpV.toNat) + (spV - 1).toNat)
                      (spV - 1, nmV, nexpV, ⟨⟩) ms (by omega)
                      ⟨by omega, hnm_le, hnexp_le, rfl, stkN, stkP, memoN, memoV,
                        hsn, hsp, hmn, hmv, hmemo, hms⟩
                  · rw [hRrest] at hms
                    exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
                      (fun h => by cases h) (ttsim_repack_mem hsn hsp hmn hms)
                  · rw [hRrest] at hms
                    exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
                      (fun h => by cases h) (ttsim_repack_mem hsn hsp hmn hms)
                  · have hnd_mod : (2 ^ 32 - (1 : BitVec 32).toNat + spV.toNat) % 2 ^ 32 =
                        spV.toNat - 1 := by
                      rw [show (1 : BitVec 32).toNat = 1 from rfl]; omega
                    have hnd_val : nd =
                        stkN[(2 ^ 32 - (1 : BitVec 32).toNat + spV.toNat) % 2 ^ 32]'(by
                        omega) := by dsimp [nd]; congr 1
                    have hnd_lt_I : ¬ nd.toNat ≤ s.I.toNat := by rw [hnd_val]; assumption
                    have hnd_gt_M : ¬ s.M.toNat < nd.toNat := by rw [hnd_val]; exact hc
                    have hnd_gt : g.I < nd.toNat := by rw [← hI_eq]; omega
                    have hnd_le : nd.toNat ≤ g.M := by rw [← hM_eq]; omega
                    have hidx_lt : (BitVec.setWidth 64 nd).toNat < aig.length := by
                      rw [bv64_sw_toNat, ha.aig_len]; have := ha.m_eq; omega
                    have hsp_p : (BitVec.setWidth 64 (spV - 1)).toNat < stkP.length := by
                      rw [bv64_sw_toNat, hspm1]; omega
                    c0_hsteps_nogrp
                    refine wp_join_group (fun (xs28 : Tup Val [i32, i32, i32, i32]) m2 =>
                        match xs28 with
                        | (sp2, nm2, nexp2, _u2, PUnit.unit) =>
                          sp2.toNat ≤ 160 ∧ nm2.toNat ≤ 64 ∧ nexp2.toNat ≤ 64 ∧
                          3 * (64 - nexp2.toNat) + sp2.toNat < rem ∧ ∃ stkN2 stkP2 memoN2 memoV2,
                            stkN2.length = stkN0.length ∧ stkP2.length = stkP0.length ∧
                            memoN2.length = memoN0.length ∧ memoV2.length = memoV0.length ∧
                            TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all
                              nm2.toNat memoN2 memoV2 ∧
                            (arCtxMem cx s ⋆ array64 s.aig aig ⋆
                              array (t := i32) s.stk_n stkN2 ⋆ array (t := i32) s.stk_p stkP2 ⋆
                              array (t := i32) s.memo_n memoN2 ⋆ array64 s.memo_v memoV2 ⋆
                              Rrest) m2) ?_ ?_
                    · intro _ xs28 m2 h28
                      rcases xs28 with ⟨sp2, nm2, nexp2, _u2, ⟨⟩⟩
                      rcases h28 with ⟨h1, h2, h3, hlt, rest⟩; c0_hsteps
                      exact hrec (3 * (64 - nexp2.toNat) + sp2.toNat) (sp2, nm2, nexp2, ⟨⟩)
                        m2 hlt ⟨h1, h2, h3, rfl, rest⟩
                    · intro G28 hG28
                      have hstkP_set :
                          (stkP.set (BitVec.setWidth 64 (spV - 1)).toNat 1).length =
                            stkP0.length := by simp [hsp]
                      c0_hsteps_nogrp
                      · exact hQ false 0#64 stkN
                          (stkP.set (BitVec.setWidth 64 (spV - 1)).toNat 1) memoN memoV m
                          hsn hstkP_set hmn hmv (fun h => by cases h)
                          (ttsim_repack_mem hsn hstkP_set hmn (by rw [← hRrest]; framecalc))
                      · exact hQ false 0#64 stkN
                          (stkP.set (BitVec.setWidth 64 (spV - 1)).toNat 1) memoN memoV m
                          hsn hstkP_set hmn hmv (fun h => by cases h)
                          (ttsim_repack_mem hsn hstkP_set hmn (by rw [← hRrest]; framecalc))
                      · have hnexp1 := bv32_add1_toNat (by omega : nexpV.toNat + 1 < 2 ^ 32)
                        have hnexp_le64 : nexpV.toNat + 1 ≤ 64 := by
                          have h' : ¬ BitVec.toNat (64 : BitVec 32) <
                              (nexpV.toNat + BitVec.toNat (1 : BitVec 32)) % 2 ^ 32 := by
                            assumption
                          rw [show BitVec.toNat (64 : BitVec 32) = 64 from rfl,
                            show BitVec.toNat (1 : BitVec 32) = 1 from rfl] at h'
                          omega
                        have hsp2_le : spV.toNat + 2 ≤ 160 := by
                          rw [show BitVec.toNat (160 : BitVec 32) = 160 from rfl,
                            show BitVec.toNat (2 : BitVec 32) = 2 from rfl] at hc
                          omega
                        have hspp1 := bv32_add1_toNat (by omega : spV.toNat + 1 < 2 ^ 32)
                        have hspp2 :=
                          bv32_add1_toNat (by omega : (spV + 1).toNat + 1 < 2 ^ 32)
                        have hsp_sp : (BitVec.setWidth 64 spV).toNat <
                            (stkP.set (BitVec.setWidth 64 (spV - 1)).toNat 1).length := by
                          rw [List.length_set, bv64_sw_toNat]; omega
                        let eNd := aig[(BitVec.setWidth 64 nd).toNat]'hidx_lt
                        let aNd := (eNd &&& 0xFFFFFFFF#64).setWidth 32
                        let bNd := (eNd >>> ((32#64 : BitVec 64).toNat % 64)).setWidth 32
                        have hsn_sp2 : (BitVec.setWidth 64 (spV + 1)).toNat <
                            (stkN.set (BitVec.setWidth 64 spV).toNat (aNd >>> 1)).length := by
                          rw [List.length_set, bv64_sw_toNat, hspp1]; omega
                        have hsp_sp2 : (BitVec.setWidth 64 (spV + 1)).toNat <
                            ((stkP.set (BitVec.setWidth 64 (spV - 1)).toNat 1).set
                              (BitVec.setWidth 64 spV).toNat 0).length := by
                          rw [List.length_set, List.length_set, bv64_sw_toNat, hspp1]; omega
                        c0_hsteps
                        let stkN2 := (stkN.set (BitVec.setWidth 64 spV).toNat
                          (aNd >>> 1)).set (BitVec.setWidth 64 (spV + 1)).toNat (bNd >>> 1)
                        let stkP2 := ((stkP.set (BitVec.setWidth 64 (spV - 1)).toNat 1).set
                          (BitVec.setWidth 64 spV).toNat 0).set
                          (BitVec.setWidth 64 (spV + 1)).toNat 0
                        refine hG28 (spV + 1 + 1, nmV, nexpV + 1, _j2, ⟨⟩) _
                          ⟨by rw [hspp2, hspp1]; omega, hnm_le, by rw [hnexp1]; omega,
                           by rw [hrem_eq, hnexp1, hspp2, hspp1]; omega,
                           stkN2, stkP2, memoN, memoV,
                           by simp [stkN2, hsn], by simp [stkP2, hsp], hmn, hmv, hmemo, ?_⟩
                        dsimp only [stkN2, stkP2, aNd, bNd, eNd, nd]; framecalc
                      · change wp Γ Q X
                          (ttsimEval cx lit nleaf all s.stk_n s.stk_p s.memo_n s.memo_v
                            spV nmV nexpV nd s.I s.M s.aig
                            (aig[(BitVec.setWidth 64 nd).toNat]'hidx_lt) G28) ms
                        exact ar_ttsim_eval hRrest ha hnl hmn_len hmv_len hsn hsp hmn hmv
                          hsp_pos hsp_le hnm_le hnexp_le hnd_gt hnd_le
                          (getElem_eq_getD 0#64 hidx_lt bv64_sw_toNat)
                          hmemo hms hQ (fun xs m2 hxs => by
                            rcases xs with ⟨sp2, nm2, nexp2, u2, ⟨⟩⟩; rw [← hrem_eq] at hxs
                            exact hG28 (sp2, nm2, nexp2, u2, ⟨⟩) m2 hxs))
                (fun Jm hJm => by
                  c0_hsteps_nogrp
                  · exact hJm (known', _, ⟨⟩) ms rfl
                  · refine wp_loop_group (fun remm ⟨knm, jm, ⟨⟩⟩ mm =>
                        jm.toNat ≤ nmV.toNat ∧ remm = nmV.toNat - jm.toNat ∧ mm = ms) ?_ ?_
                    · intro Jm2 remm ⟨knm, jm, ⟨⟩⟩ mm hrecm2 ⟨hjm_le, _, hmm⟩
                      subst mm; c0_hsteps_nogrp
                      · have hjm_lt : jm.toNat < nmV.toNat := hc
                        have hjmp1 := bv32_add1_toNat (by omega : jm.toNat + 1 < 2 ^ 32)
                        have hmn_j : (BitVec.setWidth 64 jm).toNat < memoN.length := by
                          rw [bv64_sw_toNat]; omega
                        refine wp_join_group (fun ⟨_kn', ⟨⟩⟩ mm' => mm' = ms)
                          (fun _ ⟨kn', ⟨⟩⟩ mm' hmm' => by
                            subst mm'; c0_hsteps
                            exact hrecm2 (nmV.toNat - (jm + 1).toNat) (kn', jm + 1, ⟨⟩) ms
                              (by omega) ⟨by omega, rfl, rfl⟩)
                          (fun Jj3 hJj3 => by
                            c0_hsteps_nogrp
                            · exact hJj3 (true, ⟨⟩) ms rfl
                            · exact hJj3 (knm, ⟨⟩) ms rfl)
                      · exact hJm (knm, jm, ⟨⟩) ms rfl
                    · intro Jm2 hJm2; c0_hsteps
                      exact hJm2 nmV.toNat (known', 0#32, ⟨⟩) ms ⟨Nat.zero_le _, rfl, rfl⟩))
            (fun J0 hJ0 => by
              c0_hsteps_nogrp
              · exact hJ0 (known, ⟨⟩) ms rfl
              · exact hJ0 (true, ⟨⟩) ms rfl
              · exact hJ0 (known, ⟨⟩) ms rfl)
      · intro Jk hJk; c0_hsteps
        exact hJk nleaf.toNat (false, 0#32, ⟨⟩) ms ⟨Nat.zero_le _, rfl, rfl⟩
    · change wp Γ Q X (ttsimExit cx lit nleaf all s.stk_n s.stk_p s.memo_n s.memo_v
          spV nmV nexpV) ms
      exact ar_ttsim_exit hRrest hnl hmn_len hmv_len hsn hsp hmn hmv hnm_le hmemo hms hQ
  · intro Jw hJw; have hsn_0 : (BitVec.signExtend 64 0#32 * 4#64).toNat = 0 := rfl; c0_hsteps
    refine hJw (3 * 64 + 1) (1#32, 0#32, 0#32, ⟨⟩) _
      ⟨by decide, by decide, by decide, rfl,
       stkN0.set 0 (lit >>> 1), stkP0.set 0 0, memoN0, memoV0,
       by simp, by simp, rfl, rfl,
       fun t ρ ht hall hl k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    framecalc

end LeanQbe.T.Examples.Arisca.Proofs.Driver
