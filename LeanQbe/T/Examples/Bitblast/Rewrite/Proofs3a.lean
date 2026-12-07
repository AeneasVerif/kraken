/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs2a
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Bitblast.Rewrite.Proofs3a`: WP Proofs for `rw_opt_shift_un` & `rw_opt_slice`

Proves `Func.wp` (`<= std3`, `0` `sorry`) for:
- `rw_opt_shift_un` (unary rotate/ashrc/reverse/clz/cpop + variable shifts `shl`/`ushr`/`ashr`)
- `rw_opt_slice` (`extract`, `append`, `replicate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.PropSls
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-! ## 1. Contracts for `rw_opt_shift_un` & `rw_opt_slice` -/

@[expose] def rwOptShiftUnSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨stPtr, op, w, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ea eT : BVExpr w.toNat) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      ((opRotL ≤ op.toNat ∧ op.toNat ≤ opCpop) ∨
        (opShl ≤ op.toNat ∧ op.toNat ≤ opAshr)) ∧
      a.toNat < s.nn ∧ s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a.toNat b.toNat 0 ∧
      decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
        some (.bv w.toNat eT) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
            ∀ env, e'.eval env = eT.eval env) →
        Q (res, ()) mem'

@[expose] def rwOptSliceSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨stPtr, op, w, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (eT : BVExpr w.toNat) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      (op.toNat = opExtract ∨ op.toNat = opAppend ∨ op.toNat = opReplicate) ∧
      NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a.toNat b.toNat 0 ∧
      decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
        some (.bv w.toNat eT) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
            ∀ env, e'.eval env = eT.eval env) →
        Q (res, ()) mem'

end

/-! ## 2. Pure Context Box & BitVec Shift / Slice Soundness Helpers -/

private structure OptBvTargetCtx (cfg : RwCfg) (s : RwState) (w : BitVec 32)
    (eT : BVExpr w.toNat) (R : Mem 64 → Prop)
    (Q : Post [i32]) : Prop where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hQ : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
    (res ≠ rwErr → res.toNat < s'.nn ∧
      ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
        ∀ env, e'.eval env = eT.eval env) →
    Q (res, ()) mem'

private theorem ret_c64_t {Γ : Env} {cfg : RwCfg} {s : RwState} {w : BitVec 32}
    {eT : BVExpr w.toNat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m) (v : BitVec 64)
    (hev : ∀ env, eT.eval env = BitVec.ofNat w.toNat v.toNat) :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
      (Arg.var cfg.stPtr, Arg.var w, Arg.var v, ())
      (fun r => Expr.ret (Arg.var r.fst, ()))) m := by
  refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w, v, ()) m _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hBox.hQ res s' m' hInv' hExt' hm' ?_
      intro hne
      obtain ⟨_, hlt, e', hget, he⟩ := hres hne
      exact ⟨hlt, e', hget, fun env => by rw [he env, hev env]⟩

private theorem bv_cast_getLsbD_3a {a b : Nat} (h : a = b) (v : BitVec b) (j : Nat) :
    (h ▸ v).getLsbD j = v.getLsbD j := by
  subst h; rfl

private theorem bv_eval_append_getLsbD_3a {lw rw_ w : Nat} (h : w = lw + rw_)
    (el : BVExpr lw) (er : BVExpr rw_) (env : BVExpr.Assignment) (j : Nat) :
    ((BVExpr.append el er h).eval env).getLsbD j =
      if j < rw_ then (er.eval env).getLsbD j else (el.eval env).getLsbD (j - rw_) := by
  subst h; simp [BVExpr.eval, BitVec.getLsbD_append]

private theorem kb_low_zeros_3a {w k : Nat} {v : BitVec w} (hw : w ≤ 64)
    (hz : ∀ j < k, v.getLsbD j = false) :
    KnownBitsSound w (mask64 k) 0#64 v := by
  intro _ j hj
  have hj64 : j < 64 := by omega
  simp only [mask64_getLsbD, hj64, and_true, decide_eq_true_eq, BitVec.getLsbD_zero]
  exact ⟨fun hjk => hz j hjk, fun h => by cases h⟩

private theorem kb_high_zeros_3a {w k : Nat} {v : BitVec w} (hw : w ≤ 64)
    (hz : ∀ j, k ≤ j → j < w → v.getLsbD j = false) :
    KnownBitsSound w (~~~(mask64 k) &&& mask64 w) 0#64 v := by
  intro _ j hj
  have hj64 : j < 64 := by omega
  refine ⟨fun h => ?_, fun h => by simp at h⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, hj, hj64, and_self,
    decide_true, Bool.and_true, Bool.true_and] at h
  by_cases hjk : j < k
  · simp [hjk] at h
  · exact hz j (by omega) hj

private theorem bv_rotl_mod_zero {w n : Nat} (x : BitVec w) (h : w = 0 ∨ n % w = 0) :
    x.rotateLeft n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases h with rfl | hmod
  · omega
  · rw [BitVec.getLsbD_rotateLeft]; simp [hi, hmod]

private theorem bv_rotr_mod_zero {w n : Nat} (x : BitVec w) (h : w = 0 ∨ n % w = 0) :
    x.rotateRight n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases h with rfl | hmod
  · omega
  · rw [BitVec.getLsbD_rotateRight]; simp [hi, hmod]

private theorem bv_zero_shiftLeft {w nw : Nat} (s : BitVec nw) : (0#w) <<< s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((0#w) <<< s.toNat).getLsbD i = _
  rw [BitVec.getLsbD_shiftLeft]; simp

private theorem bv_zero_shiftRight {w nw : Nat} (s : BitVec nw) : (0#w) >>> s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((0#w) >>> s.toNat).getLsbD i = _
  rw [BitVec.getLsbD_ushiftRight]; simp

private theorem bv_zero_sshiftRight' {w nw : Nat} (s : BitVec nw) :
    (0#w).sshiftRight' s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((0#w).sshiftRight s.toNat).getLsbD i = (0#w).getLsbD i
  rw [BitVec.getLsbD_sshiftRight]; simp [show ¬ (w ≤ i) by omega]

private theorem bv_allOnes_sshiftRight' {w nw : Nat} (s : BitVec nw) :
    (BitVec.allOnes w).sshiftRight' s = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((BitVec.allOnes w).sshiftRight s.toNat).getLsbD i = (BitVec.allOnes w).getLsbD i
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, BitVec.msb_eq_getLsbD_last]
  have hnotge : ¬ (w ≤ i) := by omega
  have hlast : w - 1 < w := by omega
  simp only [hnotge, decide_false, Bool.not_false, Bool.true_and, hi, decide_true,
    BitVec.getLsbD_allOnes, hlast]
  split <;> simp [*]

private theorem bv_shiftLeft_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x <<< s = x := by
  apply BitVec.eq_of_toNat_eq; simp [hs]

private theorem bv_shiftRight_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x >>> s = x := by
  apply BitVec.eq_of_toNat_eq; simp [hs]

private theorem bv_sshiftRight'_zero {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : s.toNat = 0) : x.sshiftRight' s = x := by
  change x.sshiftRight s.toNat = x; rw [hs]; exact rw_ashrc_zero x

private theorem bv_shiftLeft_ge {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : w ≤ s.toNat) : x <<< s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (x <<< s.toNat).getLsbD i = _
  rw [BitVec.getLsbD_shiftLeft]; simp [show i < s.toNat by omega]

private theorem bv_shiftRight_ge {w nw : Nat} (x : BitVec w) (s : BitVec nw)
    (hs : w ≤ s.toNat) : x >>> s = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (x >>> s.toNat).getLsbD i = (0#w).getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge x (s.toNat + i) (by omega),
    BitVec.getLsbD_zero]

private theorem bv_shiftLeft_const_lt {w nw : Nat} (hw : w ≤ 64) (va : BitVec 64)
    (s : BitVec nw) (s64 : BitVec 64) (hs : s.toNat = s64.toNat) (_hlt : s64.toNat < w) :
    BitVec.ofNat w (va &&& mask64 w).toNat <<< s =
      BitVec.ofNat w (((va &&& mask64 w) <<< s64.toNat) &&& mask64 w).toNat := by
  rw [ofNat_and_mask64 hw, ofNat_and_mask64 hw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  change (BitVec.ofNat w va.toNat <<< s.toNat).getLsbD i =
    (BitVec.ofNat w ((va &&& mask64 w) <<< s64.toNat).toNat).getLsbD i
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_shiftLeft]
  simp only [hi, hi64, decide_true, Bool.true_and, hs]
  by_cases his : i < s64.toNat
  · simp [his]
  · have hsubw : i - s64.toNat < w := by omega
    have hsub64 : i - s64.toNat < 64 := by omega
    simp [his, mask64_getLsbD, hsubw, hsub64]

private theorem bv_shiftRight_const_lt {w nw : Nat} (hw : w ≤ 64) (va : BitVec 64)
    (s : BitVec nw) (s64 : BitVec 64) (hs : s.toNat = s64.toNat) (_hlt : s64.toNat < w) :
    BitVec.ofNat w (va &&& mask64 w).toNat >>> s =
      BitVec.ofNat w (((va &&& mask64 w) >>> s64.toNat) &&& mask64 w).toNat := by
  rw [ofNat_and_mask64 hw, ofNat_and_mask64 hw]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.ofNat w va.toNat >>> s.toNat).getLsbD i =
    (BitVec.ofNat w ((va &&& mask64 w) >>> s64.toNat).toNat).getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and, hs, BitVec.getLsbD_and, mask64_getLsbD]
  by_cases hsum : s64.toNat + i < w
  · have hsum64 : s64.toNat + i < 64 := by omega
    simp [hsum, hsum64]
  · simp [hsum]

private theorem bv_cast_map_eq {m : RadixTree ProgNode} {i w1 w2 : Nat} {e : BVExpr w1}
    (hw : w1 = w2) (hg : m.get? i = some (.bv w1 e)) :
    ∃ e' : BVExpr w2, m.get? i = some (.bv w2 e') ∧
      ∀ env, e'.eval env = BitVec.cast hw (e.eval env) := by
  subst hw; exact ⟨e, hg, fun _ => rfl⟩

private theorem ofNat64_of_ev_eq {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    BitVec.ofNat w (BitVec.ofNat 64 x.toNat).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (bv_toNat_lt_64 hw x), Nat.mod_eq_of_lt x.isLt]

private theorem ofNat64_val_and_mask64 {w : Nat} (hw : w ≤ 64) (va : BitVec 64) :
    BitVec.ofNat 64 (BitVec.ofNat w (va &&& mask64 w).toNat).toNat = va &&& mask64 w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, toNat_and_mask64 hw, Nat.mod_mod]
  have hlt : va.toNat % 2 ^ w < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by decide) hw)
  exact Nat.mod_eq_of_lt hlt

private theorem decode_bvUn_eq {cfg : RwCfg} {s : RwState} {op w a b : Nat}
    {ea eT : BVExpr w} (hga : s.ndMap.get? a = some (.bv w ea))
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op w a b 0 = some (.bv w eT)) :
    (op = opRotL → eT = .un (.rotateLeft b) ea) ∧
    (op = opRotR → eT = .un (.rotateRight b) ea) ∧
    (op = opAshrC → eT = .un (.arithShiftRightConst b) ea) ∧
    (op = opReverse → eT = .un .reverse ea) ∧
    (op = opClz → eT = .un .clz ea) ∧
    (op = opCpop → eT = .un .cpop ea) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; rw [show opRotL = 11 from rfl, decodeNode_11] at hdec
    unfold mkBvUn at hdec; simp [hga] at hdec; exact hdec.symm
  · intro h; subst h; rw [show opRotR = 12 from rfl, decodeNode_12] at hdec
    unfold mkBvUn at hdec; simp [hga] at hdec; exact hdec.symm
  · intro h; subst h; rw [show opAshrC = 13 from rfl, decodeNode_13] at hdec
    unfold mkBvUn at hdec; simp [hga] at hdec; exact hdec.symm
  · intro h; subst h; rw [show opReverse = 14 from rfl, decodeNode_14] at hdec
    unfold mkBvUn at hdec; simp [hga] at hdec; exact hdec.symm
  · intro h; subst h; rw [show opClz = 15 from rfl, decodeNode_15] at hdec
    unfold mkBvUn at hdec; simp [hga] at hdec; exact hdec.symm
  · intro h; subst h; rw [show opCpop = 16 from rfl, decodeNode_16] at hdec
    unfold mkBvUn at hdec; simp [hga] at hdec; exact hdec.symm

private theorem decode_shift_eq {cfg : RwCfg} {s : RwState} {op w a b : Nat}
    {ea eT : BVExpr w} (hInv : OutDagInv cfg s)
    (hga : s.ndMap.get? a = some (.bv w ea))
    (hlo : opShl ≤ op) (hhi : op ≤ opAshr)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op w a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op w a b 0 = some (.bv w eT)) :
    b < s.nn ∧
    ∃ (bw : Nat) (eb : BVExpr bw),
      s.ndMap.get? b = some (.bv bw eb) ∧
      ndW s.outNd (5 * b + 1) = bw ∧
      (op = opShl → ∀ env, eT.eval env = ea.eval env <<< eb.eval env) ∧
      (op = opUshr → ∀ env, eT.eval env = ea.eval env >>> eb.eval env) ∧
      (op = opAshr → ∀ env, eT.eval env = (ea.eval env).sshiftRight' (eb.eval env)) := by
  have hsh := hwf.2.2.2.2.2.2.2.2.1 ⟨hlo, hhi⟩
  have hb : b < s.nn := hsh.2.1
  refine ⟨hb, ?_⟩
  obtain ⟨ndb, hndb, _, hbv, _⟩ := hInv.nodeDec b hb
  obtain ⟨eb, rfl, _⟩ := hbv hsh.2.2.2.1
  have hwb := (outDag_bv_info hInv hb hndb).2.1
  refine ⟨_, eb, hndb, hwb, ?_, ?_, ?_⟩
  · intro h; subst h; rw [show opShl = 19 from rfl, decodeNode_19, hga, hndb] at hdec
    simp only [↓reduceDIte, Option.some.injEq, ProgNode.bv.injEq, heq_eq_eq, true_and] at hdec
    subst hdec; intro _; rfl
  · intro h; subst h; rw [show opUshr = 20 from rfl, decodeNode_20, hga, hndb] at hdec
    simp only [↓reduceDIte, Option.some.injEq, ProgNode.bv.injEq, heq_eq_eq, true_and] at hdec
    subst hdec; intro _; rfl
  · intro h; subst h; rw [show opAshr = 21 from rfl, decodeNode_21, hga, hndb] at hdec
    simp only [↓reduceDIte, Option.some.injEq, ProgNode.bv.injEq, heq_eq_eq, true_and] at hdec
    subst hdec; intro _; rfl

private theorem bv_replicate_zero {w : Nat} (e : BVExpr w) (h : 0 = w * 0) :
    (BVExpr.replicate 0 e h).eval = fun _ => 0#0 := by
  funext env; apply BitVec.eq_of_getLsbD_eq; intro i hi; omega

private theorem bv_replicate_one {w : Nat} (e : BVExpr w) (h : w = w * 1) :
    ∀ env, (BVExpr.replicate 1 e h).eval env = e.eval env := by
  intro env; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BVExpr.eval]
  have hrep : ∀ {n m : Nat} (h' : m * 1 = n) (x : BitVec m) (j : Nat),
      (h' ▸ BitVec.replicate 1 x).getLsbD j = (BitVec.replicate 1 x).getLsbD j := by
    intro n m h' x j; subst h'; rfl
  rw [hrep, BitVec.getLsbD_replicate]
  simp [hi, Nat.mod_eq_of_lt hi]

private theorem ret_raw_t {Γ : Env} {cfg : RwCfg} {s : RwState}
    {op w a b : BitVec 32} {eT : BVExpr w.toNat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a.toNat b.toNat 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
      some (.bv w.toNat eT)) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
      (Arg.var cfg.stPtr, Arg.var op, Arg.var w, Arg.var a, Arg.var b, Arg.imm 0, ())
      (fun r => Expr.ret (Arg.var r.fst, ()))) m := by
  refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, op, w, a, b, 0#32, ()) m _ X ?_)
  refine ⟨cfg, s, .bv w.toNat eT, R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hBox.hQ res s' m' hInv' hExt' hm' ?_
      intro hne; obtain ⟨hlt, hgr⟩ := hres hne
      exact ⟨hlt, eT, hgr, fun _ => rfl⟩

private theorem unary_const_val_eq {cfg : RwCfg} {s : RwState} {w a : BitVec 32}
    {ea : BVExpr w.toNat} (hInv : OutDagInv cfg s) (hw64 : w.toNat ≤ 64)
    (ha : a.toNat < s.nn) (ha_ok1 : a.toNat < s.ok1.length)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hfa : ((s.ok0.getD a.toNat 0#64 ||| s.ok1.getD a.toNat 0#64) &&&
      mask64 w.toNat) = mask64 w.toNat) :
    (∀ env, ea.eval env =
      BitVec.ofNat w.toNat (s.ok1.getD a.toNat 0#64 &&& mask64 w.toNat).toNat) ∧
    (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat) =
      BitVec.ofNat 64
        (BitVec.ofNat w.toNat
          (s.ok1.getD a.toNat 0#64 &&& mask64 w.toNat).toNat).toNat :=
  ⟨outDag_const_val hInv ha hw64 hga hfa, by
    rw [ofNat64_val_and_mask64 hw64, ok_getElem_eq_getD ha_ok1]⟩

private theorem unary_const_op_ev {cfg : RwCfg} {s : RwState} {w a : BitVec 32}
    {ea eT : BVExpr w.toNat} {uop : BVUnOp}
    (f64 : BitVec 64 → BitVec 64)
    (hInv : OutDagInv cfg s) (hw64 : w.toNat ≤ 64)
    (ha : a.toNat < s.nn) (ha_ok1 : a.toNat < s.ok1.length)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hfa : ((s.ok0.getD a.toNat 0#64 ||| s.ok1.getD a.toNat 0#64) &&&
      mask64 w.toNat) = mask64 w.toNat)
    (heT : eT = .un uop ea)
    (hf64 : ∀ x : BitVec w.toNat,
      f64 (BitVec.ofNat 64 x.toNat) = BitVec.ofNat 64 (uop.eval x).toNat) :
    ∀ env, eT.eval env =
      BitVec.ofNat w.toNat (f64 (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat)).toNat := by
  have ⟨hcva, hveq⟩ := unary_const_val_eq hInv hw64 ha ha_ok1 hga hfa
  intro env
  rw [heT]; simp only [BVExpr.eval, hcva env]
  rw [hveq, hf64, ofNat64_of_ev_eq hw64]

private theorem shl_const_const_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a : BitVec 32} {bw : Nat} {ea eT : BVExpr w.toNat} {eb : BVExpr bw}
    {sv : BitVec 64} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m7)
    (hw64 : w.toNat ≤ 64) (ha : a.toNat < s.nn) (ha_ok1 : a.toNat < s.ok1.length)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hfa : ((s.ok0.getD a.toNat 0#64 ||| s.ok1.getD a.toNat 0#64) &&&
      mask64 w.toNat) = mask64 w.toNat)
    (hshl : ∀ env, eT.eval env = ea.eval env <<< eb.eval env)
    (hsv_ev : ∀ env, (eb.eval env).toNat = sv.toNat) :
    wp Γ Q X
      (Expr.group
        (fun _Js =>
          Blocks.cons (ts := [i64])
            (fun p32 =>
              Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                (Arg.var cfg.stPtr, Arg.var w, Arg.var p32.fst, ())
                fun r => Expr.ret (Arg.var r.fst, ()))
            Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var w, ()) }
          fun pw =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                args := (Arg.var sv, Arg.var pw.fst, ()) }
            fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.jump Js.fst (Arg.imm 0, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.shl i64,
                    args := (Arg.var (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat),
                      Arg.var sv, ()) }
                fun ps =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.and i64,
                      args := (Arg.var ps.fst, Arg.var (mask64 w.toNat), ()) }
                  fun pa => Expr.jump Js.fst (Arg.var pa.fst, ())))) m7 := by
  have hcva := outDag_const_val hBox.hInv ha hw64 hga hfa
  refine wp_join_state (ts := [i64]) (fun rv : BitVec 64 => (rv, ()))
    (fun rv mC => mC = m7 ∧
      ∀ env, eT.eval env = BitVec.ofNat w.toNat rv.toNat) ?_ ?_
  · intro _JC rv mC ⟨rfl, hev⟩
    exact ret_c64_t hConst hBox hm rv hev
  · intro JC hJC
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hge : w.toNat ≤ sv.toNat := by
            have h : w.toNat % 2 ^ 64 ≤ sv.toNat := by assumption
            omega
          exact ⟨rfl, fun env => by
            rw [hshl env]
            exact bv_shiftLeft_ge _ _ (by rw [hsv_ev env]; exact hge)⟩
      · ftactic =>
          have hlt : sv.toNat < w.toNat := by
            have h : ¬ w.toNat % 2 ^ 64 ≤ sv.toNat := by assumption
            omega
          exact ⟨rfl, fun env => by
            rw [hshl env, hcva env,
              show sv.toNat % 64 = sv.toNat from Nat.mod_eq_of_lt (by omega)]
            simpa only [ok_getElem_eq_getD ha_ok1] using
              bv_shiftLeft_const_lt hw64 (s.ok1.getD a.toNat 0#64)
                (eb.eval env) sv (hsv_ev env) hlt⟩

private theorem ushr_const_const_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a : BitVec 32} {bw : Nat} {ea eT : BVExpr w.toNat} {eb : BVExpr bw}
    {sv : BitVec 64} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m7)
    (hw64 : w.toNat ≤ 64) (ha : a.toNat < s.nn) (ha_ok1 : a.toNat < s.ok1.length)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hfa : ((s.ok0.getD a.toNat 0#64 ||| s.ok1.getD a.toNat 0#64) &&&
      mask64 w.toNat) = mask64 w.toNat)
    (hushr : ∀ env, eT.eval env = ea.eval env >>> eb.eval env)
    (hsv_ev : ∀ env, (eb.eval env).toNat = sv.toNat) :
    wp Γ Q X
      (Expr.group
        (fun _Js =>
          Blocks.cons (ts := [i64])
            (fun p33 =>
              Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                (Arg.var cfg.stPtr, Arg.var w, Arg.var p33.fst, ())
                fun r => Expr.ret (Arg.var r.fst, ()))
            Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var w, ()) }
          fun pw =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                args := (Arg.var sv, Arg.var pw.fst, ()) }
            fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.jump Js.fst (Arg.imm 0, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.lshr i64,
                    args := (Arg.var (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat),
                      Arg.var sv, ()) }
                fun ps =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.and i64,
                      args := (Arg.var ps.fst, Arg.var (mask64 w.toNat), ()) }
                  fun pa => Expr.jump Js.fst (Arg.var pa.fst, ())))) m7 := by
  have hcva := outDag_const_val hBox.hInv ha hw64 hga hfa
  refine wp_join_state (ts := [i64]) (fun rv : BitVec 64 => (rv, ()))
    (fun rv mC => mC = m7 ∧
      ∀ env, eT.eval env = BitVec.ofNat w.toNat rv.toNat) ?_ ?_
  · intro _JC rv mC ⟨rfl, hev⟩
    exact ret_c64_t hConst hBox hm rv hev
  · intro JC hJC
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hge : w.toNat ≤ sv.toNat := by
            have h : w.toNat % 2 ^ 64 ≤ sv.toNat := by assumption
            omega
          exact ⟨rfl, fun env => by
            rw [hushr env]
            exact bv_shiftRight_ge _ _ (by rw [hsv_ev env]; exact hge)⟩
      · ftactic =>
          have hlt : sv.toNat < w.toNat := by
            have h : ¬ w.toNat % 2 ^ 64 ≤ sv.toNat := by assumption
            omega
          exact ⟨rfl, fun env => by
            rw [hushr env, hcva env,
              show sv.toNat % 64 = sv.toNat from Nat.mod_eq_of_lt (by omega)]
            simpa only [ok_getElem_eq_getD ha_ok1] using
              bv_shiftRight_const_lt hw64 (s.ok1.getD a.toNat 0#64)
                (eb.eval env) sv (hsv_ev env) hlt⟩

private theorem ashr_const_const_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a : BitVec 32} {bw : Nat} {ea eT : BVExpr w.toNat} {eb : BVExpr bw}
    {sv : BitVec 64} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hAshr : Γ.Has "rw_ashr64" rwAshr64Spec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m7)
    (hw64 : w.toNat ≤ 64) (ha : a.toNat < s.nn) (ha_ok1 : a.toNat < s.ok1.length)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hfa : ((s.ok0.getD a.toNat 0#64 ||| s.ok1.getD a.toNat 0#64) &&&
      mask64 w.toNat) = mask64 w.toNat)
    (hashr : ∀ env, eT.eval env = (ea.eval env).sshiftRight' (eb.eval env))
    (hsv_ev : ∀ env, (eb.eval env).toNat = sv.toNat) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "rw_ashr64"
        (Arg.var (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat), Arg.var w, Arg.var sv, ())
        fun p33 =>
          Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
            (Arg.var cfg.stPtr, Arg.var w, Arg.var p33.fst, ())
            fun r => Expr.ret (Arg.var r.fst, ())) m7 := by
  have ⟨hcva, hveq⟩ := unary_const_val_eq hBox.hInv hw64 ha ha_ok1 hga hfa
  let va := s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat
  refine wp_call_of_spec _ _ (hAshr (va, w, sv, ()) m7 _ X ?_)
  refine ⟨hw64, ?_⟩
  exact ret_c64_t hConst hBox hm (evAshr64 va w.toNat sv.toNat) (fun env => by
    rw [hashr env, hcva env]
    change _ = BitVec.ofNat w.toNat
      (evAshr64 (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat) w.toNat sv.toNat).toNat
    rw [hveq, evAshr64_eq hw64, ofNat64_of_ev_eq hw64, ← hsv_ev env]; rfl)

private theorem shl_var_const_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a : BitVec 32} {bw : Nat} {ea eT : BVExpr w.toNat} {eb : BVExpr bw}
    {sv : BitVec 64} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m7)
    (hw64 : w.toNat ≤ 64) (ha : a.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hsne : sv ≠ 0#64) (hlt : sv.toNat < w.toNat)
    (hshl : ∀ env, eT.eval env = ea.eval env <<< eb.eval env)
    (hsv_ev : ∀ env, (eb.eval env).toNat = sv.toNat) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
        (Arg.var cfg.stPtr, Arg.imm 2, Arg.var (w - BitVec.setWidth 32 sv), Arg.imm 0,
          Arg.var a, Arg.imm 0, ()) fun p32 =>
        Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
          (Arg.var cfg.stPtr, Arg.var (BitVec.setWidth 32 sv), Arg.imm 0, ()) fun p33 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
              args := (Arg.var p32.fst, Arg.imm 4294967295, ()) }
          fun p34 =>
            Expr.jnz (Arg.var p34.fst) (Expr.ret (Arg.imm 4294967295, ()))
              (Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                  args := (Arg.var p33.fst, Arg.imm 4294967295, ()) }
              fun p35 =>
                Expr.jnz (Arg.var p35.fst) (Expr.ret (Arg.imm 4294967295, ()))
                  (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                    (Arg.var cfg.stPtr, Arg.imm 17, Arg.var w, Arg.var p32.fst,
                      Arg.var p33.fst, Arg.imm 0, ()) fun p36 =>
                    Expr.call (as := [i32]) (bs := [i64]) "rw_mask64"
                      (Arg.var (BitVec.setWidth 32 sv), ()) fun p37 =>
                      Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
                        (Arg.var cfg.stPtr, Arg.var p36.fst, Arg.var w, Arg.var p37.fst,
                          Arg.imm 0, ())
                        fun r => Expr.ret (Arg.var r.fst, ())))) m7 := by
  have hpos : 0 < sv.toNat :=
    Nat.pos_of_ne_zero (fun hz => hsne (BitVec.eq_of_toNat_eq hz))
  let k32 : BitVec 32 := BitVec.setWidth 32 sv
  have hk_nat : k32.toNat = sv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hwk_nat : (w - k32).toNat = w.toNat - sv.toNat := by
    rw [BitVec.toNat_sub, hk_nat]; omega
  have ⟨hta, _, _⟩ := outDag_bv_info hBox.hInv ha hga
  have hwf_hi := nodeArgsOk_extract (inBs := cfg.inBs)
    (nc := s.nc) (w := (w - k32).toNat) (a := 0) ha hta
  have hdec_hi : decodeNode cfg.vars s.cwMap s.ndMap 2 (w - k32).toNat 0 a.toNat 0 =
      some (.bv (w - k32).toNat (.extract 0 (w - k32).toNat ea)) := by
    rw [decodeNode_2, hga]
  refine wp_call_of_spec _ _
    (hRaw (cfg.stPtr, 2#32, w - k32, 0#32, a, 0#32, ()) m7 _ X ?_)
  refine ⟨cfg, s, .bv (w - k32).toNat (.extract 0 (w - k32).toNat ea),
    R, rfl, hBox.hCfg, hBox.hInv, hm, hwf_hi, hdec_hi, ?_⟩
  intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
  refine wp_call_of_spec _ _ (hConst (cfg.stPtr, k32, 0#64, ()) m1a _ X ?_)
  refine ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1a, ?_⟩
  intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
    · ftactic =>
        exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
    · ftactic =>
        have hne_hi : hi ≠ rwErr := by assumption
        have hne_lo : lo ≠ rwErr := by assumption
        obtain ⟨hhi_lt1, hghi1⟩ := hres_hi hne_hi
        obtain ⟨_, hlo_lt2, elo, hglo, hevlo⟩ := hres_lo hne_lo
        have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
        have hghi2 : s2.ndMap.get? hi.toNat =
            some (.bv (w - k32).toNat (.extract 0 (w - k32).toNat ea)) := by
          rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
        have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
        have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
        have hsum : w.toNat = (w - k32).toNat + k32.toNat := by omega
        have hwf_app := nodeArgsOk_append (inBs := cfg.inBs)
          (nc := s2.nc) (w := w.toNat) hhi_lt2 hlo_lt2 ht_hi ht_lo
          (by rw [hw_hi, hw_lo]; omega)
        have hdec_app : decodeNode cfg.vars s2.cwMap s2.ndMap
            17 w.toNat hi.toNat lo.toNat 0 =
            some (.bv w.toNat (.append (.extract 0 (w - k32).toNat ea) elo hsum)) := by
          rw [decodeNode_17, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
        refine wp_call_of_spec _ _
          (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X ?_)
        refine ⟨cfg, s2, .bv w.toNat (.append (.extract 0 (w - k32).toNat ea) elo hsum),
          R, rfl, hBox.hCfg, hInv2, hm2a, hwf_app, hdec_app, ?_⟩
        intro idx s3 m3a hInv3 hExt3 hm3a hres_app
        refine wp_call_of_spec _ _ (hMask (k32, ()) m3a _ X ?_)
        dsimp only [rwMask64Spec]
        have happ_ev : ∀ env,
            (BVExpr.append (.extract 0 (w - k32).toNat ea) elo hsum).eval env =
              eT.eval env := fun env => by
          rw [hshl env, rw_shl_const_append hpos hlt (ea.eval env) (eb.eval env) (hsv_ev env)]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [bv_eval_append_getLsbD_3a, bv_cast_getLsbD_3a (by omega),
            BitVec.getLsbD_append, hevlo env, hk_nat]
          by_cases hjk : j < sv.toNat
          · simp [hjk]
          · simp only [hjk, ↓reduceIte, BVExpr.eval, BitVec.getLsbD_extractLsb', hwk_nat,
              show j - sv.toNat < w.toNat - sv.toNat by omega, decide_true, Bool.true_and]
        refine wp_call_of_spec _ _
          (hFin (cfg.stPtr, idx, w, mask64 k32.toNat, 0#64, ()) m3a _ X ?_)
        refine ⟨cfg, s3, R, rfl, hBox.hCfg, hInv3, hm3a, ?_, ?_⟩
        · intro hne_idx
          obtain ⟨hidx_lt, hgidx⟩ := hres_app hne_idx
          refine ⟨hidx_lt, .append (.extract 0 (w - k32).toNat ea) elo hsum, hgidx,
            fun env => ?_⟩
          apply kb_low_zeros_3a hw64
          intro j hjk
          rw [bv_eval_append_getLsbD_3a, ite_eq_left_of_eq_true _ _ (eq_true hjk),
            hevlo env]
          simp
        · intro res s4 m4a hInv4 hExt4 hm4a hres_fin
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hBox.hQ res s4 m4a hInv4
                (((hExt1.trans hExt2).trans hExt3).trans hExt4) hm4a ?_
              intro hner
              obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
              obtain ⟨_, hgi⟩ := hres_app hnei
              rw [hgi] at hg0; cases hg0
              exact ⟨hltr, er, hgr, fun env => by rw [hevr env, happ_ev env]⟩

private theorem ushr_var_const_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a : BitVec 32} {bw : Nat} {ea eT : BVExpr w.toNat} {eb : BVExpr bw}
    {sv : BitVec 64} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m7)
    (hw64 : w.toNat ≤ 64) (ha : a.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hsne : sv ≠ 0#64) (hlt : sv.toNat < w.toNat)
    (hushr : ∀ env, eT.eval env = ea.eval env >>> eb.eval env)
    (hsv_ev : ∀ env, (eb.eval env).toNat = sv.toNat) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
        (Arg.var cfg.stPtr, Arg.var (BitVec.setWidth 32 sv), Arg.imm 0, ()) fun p32 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.sub i32,
            args := (Arg.var w, Arg.var (BitVec.setWidth 32 sv), ()) }
        fun p33 =>
          Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
            (Arg.var cfg.stPtr, Arg.imm 2, Arg.var p33.fst,
              Arg.var (BitVec.setWidth 32 sv), Arg.var a, Arg.imm 0, ()) fun p34 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var p32.fst, Arg.imm 4294967295, ()) }
            fun p35 =>
              Expr.jnz (Arg.var p35.fst) (Expr.ret (Arg.imm 4294967295, ()))
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                    args := (Arg.var p34.fst, Arg.imm 4294967295, ()) }
                fun p36 =>
                  Expr.jnz (Arg.var p36.fst) (Expr.ret (Arg.imm 4294967295, ()))
                    (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                      "rw_emit_raw"
                      (Arg.var cfg.stPtr, Arg.imm 17, Arg.var w, Arg.var p32.fst,
                        Arg.var p34.fst, Arg.imm 0, ()) fun p37 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.sub i32,
                          args := (Arg.var w, Arg.var (BitVec.setWidth 32 sv), ()) }
                      fun p38 =>
                        Expr.call (as := [i32]) (bs := [i64]) "rw_mask64"
                          (Arg.var p38.fst, ()) fun p39 =>
                          Expr.let_
                            { sig := [i64], code := OpCode.not i64,
                              args := (Arg.var p39.fst, ()) }
                          fun p40 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var p40.fst, Arg.var (mask64 w.toNat), ()) }
                            fun p41 =>
                              Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32])
                                "rw_finish_bv"
                                (Arg.var cfg.stPtr, Arg.var p37.fst, Arg.var w,
                                  Arg.var p41.fst, Arg.imm 0, ())
                                fun r => Expr.ret (Arg.var r.fst, ())))) m7 := by
  have hpos : 0 < sv.toNat :=
    Nat.pos_of_ne_zero (fun hz => hsne (BitVec.eq_of_toNat_eq hz))
  let k32 : BitVec 32 := BitVec.setWidth 32 sv
  have hk_nat : k32.toNat = sv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hwk_nat : (w - k32).toNat = w.toNat - sv.toNat := by
    rw [BitVec.toNat_sub, hk_nat]; omega
  refine wp_call_of_spec _ _ (hConst (cfg.stPtr, k32, 0#64, ()) m7 _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
  intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
  have ha1 : a.toNat < s1.nn := Nat.lt_of_lt_of_le ha hExt1.nnLe
  have hga1 : s1.ndMap.get? a.toNat = some (.bv w.toNat ea) := by
    rw [(hExt1.ndEq a.toNat ha).2]; exact hga
  have ⟨hta1, _, _⟩ := outDag_bv_info hInv1 ha1 hga1
  have hwf_lo := nodeArgsOk_extract (inBs := cfg.inBs)
    (nc := s1.nc) (w := (w - k32).toNat) (a := k32.toNat) ha1 hta1
  have hdec_lo : decodeNode cfg.vars s1.cwMap s1.ndMap
      2 (w - k32).toNat k32.toNat a.toNat 0 =
      some (.bv (w - k32).toNat (.extract k32.toNat (w - k32).toNat ea)) := by
    rw [decodeNode_2, hga1]
  refine wp_call_of_spec _ _
    (hRaw (cfg.stPtr, 2#32, w - k32, k32, a, 0#32, ()) m1a _ X ?_)
  refine ⟨cfg, s1, .bv (w - k32).toNat (.extract k32.toNat (w - k32).toNat ea),
    R, rfl, hBox.hCfg, hInv1, hm1a, hwf_lo, hdec_lo, ?_⟩
  intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
    · ftactic =>
        exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
    · ftactic =>
        have hne_hi : hi ≠ rwErr := by assumption
        have hne_lo : lo ≠ rwErr := by assumption
        obtain ⟨_, hhi_lt1, ehi, hghi1, hevhi⟩ := hres_hi hne_hi
        obtain ⟨hlo_lt2, hglo⟩ := hres_lo hne_lo
        have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
        have hghi2 : s2.ndMap.get? hi.toNat = some (.bv k32.toNat ehi) := by
          rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
        have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
        have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
        have hsum : w.toNat = k32.toNat + (w - k32).toNat := by omega
        have hwf_app := nodeArgsOk_append (inBs := cfg.inBs)
          (nc := s2.nc) (w := w.toNat) hhi_lt2 hlo_lt2 ht_hi ht_lo
          (by rw [hw_hi, hw_lo]; omega)
        have hdec_app : decodeNode cfg.vars s2.cwMap s2.ndMap
            17 w.toNat hi.toNat lo.toNat 0 =
            some (.bv w.toNat
              (.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum)) := by
          rw [decodeNode_17, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
        refine wp_call_of_spec _ _
          (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X ?_)
        refine ⟨cfg, s2,
          .bv w.toNat (.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum),
          R, rfl, hBox.hCfg, hInv2, hm2a, hwf_app, hdec_app, ?_⟩
        intro idx s3 m3a hInv3 hExt3 hm3a hres_app
        refine wp_call_of_spec _ _ (hMask (w - k32, ()) m3a _ X ?_)
        dsimp only [rwMask64Spec]
        have happ_ev : ∀ env,
            (BVExpr.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum).eval env =
              eT.eval env := fun env => by
          rw [hushr env, rw_ushr_const_append hpos hlt (ea.eval env) (eb.eval env)
            (hsv_ev env)]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [bv_eval_append_getLsbD_3a, bv_cast_getLsbD_3a (by omega),
            BitVec.getLsbD_append, hevhi env, hwk_nat]
          by_cases hjk : j < w.toNat - sv.toNat
          · simp [hjk, BVExpr.eval, hk_nat]
          · simp [hjk]
        refine wp_call_of_spec _ _
          (hFin (cfg.stPtr, idx, w, ~~~(mask64 (w - k32).toNat) &&& mask64 w.toNat,
            0#64, ()) m3a _ X ?_)
        refine ⟨cfg, s3, R, rfl, hBox.hCfg, hInv3, hm3a, ?_, ?_⟩
        · intro hne_idx
          obtain ⟨hidx_lt, hgidx⟩ := hres_app hne_idx
          refine ⟨hidx_lt, .append ehi (.extract k32.toNat (w - k32).toNat ea) hsum,
            hgidx, fun env => ?_⟩
          apply kb_high_zeros_3a hw64
          intro j hjge _hjlt
          rw [bv_eval_append_getLsbD_3a,
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hevhi env]; simp
        · intro res s4 m4a hInv4 hExt4 hm4a hres_fin
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hBox.hQ res s4 m4a hInv4
                (((hExt1.trans hExt2).trans hExt3).trans hExt4) hm4a ?_
              intro hner
              obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
              obtain ⟨_, hgi⟩ := hres_app hnei
              rw [hgi] at hg0; cases hg0
              exact ⟨hltr, er, hgr, fun env => by rw [hevr env, happ_ev env]⟩

/-! ## 3. WP Proof for `rw_opt_shift_un` -/

set_option maxHeartbeats 800000 in
public theorem rw_opt_shift_un_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hRotl : Γ.Has "rw_rotl64" rwRotl64Spec)
    (hRotr : Γ.Has "rw_rotr64" rwRotr64Spec)
    (hAshr : Γ.Has "rw_ashr64" rwAshr64Spec)
    (hRev : Γ.Has "rw_rev64" rwRev64Spec)
    (hClz : Γ.Has "rw_clz64" rwClz64Spec)
    (hCpop : Γ.Has "rw_cpop64" rwCpop64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptShiftUnSpec xs m Q X → Func.wp Γ rw_opt_shift_un_body xs m Q X := by
  rintro ⟨stPtr, op, w, a, b, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea, eT, R, rfl, hCfg, hInv, hm, hop, ha, hga, hwf, hdec, hQ⟩
  unfold Func.wp rw_opt_shift_un_body
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBvTargetCtx cfg s w eT R Q := ⟨hCfg, hInv, hQ⟩
  have hMeta : s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a.toNat b.toNat 0 ∧
      decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
        some (.bv w.toNat eT) := ⟨hga, hwf, hdec⟩
  clear hCfg hInv hga hwf hdec hQ
  obtain ⟨_, hda0, hma0, _, _, hda2, hma2, _, _, hda8, hma8⟩ :=
    rw_idx_arith hndCapLt (by omega : a.toNat < cfg.ndCap)
  have ha_ok1 : a.toNat < s.ok1.length := by rw [hok1Len]; omega
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Join 0: after `if (op == BV_OP_REVERSE && nd[a*5] == BV_OP_REVERSE)`
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m0 => m0 = mem) ?_ ?_
      · intro _J0 _ m0 rfl
        -- Join 1: after `if ((op == ROTL || op == ROTR) && (w == 0 || b % w == 0))`
        refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m1 => m1 = m0) ?_ ?_
        · intro _J1 _ m1 rfl
          -- Join 2: after `if (op == ASHRC && b == 0)`
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m2 => m2 = m1) ?_ ?_
          · intro _J2 _ m2 rfl
            -- Join F: after `if (w <= 64)` -> fallback `rw_emit_raw`
            refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mF => mF = m2) ?_ ?_
            · intro _JF _ mF rfl
              exact ret_raw_t hRaw hBox hm hMeta.2.1 hMeta.2.2
            · intro JF hJF
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hw64 : w.toNat ≤ 64 := by bv_omega
                    refine wp_call_of_spec _ _ (hMask (w, ()) m2 _ X ?_)
                    dsimp only [rwMask64Spec]
                    let m := mask64 w.toNat
                    refine wp_call_of_spec _ _ (hIsC (cfg.stPtr, a, w, ()) m2 _ X ?_)
                    refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩
                    intro ac hac
                    -- Join 3: after `if (op <= CPOP && ac)`
                    refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m3 => m3 = m2) ?_ ?_
                    · intro _J3 _ m3 rfl
                      -- Join 4: `if (op == SHL || op == USHR || op == ASHR)`
                      refine wp_join_state (ts := []) (fun _ : Unit => ())
                        (fun _ m4 => m4 = m3) ?_ ?_
                      · intro _J4 _ m4 rfl
                        sym => fsteps_nogrp; ftactic => exact hJF () m4 rfl
                      · intro J4 hJ4
                        -- Short-circuit `op == SHL || op == USHR || op == ASHR`
                        refine wp_join_state (ts := []) (fun _ : Unit => ())
                          (fun _ mS => mS = m3 ∧ (opShl ≤ op.toNat ∧ op.toNat ≤ opAshr)) ?_ ?_
                        · intro _JS _ mS ⟨rfl, hsh_rng⟩
                          obtain ⟨hga, hwf, hdec⟩ := hMeta
                          obtain ⟨hb, bw, eb, hgb, hwb, hshl, hushr, hashr⟩ :=
                            decode_shift_eq hBox.hInv hga hsh_rng.1 hsh_rng.2 hwf hdec
                          clear hda0 hma0 hda2 hma2
                          obtain ⟨_, _, _, hdb1, hmb1, _, _, _, _, hdb8, hmb8⟩ :=
                            rw_idx_arith hndCapLt (by omega : b.toNat < cfg.ndCap)
                          have hb_ok1 : b.toNat < s.ok1.length := by rw [hok1Len]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              generalize hbw_eq :
                                s.outNd[((BitVec.setWidth 64 b * 5#64 + 1#64) * 4#64).toNat / 4]'(by
                                  rw [hdb1]; omega) = bw32
                              have hbw_nat : bw32.toNat = bw := by
                                rw [← hbw_eq, ← hwb, ndW_of_getElem (by omega)]; simp only [hdb1]
                              clear hbw_eq hdb1 hmb1
                              -- Join `bc = (bw <= 64) && rw_is_const(st, b, bw)`
                              refine wp_join_state (ts := [Ty.bool]) (fun bc : Bool => (bc, ()))
                                (fun bc m5 => m5 = mS ∧
                                  (bc = true → bw ≤ 64 ∧
                                    ((s.ok0.getD b.toNat 0#64 ||| s.ok1.getD b.toNat 0#64) &&&
                                      mask64 bw) = mask64 bw)) ?_ ?_
                              · intro _Jbc bc m5 ⟨rfl, hbc⟩
                                -- Join 5: after `if (ac && (ok1[a] & m) == 0)`
                                refine wp_join_state (ts := []) (fun _ : Unit => ())
                                  (fun _ m6 => m6 = m5) ?_ ?_
                                · intro _J5 _ m6 rfl
                                  -- Join 6: after `if (op == ASHR && ac && (ok1[a] & m) == m)`
                                  refine wp_join_state (ts := []) (fun _ : Unit => ())
                                    (fun _ m7 => m7 = m6) ?_ ?_
                                  · intro _J6 _ m7 rfl
                                    -- Join 7: `if (bc)`
                                    refine wp_join_state (ts := []) (fun _ : Unit => ())
                                      (fun _ m8 => m8 = m7) ?_ ?_
                                    · intro _J7 _ m8 rfl
                                      sym => fsteps_nogrp; ftactic => exact hJ4 () m8 rfl
                                    · intro J7 hJ7
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have htb : bc = true := by assumption
                                            obtain ⟨hbw64, hfb⟩ := hbc htb
                                            have hcvb := outDag_const_val hBox.hInv hb hbw64 hgb hfb
                                            refine wp_call_of_spec _ _ (hMask (bw32, ()) m7 _ X ?_)
                                            dsimp only [rwMask64Spec]
                                            rw [hbw_nat]
                                            let sv := s.ok1[b.toNat]'hb_ok1 &&& mask64 bw
                                            have hsv_ev :
                                                ∀ env, (eb.eval env).toNat = sv.toNat := by
                                              intro env; rw [hcvb env]
                                              simp only [sv, ok_getElem_eq_getD hb_ok1,
                                                BitVec.toNat_ofNat, toNat_and_mask64 hbw64,
                                                Nat.mod_mod]
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hz : sv = 0#64 := by assumption
                                                  have hsv0 : ∀ env, (eb.eval env).toNat = 0 :=
                                                    fun env => by rw [hsv_ev env, hz]; rfl
                                                  refine hBox.hQ a s m7 hBox.hInv
                                                    (OutDagExt.refl s) hm ?_
                                                  intro _; refine ⟨ha, ea, hga, fun env => ?_⟩
                                                  have hc3 : op.toNat = opShl ∨
                                                      op.toNat = opUshr ∨ op.toNat = opAshr := by
                                                    unfold opShl opUshr opAshr at *; omega
                                                  rcases hc3 with h | h | h
                                                  · rw [hshl h env,
                                                      bv_shiftLeft_zero _ _ (hsv0 env)]
                                                  · rw [hushr h env,
                                                      bv_shiftRight_zero _ _ (hsv0 env)]
                                                  · rw [hashr h env,
                                                      bv_sshiftRight'_zero _ _ (hsv0 env)]
                                              · ftactic =>
                                                  have hop19 : op.toNat = opShl := by
                                                    rw [‹op = 19#32›]; rfl
                                                  exact shl_const_const_wp hConst hBox hm hw64
                                                    ha ha_ok1 hga (hac ‹ac = true›).2
                                                    (hshl hop19) hsv_ev
                                              · ftactic =>
                                                  have hop20 : op.toNat = opUshr := by
                                                    rw [‹op = 20#32›]; rfl
                                                  exact ushr_const_const_wp hConst hBox hm hw64
                                                    ha ha_ok1 hga (hac ‹ac = true›).2
                                                    (hushr hop20) hsv_ev
                                              · ftactic =>
                                                  have hop21 : op.toNat = opAshr := by
                                                    have h1 : op ≠ 19#32 := by assumption
                                                    have h2 : op ≠ 20#32 := by assumption
                                                    unfold opShl opAshr at hsh_rng
                                                    have : op.toNat ≠ 19 :=
                                                      fun h => h1 (BitVec.eq_of_toNat_eq h)
                                                    have : op.toNat ≠ 20 :=
                                                      fun h => h2 (BitVec.eq_of_toNat_eq h)
                                                    unfold opAshr; omega
                                                  exact ashr_const_const_wp hAshr hConst hBox hm
                                                    hw64 ha ha_ok1 hga (hac ‹ac = true›).2
                                                    (hashr hop21) hsv_ev
                                              · ftactic =>
                                                  have hop19 : op.toNat = opShl := by
                                                    rw [‹op = 19#32›]; rfl
                                                  have hge : w.toNat ≤ sv.toNat := by
                                                    have h : w.toNat % 2 ^ 64 ≤ sv.toNat :=
                                                      by assumption
                                                    omega
                                                  exact ret_c64_t hConst hBox hm 0#64
                                                    (fun env => by
                                                      rw [hshl hop19 env]
                                                      exact bv_shiftLeft_ge _ _
                                                        (by rw [hsv_ev env]; exact hge))
                                              · ftactic =>
                                                  have hop19 : op.toNat = opShl := by
                                                    rw [‹op = 19#32›]; rfl
                                                  have hlt : sv.toNat < w.toNat := by
                                                    have h : ¬ w.toNat % 2 ^ 64 ≤ sv.toNat :=
                                                      by assumption
                                                    omega
                                                  exact shl_var_const_wp hMask hRaw hConst hFin
                                                    hBox hm hw64 ha hga ‹sv ≠ 0#64› hlt
                                                    (hshl hop19) hsv_ev
                                              · ftactic =>
                                                  have hop20 : op.toNat = opUshr := by
                                                    rw [‹op = 20#32›]; rfl
                                                  have hge : w.toNat ≤ sv.toNat := by
                                                    have h : w.toNat % 2 ^ 64 ≤ sv.toNat :=
                                                      by assumption
                                                    omega
                                                  exact ret_c64_t hConst hBox hm 0#64
                                                    (fun env => by
                                                      rw [hushr hop20 env]
                                                      exact bv_shiftRight_ge _ _
                                                        (by rw [hsv_ev env]; exact hge))
                                              · ftactic =>
                                                  have hop20 : op.toNat = opUshr := by
                                                    rw [‹op = 20#32›]; rfl
                                                  have hlt : sv.toNat < w.toNat := by
                                                    have h : ¬ w.toNat % 2 ^ 64 ≤ sv.toNat :=
                                                      by assumption
                                                    omega
                                                  exact ushr_var_const_wp hMask hRaw hConst hFin
                                                    hBox hm hw64 ha hga ‹sv ≠ 0#64› hlt
                                                    (hushr hop20) hsv_ev
                                              · ftactic => exact hJ7 () m7 rfl
                                        · ftactic => exact hJ7 () m7 rfl
                                  · intro J6 hJ6
                                    -- `if (op == ASHR && ac && (ok1[a] & m) == m)`
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hop21 : op.toNat = opAshr := by
                                            have htmp : op = 21#32 := by assumption
                                            rw [htmp]; rfl
                                          have hta : ac = true := by assumption
                                          have ⟨_, hfa⟩ := hac hta
                                          have hall : (s.ok1[a.toNat]'ha_ok1 &&& m) = m :=
                                            by assumption
                                          have hcva := outDag_const_val hBox.hInv ha hw64 hga hfa
                                          exact ret_c64_t hConst hBox hm m (fun env => by
                                            have hall' :
                                                s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat = m :=
                                              hall
                                            rw [hashr hop21 env, hcva env,
                                              ← ok_getElem_eq_getD ha_ok1, hall',
                                              ofNat_mask64_eq_allOnes hw64]
                                            exact bv_allOnes_sshiftRight' _)
                                      · ftactic => exact hJ6 () m6 rfl
                                      · ftactic => exact hJ6 () m6 rfl
                                      · ftactic => exact hJ6 () m6 rfl
                                · intro J5 hJ5
                                  -- `if (ac && (ok1[a] & m) == 0)`
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hta : ac = true := by assumption
                                        have ⟨_, hfa⟩ := hac hta
                                        have hz : (s.ok1[a.toNat]'ha_ok1 &&& m) = 0#64 :=
                                          by assumption
                                        have hcva := outDag_const_val hBox.hInv ha hw64 hga hfa
                                        exact ret_c64_t hConst hBox hm 0#64 (fun env => by
                                          have hva0 : ea.eval env = 0#w.toNat := by
                                            have hz' :
                                                s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat =
                                                  0#64 := hz
                                            rw [hcva env, ← ok_getElem_eq_getD ha_ok1, hz']
                                            rfl
                                          have hc3 : op.toNat = opShl ∨ op.toNat = opUshr ∨
                                              op.toNat = opAshr := by
                                            unfold opShl opUshr opAshr at *; omega
                                          rcases hc3 with h | h | h
                                          · rw [hshl h env, hva0]; exact bv_zero_shiftLeft _
                                          · rw [hushr h env, hva0]; exact bv_zero_shiftRight _
                                          · rw [hashr h env, hva0]; exact bv_zero_sshiftRight' _)
                                    · ftactic => exact hJ5 () m5 rfl
                                    · ftactic => exact hJ5 () m5 rfl
                              · intro Jbc hJbc
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hbw64 : bw ≤ 64 := by
                                        have : bw32.toNat ≤ 64 := by bv_omega
                                        omega
                                      refine wp_call_of_spec _ _
                                        (hIsC (cfg.stPtr, b, bw32, ()) mS _ X ?_)
                                      refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ?_⟩
                                      intro iscb hiscb
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have ht : iscb = true := by assumption
                                            refine ⟨rfl, fun _ => ?_⟩
                                            rw [← hbw_nat]
                                            exact hiscb ht
                                        · ftactic => exact ⟨rfl, fun h => by cases h⟩
                                  · ftactic => exact ⟨rfl, fun h => by cases h⟩
                        · intro JS hJS
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have h19 : op = 19#32 := by assumption
                                exact hJS () m3 ⟨rfl, by rw [h19]; decide, by rw [h19]; decide⟩
                            · ftactic =>
                                have h20 : op = 20#32 := by assumption
                                exact hJS () m3 ⟨rfl, by rw [h20]; decide, by rw [h20]; decide⟩
                            · ftactic =>
                                have h21 : op = 21#32 := by assumption
                                exact hJS () m3 ⟨rfl, by rw [h21]; decide, by rw [h21]; decide⟩
                            · ftactic => exact hJ4 () m3 rfl
                    · intro J3 hJ3
                      -- `if (op <= CPOP && ac)`
                      let va := s.ok1[a.toNat]'ha_ok1 &&& m
                      have hdecU := decode_bvUn_eq hMeta.1 hMeta.2.2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h11 : op.toNat = opRotL := by rw [‹op = 11#32›]; rfl
                            refine wp_call_of_spec _ _ (hRotl (va, w, b, ()) m2 _ X ⟨hw64, ?_⟩)
                            exact ret_c64_t hConst hBox hm (evRotl64 va w.toNat b.toNat)
                              (unary_const_op_ev (fun v => evRotl64 v w.toNat b.toNat) hBox.hInv
                                hw64 ha ha_ok1 hMeta.1 (hac ‹ac = true›).2 (hdecU.1 h11)
                                (fun x => evRotl64_eq hw64 x b.toNat))
                        · ftactic =>
                            have h12 : op.toNat = opRotR := by rw [‹op = 12#32›]; rfl
                            refine wp_call_of_spec _ _ (hRotr (va, w, b, ()) m2 _ X ⟨hw64, ?_⟩)
                            exact ret_c64_t hConst hBox hm (evRotr64 va w.toNat b.toNat)
                              (unary_const_op_ev (fun v => evRotr64 v w.toNat b.toNat) hBox.hInv
                                hw64 ha ha_ok1 hMeta.1 (hac ‹ac = true›).2 (hdecU.2.1 h12)
                                (fun x => evRotr64_eq hw64 x b.toNat))
                        · ftactic =>
                            have h13 : op.toNat = opAshrC := by rw [‹op = 13#32›]; rfl
                            have hb64 : (BitVec.setWidth 64 b).toNat = b.toNat := by
                              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                            refine wp_call_of_spec _ _
                              (hAshr (va, w, BitVec.setWidth 64 b, ()) m2 _ X ⟨hw64, ?_⟩)
                            rw [hb64]
                            exact ret_c64_t hConst hBox hm (evAshr64 va w.toNat b.toNat)
                              (unary_const_op_ev (fun v => evAshr64 v w.toNat b.toNat) hBox.hInv
                                hw64 ha ha_ok1 hMeta.1 (hac ‹ac = true›).2 (hdecU.2.2.1 h13)
                                (fun x => evAshr64_eq hw64 x b.toNat))
                        · ftactic =>
                            have h14 : op.toNat = opReverse := by rw [‹op = 14#32›]; rfl
                            refine wp_call_of_spec _ _ (hRev (va, w, ()) m2 _ X ⟨hw64, ?_⟩)
                            exact ret_c64_t hConst hBox hm (evRev64 va w.toNat)
                              (unary_const_op_ev (fun v => evRev64 v w.toNat) hBox.hInv
                                hw64 ha ha_ok1 hMeta.1 (hac ‹ac = true›).2 (hdecU.2.2.2.1 h14)
                                (fun x => evRev64_eq hw64 x))
                        · ftactic =>
                            have h15 : op.toNat = opClz := by rw [‹op = 15#32›]; rfl
                            refine wp_call_of_spec _ _ (hClz (va, w, ()) m2 _ X ⟨hw64, ?_⟩)
                            exact ret_c64_t hConst hBox hm (evClz64 va w.toNat)
                              (unary_const_op_ev (fun v => evClz64 v w.toNat) hBox.hInv
                                hw64 ha ha_ok1 hMeta.1 (hac ‹ac = true›).2
                                (hdecU.2.2.2.2.1 h15) (fun x => evClz64_eq hw64 x))
                        · ftactic =>
                            have h16 : op.toNat = opCpop := by rw [‹op = 16#32›]; rfl
                            refine wp_call_of_spec _ _ (hCpop (va, w, ()) m2 _ X ⟨hw64, ?_⟩)
                            exact ret_c64_t hConst hBox hm (evCpop64 va w.toNat)
                              (unary_const_op_ev (fun v => evCpop64 v w.toNat) hBox.hInv
                                hw64 ha ha_ok1 hMeta.1 (hac ‹ac = true›).2
                                (hdecU.2.2.2.2.2 h16) (fun x => evCpop64_eq hw64 x))
                        · ftactic => exact hJ3 () m2 rfl
                        · ftactic => exact hJ3 () m2 rfl
                        · ftactic => exact hJ3 () m2 rfl
                · ftactic => exact hJF () m2 rfl
          · intro J2 hJ2
            -- `if (op == ASHRC && b == 0) return a;`
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h13 : op.toNat = opAshrC := by
                    have htmp : op = 13#32 := by assumption
                    rw [htmp]; rfl
                  have hb0 : b.toNat = 0 := by
                    have htmp : b = 0#32 := by assumption
                    rw [htmp]; rfl
                  obtain ⟨hga, _, hdec⟩ := hMeta
                  have he := (decode_bvUn_eq hga hdec).2.2.1 h13
                  exact hBox.hQ a s m1 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                    ⟨ha, ea, hga, fun env => by
                      rw [he, hb0]; simp only [BVExpr.eval, BVUnOp.eval]
                      exact (rw_ashrc_zero _).symm⟩)
              · ftactic => exact hJ2 () m1 rfl
              · ftactic => exact hJ2 () m1 rfl
        · intro J1 hJ1
          -- `if ((op == ROTL || op == ROTR) && (w == 0 || b % w == 0)) return a;`
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ mR => mR = m0 ∧ (op.toNat = opRotL ∨ op.toNat = opRotR)) ?_ ?_
          · intro _JR _ mR ⟨rfl, hrot⟩
            have hret_a : (w.toNat = 0 ∨ b.toNat % w.toNat = 0) →
                Q (a, ()) mR := fun hmod => by
              obtain ⟨hga, _, hdec⟩ := hMeta
              have hU := decode_bvUn_eq hga hdec
              exact hBox.hQ a s mR hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨ha, ea, hga, fun env => by
                  rcases hrot with h | h
                  · rw [hU.1 h]; simp only [BVExpr.eval, BVUnOp.eval]
                    exact (bv_rotl_mod_zero _ hmod).symm
                  · rw [hU.2.1 h]; simp only [BVExpr.eval, BVUnOp.eval]
                    exact (bv_rotr_mod_zero _ hmod).symm⟩)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hw0 : w.toNat = 0 := by
                    have htmp : w = 0#32 := by assumption
                    rw [htmp]; rfl
                  exact .inl hw0
              · ftactic =>
                  have hm0 : b.toNat % w.toNat = 0 := by
                    have h : b % w = 0#32 := by assumption
                    have h2 := congrArg BitVec.toNat h
                    simpa [BitVec.toNat_umod] using h2
                  exact .inr hm0
              · ftactic => exact hJ1 () mR rfl
          · intro JR hJR
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h11 : op = 11#32 := by assumption
                  exact hJR () m0 ⟨rfl, .inl (by rw [h11]; rfl)⟩
              · ftactic =>
                  have h12 : op = 12#32 := by assumption
                  exact hJR () m0 ⟨rfl, .inr (by rw [h12]; rfl)⟩
              · ftactic => exact hJ1 () m0 rfl
      · intro J0 hJ0
        -- `if (op == REVERSE && nd[a*5] == REVERSE) return nd[a*5+2];`
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h14 : op.toNat = opReverse := by
                have htmp : op = 14#32 := by assumption
                rw [htmp]; rfl
              have ha0 : a.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * a.toNat := by omega
              have hrev_a : ndW s.outNd (5 * a.toNat) = opReverse := by
                rw [ndW_of_getElem (by omega)]
                exact congrArg BitVec.toNat (by simpa [ha0] using hc)
              obtain ⟨hga, _, hdec⟩ := hMeta
              have he := (decode_bvUn_eq hga hdec).2.2.2.1 h14
              obtain ⟨hx_lt, ex, hgx, hevx⟩ := outDag_inv_reverse hBox.hInv ha hga hrev_a
              have hx_nat :
                  (s.outNd[((BitVec.setWidth 64 a * 5#64 + 2#64) * 4#64).toNat / 4]'(by
                    rw [hda2]; omega)).toNat = ndW s.outNd (5 * a.toNat + 2) := by
                rw [ndW_of_getElem (by omega)]; simp only [hda2]
              refine hBox.hQ _ s mem hBox.hInv (OutDagExt.refl s) hm ?_
              intro _; rw [hx_nat]
              exact ⟨Nat.lt_trans hx_lt ha, ex, hgx, fun env => by
                rw [he]; simp only [BVExpr.eval, BVUnOp.eval, hevx env, rw_reverse_reverse]⟩
          · ftactic => exact hJ0 () mem rfl
          · ftactic => exact hJ0 () mem rfl

/-! ## 4. WP Proof for `rw_opt_slice` -/

private theorem decode_extract_eq {cfg : RwCfg} {s : RwState} {w a b : Nat}
    {eT : BVExpr w} (hInv : OutDagInv cfg s)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opExtract w a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opExtract w a b 0 = some (.bv w eT)) :
    b < s.nn ∧
    ∃ (bw : Nat) (eb : BVExpr bw),
      s.ndMap.get? b = some (.bv bw eb) ∧
      ndW s.outNd (5 * b + 1) = bw ∧
      ∀ env, BitVec.extractLsb' a w (eb.eval env) = eT.eval env := by
  have ⟨hb, htb⟩ := hwf.2.2.2.1 rfl
  obtain ⟨ndb, hndb, _, hbv, _⟩ := hInv.nodeDec b hb
  obtain ⟨eb, rfl, _⟩ := hbv htb
  have hwb := (outDag_bv_info hInv hb hndb).2.1
  rw [show opExtract = 2 from rfl, decodeNode_2, hndb] at hdec
  cases hdec
  exact ⟨hb, _, eb, hndb, hwb, fun _ => rfl⟩

private theorem decode_append_eq {cfg : RwCfg} {s : RwState} {w a b : Nat}
    {eT : BVExpr w} (hInv : OutDagInv cfg s)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opAppend w a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opAppend w a b 0 = some (.bv w eT)) :
    a < s.nn ∧ b < s.nn ∧
    ∃ (aw bw : Nat) (hsum : w = aw + bw) (ea : BVExpr aw) (eb : BVExpr bw),
      s.ndMap.get? a = some (.bv aw ea) ∧ s.ndMap.get? b = some (.bv bw eb) ∧
      ndW s.outNd (5 * a + 1) = aw ∧ ndW s.outNd (5 * b + 1) = bw ∧
      ∀ env, hsum ▸ (ea.eval env ++ eb.eval env) = eT.eval env := by
  have ⟨ha, hb, hta, htb, _⟩ := hwf.2.2.2.2.2.2.1 rfl
  obtain ⟨nda, hnda, _, hbva, _⟩ := hInv.nodeDec a ha
  obtain ⟨ndb, hndb, _, hbvb, _⟩ := hInv.nodeDec b hb
  obtain ⟨ea, rfl, _⟩ := hbva hta
  obtain ⟨eb, rfl, _⟩ := hbvb htb
  have hwa := (outDag_bv_info hInv ha hnda).2.1
  have hwb := (outDag_bv_info hInv hb hndb).2.1
  rw [show opAppend = 17 from rfl, decodeNode_17, hnda, hndb] at hdec
  dsimp only at hdec
  split at hdec
  · rename_i hsum; cases hdec
    exact ⟨ha, hb, _, _, hsum, ea, eb, hnda, hndb, hwa, hwb, fun _ => rfl⟩
  · cases hdec

private theorem decode_replicate_eq {cfg : RwCfg} {s : RwState} {w a b : Nat}
    {eT : BVExpr w} (hInv : OutDagInv cfg s)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opReplicate w a b 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opReplicate w a b 0 = some (.bv w eT)) :
    a < s.nn ∧
    ∃ (aw : Nat) (hmul : w = aw * b) (ea : BVExpr aw),
      s.ndMap.get? a = some (.bv aw ea) ∧
      ∀ env, (BVExpr.replicate b ea hmul).eval env = eT.eval env := by
  have ⟨ha, hta, _⟩ := hwf.2.2.2.2.2.2.2.1 rfl
  obtain ⟨nda, hnda, _, hbva, _⟩ := hInv.nodeDec a ha
  obtain ⟨ea, rfl, _⟩ := hbva hta
  rw [show opReplicate = 18 from rfl, decodeNode_18, hnda] at hdec
  dsimp only at hdec
  split at hdec
  · rename_i hmul; cases hdec
    exact ⟨ha, _, hmul, ea, hnda, fun _ => rfl⟩
  · cases hdec

private theorem ndW_idx1_eq_of_eq_3a {s : RwState} {cap : Nat}
    (hCap : cap < 0x0FFFFFFF) (x c : BitVec 32) (hx : x.toNat < cap)
    (hLen : s.outNd.length = 5 * cap)
    {hbi : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 1) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4 < s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 1) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi = c) :
    ndW s.outNd (5 * x.toNat + 1) = c.toNat := by
  have h1 : (x.toNat % 18446744073709551616 * 5 + 1) * 4 %
      18446744073709551616 / 4 = 5 * x.toNat + 1 := by omega
  rw [ndW_of_getElem (by omega)]
  exact congrArg BitVec.toNat (by simpa [h1] using h)

private theorem slice_emit_finish_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w x y : BitVec 32} {eNode eT : BVExpr w.toNat} {k0 k1 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m)
    (opImm : BitVec 32)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opImm.toNat w.toNat x.toNat y.toNat 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opImm.toNat w.toNat x.toNat y.toNat 0 =
      some (.bv w.toNat eNode))
    (hev : ∀ env, eNode.eval env = eT.eval env)
    (hkb : ∀ env, KnownBitsSound w.toNat k0 k1 (eT.eval env)) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
        (Arg.var cfg.stPtr, Arg.imm opImm, Arg.var w, Arg.var x, Arg.var y, Arg.imm 0, ())
        fun idx =>
          Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
            (Arg.var cfg.stPtr, Arg.var idx.fst, Arg.var w, Arg.var k0, Arg.var k1, ())
            fun r => Expr.ret (Arg.var r.fst, ())) m := by
  refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, opImm, w, x, y, 0#32, ()) m _ X ?_)
  refine ⟨cfg, s, .bv w.toNat eNode, R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
  intro idx s1 m1a hInv1 hExt1 hm1a hres_raw
  refine wp_call_of_spec _ _ (hFin (cfg.stPtr, idx, w, k0, k1, ()) m1a _ X ?_)
  refine ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1a, ?_, ?_⟩
  · intro hnei
    obtain ⟨hlt, hg⟩ := hres_raw hnei
    exact ⟨hlt, eNode, hg, fun env => by rw [hev env]; exact hkb env⟩
  · intro res s2 m2a hInv2 hExt2 hm2a hres_fin
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hBox.hQ res s2 m2a hInv2 (hExt1.trans hExt2) hm2a ?_
        intro hner
        obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
        obtain ⟨_, hgi⟩ := hres_raw hnei
        rw [hgi] at hg0; cases hg0
        exact ⟨hltr, er, hgr, fun env => by rw [hevr env, hev env]⟩

private theorem slice_extract_tail_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a2 b2 bw2 : BitVec 32} {eb2 : BVExpr bw2.toNat} {eT : BVExpr w.toNat}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m4)
    (hb2 : b2.toNat < s.nn) (hgb2 : s.ndMap.get? b2.toNat = some (.bv bw2.toNat eb2))
    (hev2 : ∀ env, BitVec.extractLsb' a2.toNat w.toNat (eb2.eval env) = eT.eval env) :
    wp Γ Q X
      (Expr.group
        (fun _Js => Blocks.cons (ts := [i64, i64]) (fun p20 =>
          Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
            (Arg.var cfg.stPtr, Arg.imm 2, Arg.var w, Arg.var a2, Arg.var b2, Arg.imm 0, ())
            fun p21 =>
          Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
            (Arg.var cfg.stPtr, Arg.var p21.fst, Arg.var w,
              Arg.var p20.fst, Arg.var p20.snd.fst, ())
            fun r => Expr.ret (Arg.var r.fst, ())) Blocks.nil)
        (fun JE5 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool (by decide),
                      args := (Arg.var w, Arg.imm 64, ()) } fun p20 =>
          Expr.jnz (Arg.var p20.fst)
            (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool (by decide),
                         args := (Arg.var bw2, Arg.imm 64, ()) } fun p21 =>
            Expr.jnz (Arg.var p21.fst)
              (Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (Arg.var w, ()) fun p22 =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                          args := (Arg.var a2, Arg.var bw2, ()) } fun p23 =>
              Expr.jnz (Arg.var p23.fst)
                (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                  (Arg.var cfg.stPtr, Arg.var w, Arg.imm 0, ())
                  fun r => Expr.ret (Arg.var r.fst, ()))
                (Expr.group
                  (fun _Js1 => Blocks.cons (ts := [i64]) (fun p24 =>
                    Expr.group
                      (fun _Js2 => Blocks.cons (ts := [i64]) (fun p25 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.sub i32,
                                    args := (Arg.var bw2, Arg.var a2, ()) } fun p26 =>
                        Expr.group
                          (fun _Js3 => Blocks.cons (ts := [i64, i64]) (fun p27 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var p27.fst, Arg.var p22.fst, ()) } fun p28 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var p27.snd.fst, Arg.var p22.fst, ()) } fun p29 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.or i64,
                                args := (Arg.var p28.fst, Arg.var p29.fst, ()) } fun p30 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var p30.fst, Arg.var p22.fst, ()) } fun p31 =>
                            Expr.let_
                              { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                args := (Arg.var p31.fst, Arg.var p22.fst, ()) } fun p32 =>
                            Expr.jnz (Arg.var p32.fst)
                              (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                                (Arg.var cfg.stPtr, Arg.var w, Arg.var p29.fst, ())
                                fun r => Expr.ret (Arg.var r.fst, ()))
                              (Expr.jump JE5.fst (Arg.var p28.fst, Arg.var p29.fst, ())))
                            Blocks.nil)
                          (fun Jav =>
                            Expr.let_
                              { sig := [i32, i32],
                                code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                                args := (Arg.var p26.fst, Arg.var w, ()) } fun q =>
                            Expr.jnz (Arg.var q.fst)
                              (Expr.call (as := [i32]) (bs := [i64]) "rw_mask64"
                                (Arg.var p26.fst, ()) fun am =>
                              Expr.let_ { sig := [i64], code := OpCode.not i64,
                                          args := (Arg.var am.fst, ()) } fun nam =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.or i64,
                                  args := (Arg.var p24.fst, Arg.var nam.fst, ()) } fun n0 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.and i64,
                                  args := (Arg.var p25.fst, Arg.var am.fst, ()) } fun n1 =>
                              Expr.jump Jav.fst (Arg.var n0.fst, Arg.var n1.fst, ()))
                              (Expr.jump Jav.fst (Arg.var p24.fst, Arg.var p25.fst, ()))))
                        Blocks.nil)
                      (fun Jbo =>
                        Expr.let_
                          { sig := [i32, i32],
                            code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                            args := (Arg.var a2, Arg.imm 64, ()) } fun q =>
                        Expr.jnz (Arg.var q.fst)
                          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                       args := (Arg.var b2, ()) } fun qb0 =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var qb0.fst, Arg.imm 8, ()) } fun qb1 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var cfg.ok1Ptr, Arg.var qb1.fst, ()) } fun qb2 =>
                          Expr.load i64 (Arg.var qb2.fst) fun ld =>
                          Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var a2, ()) } fun qa =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                                      args := (Arg.var ld, Arg.var qa.fst, ()) } fun qs =>
                          Expr.jump Jbo.fst (Arg.var qs.fst, ()))
                          (Expr.jump Jbo.fst (Arg.imm 0, ()))))
                    Blocks.nil)
                  (fun Jbz =>
                    Expr.let_
                      { sig := [i32, i32],
                        code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                        args := (Arg.var a2, Arg.imm 64, ()) } fun q =>
                    Expr.jnz (Arg.var q.fst)
                      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                   args := (Arg.var b2, ()) } fun qb0 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var qb0.fst, Arg.imm 8, ()) } fun qb1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var cfg.ok0Ptr, Arg.var qb1.fst, ()) } fun qb2 =>
                      Expr.load i64 (Arg.var qb2.fst) fun ld =>
                      Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var a2, ()) } fun qa =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                                  args := (Arg.var ld, Arg.var qa.fst, ()) } fun qs =>
                      Expr.jump Jbz.fst (Arg.var qs.fst, ()))
                      (Expr.jump Jbz.fst (Arg.imm 0, ())))))
              (Expr.jump JE5.fst (Arg.imm 0, Arg.imm 0, ())))
            (Expr.jump JE5.fst (Arg.imm 0, Arg.imm 0, ())))) m4 := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hok0Len := hBox.hInv.ok0Len; have hok1Len := hBox.hInv.ok1Len
  obtain ⟨_, _, _, _, _, _, _, _, _, hdb28, hmb28⟩ :=
    rw_idx_arith hndCapLt (by omega : b2.toNat < cfg.ndCap)
  have hb2_ok0 : b2.toNat < s.ok0.length := by rw [hok0Len]; omega
  have hb2_ok1 : b2.toNat < s.ok1.length := by rw [hok1Len]; omega
  unfold RwMem rwStWords at hm
  refine wp_join_state (ts := [i64, i64])
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p m5 => m5 = m4 ∧
      ∀ env, KnownBitsSound w.toNat p.1 p.2 (eT.eval env)) ?_ ?_
  · intro _JE5 ⟨k0, k1⟩ m5 ⟨rfl, hkb⟩
    dsimp only at hkb ⊢
    have ⟨htb2, _, _⟩ := outDag_bv_info hBox.hInv hb2 hgb2
    have hwf_ex := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s.nc)
      (w := w.toNat) (a := a2.toNat) hb2 htb2
    have hdec_ex : decodeNode cfg.vars s.cwMap s.ndMap 2 w.toNat a2.toNat b2.toNat 0 =
        some (.bv w.toNat (.extract a2.toNat w.toNat eb2)) := by
      rw [decodeNode_2, hgb2]
    exact slice_emit_finish_wp hRaw hFin hBox hm 2 hwf_ex hdec_ex hev2 hkb
  · intro JE5 hJE5
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hw64 : w.toNat ≤ 64 := by bv_omega
          have hbw64 : bw2.toNat ≤ 64 := by bv_omega
          refine wp_call_of_spec _ _ (hMask (w, ()) m4 _ X ?_)
          dsimp only [rwMask64Spec]
          let m := mask64 w.toNat
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hge : bw2.toNat ≤ a2.toNat := by bv_omega
                exact ret_c64_t hConst hBox hm 0#64 (fun env => by
                  rw [← hev2 env]; exact rw_extract_ge hge _)
            · ftactic =>
                have halt : a2.toNat < bw2.toNat := by bv_omega
                have ha64 : a2.toNat < 64 := by omega
                have ha64_eq : (BitVec.setWidth 64 a2).toNat = a2.toNat := by
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                have hav_nat : (bw2 - a2).toNat = bw2.toNat - a2.toNat := by
                  rw [BitVec.toNat_sub]; omega
                have ⟨_, _, hkbb2⟩ := outDag_bv_info hBox.hInv hb2 hgb2
                refine wp_join_state (ts := [i64]) (fun bz : BitVec 64 => (bz, ()))
                  (fun bz m6 => m6 = m4 ∧
                    bz = s.ok0.getD b2.toNat 0#64 >>> a2.toNat) ?_ ?_
                · intro _Jbz bz m6 ⟨rfl, hbz⟩
                  refine wp_join_state (ts := [i64]) (fun bo : BitVec 64 => (bo, ()))
                    (fun bo m7 => m7 = m6 ∧
                      bo = s.ok1.getD b2.toNat 0#64 >>> a2.toNat) ?_ ?_
                  · intro _Jbo bo m7 ⟨rfl, hbo⟩
                    refine wp_join_state (ts := [i64, i64])
                      (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
                      (fun p m8 => m8 = m7 ∧
                        ∀ env, KnownBitsSound w.toNat (p.1 &&& m) (p.2 &&& m)
                          (eT.eval env)) ?_ ?_
                    · intro _Jav ⟨bz1, bo1⟩ m8 ⟨rfl, hkb1⟩
                      dsimp only at hkb1 ⊢
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hfull : (((bz1 &&& m) ||| (bo1 &&& m)) &&& m) = m :=
                              by assumption
                            exact ret_c64_t hConst hBox hm (bo1 &&& m)
                              (fun env => kb_is_const hw64 (hkb1 env) hfull)
                        · ftactic =>
                            exact hJE5 (bz1 &&& m, bo1 &&& m) m8 ⟨rfl, hkb1⟩
                    · intro Jav hJav
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hav_lt : bw2.toNat - a2.toNat < w.toNat := by
                              have h : (bw2 - a2).toNat < w.toNat := by assumption
                              rw [hav_nat] at h; exact h
                            refine wp_call_of_spec _ _ (hMask (bw2 - a2, ()) m7 _ X ?_)
                            dsimp only [rwMask64Spec]
                            rw [hav_nat]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hJav (bz ||| ~~~mask64 (bw2.toNat - a2.toNat),
                                  bo &&& mask64 (bw2.toNat - a2.toNat)) m7
                                  ⟨rfl, fun env => ?_⟩
                                have hke :=
                                  kb_extract (len := w.toNat) (start := a2.toNat)
                                    hbw64 (hkbb2 env)
                                have hnotge : ¬ (a2.toNat ≥ bw2.toNat) := by omega
                                simp only [hnotge, ha64, hav_lt, ↓reduceIte] at hke
                                rw [← hev2 env, hbz, hbo]; exact hke
                        · ftactic =>
                            have hav_ge : ¬ (bw2.toNat - a2.toNat < w.toNat) := by
                              have h : ¬ (bw2 - a2).toNat < w.toNat := by assumption
                              rw [hav_nat] at h; exact h
                            refine hJav (bz, bo) m7 ⟨rfl, fun env => ?_⟩
                            have hke :=
                              kb_extract (len := w.toNat) (start := a2.toNat)
                                hbw64 (hkbb2 env)
                            have hnotge : ¬ (a2.toNat ≥ bw2.toNat) := by omega
                            simp only [hnotge, ha64, hav_ge, ↓reduceIte] at hke
                            rw [← hev2 env, hbz, hbo]; exact hke
                  · intro Jbo hJbo
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨rfl, ?_⟩
                        rw [ok_getElem_eq_getD hb2_ok1, ha64_eq,
                          Nat.mod_eq_of_lt (by omega)]
                · intro Jbz hJbz
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨rfl, ?_⟩
                      rw [ok_getElem_eq_getD hb2_ok0, ha64_eq,
                        Nat.mod_eq_of_lt (by omega)]
      · ftactic => exact hJE5 (0#64, 0#64) m4 ⟨rfl, fun _ => kb_top _ _⟩
      · ftactic => exact hJE5 (0#64, 0#64) m4 ⟨rfl, fun _ => kb_top _ _⟩

private theorem slice_extract_mul_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w bw2 mx my : BitVec 32} {emx emy eb2 : BVExpr bw2.toNat} {eT : BVExpr w.toNat}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hMul : Γ.Has "rw_opt_mul" rwOptMulSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m3)
    (hw_lt : w.toNat < bw2.toNat)
    (hmx_nn : mx.toNat < s.nn) (hmy_nn : my.toNat < s.nn)
    (hgmx : s.ndMap.get? mx.toNat = some (.bv bw2.toNat emx))
    (hgmy : s.ndMap.get? my.toNat = some (.bv bw2.toNat emy))
    (hev2 : ∀ env, BitVec.extractLsb' 0 w.toNat (eb2.eval env) = eT.eval env)
    (hevmul : ∀ env, eb2.eval env = emx.eval env * emy.eval env) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
        (Arg.var cfg.stPtr, Arg.imm 2, Arg.var w, Arg.imm 0, Arg.var mx, Arg.imm 0, ())
        fun p36 =>
          Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
            (Arg.var cfg.stPtr, Arg.imm 2, Arg.var w, Arg.imm 0, Arg.var my, Arg.imm 0, ())
            fun p37 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                  args := (Arg.var p36.fst, Arg.imm 4294967295, ()) }
              fun p38 =>
                Expr.jnz (Arg.var p38.fst) (Expr.ret (Arg.imm 4294967295, ()))
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                      args := (Arg.var p37.fst, Arg.imm 4294967295, ()) }
                  fun p39 =>
                    Expr.jnz (Arg.var p39.fst) (Expr.ret (Arg.imm 4294967295, ()))
                      (Expr.call (as := [i64, i32, i32, i32]) (bs := [i32]) "rw_opt_mul"
                        (Arg.var cfg.stPtr, Arg.var w, Arg.var p36.fst, Arg.var p37.fst, ())
                        fun r => Expr.ret (Arg.var r.fst, ())))) m3 := by
  have ⟨htmx, _, _⟩ := outDag_bv_info hBox.hInv hmx_nn hgmx
  have hwf_ex := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s.nc)
    (w := w.toNat) (a := 0) hmx_nn htmx
  have hdec_ex : decodeNode cfg.vars s.cwMap s.ndMap 2 w.toNat 0 mx.toNat 0 =
      some (.bv w.toNat (.extract 0 w.toNat emx)) := by
    rw [decodeNode_2, hgmx]
  refine wp_call_of_spec _ _
    (hRaw (cfg.stPtr, 2#32, w, 0#32, mx, 0#32, ()) m3 _ X ?_)
  refine ⟨cfg, s, .bv w.toNat (.extract 0 w.toNat emx), R,
    rfl, hBox.hCfg, hBox.hInv, hm, hwf_ex, hdec_ex, ?_⟩
  intro ex s1 m1a hInv1 hExt1 hm1a hres_ex
  have hmy1 : my.toNat < s1.nn := Nat.lt_of_lt_of_le hmy_nn hExt1.nnLe
  have hgmy1 : s1.ndMap.get? my.toNat = some (.bv bw2.toNat emy) := by
    rw [(hExt1.ndEq my.toNat hmy_nn).2]; exact hgmy
  have ⟨htmy1, _, _⟩ := outDag_bv_info hInv1 hmy1 hgmy1
  have hwf_ey := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s1.nc)
    (w := w.toNat) (a := 0) hmy1 htmy1
  have hdec_ey : decodeNode cfg.vars s1.cwMap s1.ndMap 2 w.toNat 0 my.toNat 0 =
      some (.bv w.toNat (.extract 0 w.toNat emy)) := by
    rw [decodeNode_2, hgmy1]
  refine wp_call_of_spec _ _
    (hRaw (cfg.stPtr, 2#32, w, 0#32, my, 0#32, ()) m1a _ X ?_)
  refine ⟨cfg, s1, .bv w.toNat (.extract 0 w.toNat emy), R,
    rfl, hBox.hCfg, hInv1, hm1a, hwf_ey, hdec_ey, ?_⟩
  intro ey s2 m2a hInv2 hExt2 hm2a hres_ey
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
    · ftactic =>
        exact hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a (fun h => (h rfl).elim)
    · ftactic =>
        have hne_ex : ex ≠ rwErr := by assumption
        have hne_ey : ey ≠ rwErr := by assumption
        obtain ⟨hex_lt1, hgex1⟩ := hres_ex hne_ex
        obtain ⟨hey_lt2, hgey2⟩ := hres_ey hne_ey
        have hex_lt2 : ex.toNat < s2.nn := Nat.lt_of_lt_of_le hex_lt1 hExt2.nnLe
        have hgex2 : s2.ndMap.get? ex.toNat =
            some (.bv w.toNat (.extract 0 w.toNat emx)) := by
          rw [(hExt2.ndEq ex.toNat hex_lt1).2]; exact hgex1
        refine wp_call_of_spec _ _ (hMul (cfg.stPtr, w, ex, ey, ()) m2a _ X ?_)
        refine ⟨cfg, s2, .extract 0 w.toNat emx, .extract 0 w.toNat emy,
          R, rfl, hBox.hCfg, hInv2, hm2a, hex_lt2, hey_lt2, hgex2, hgey2, ?_⟩
        intro res s3 m3a hInv3 hExt3 hm3a hres_mul
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hBox.hQ res s3 m3a hInv3 ((hExt1.trans hExt2).trans hExt3) hm3a ?_
            intro hner
            obtain ⟨hltr, er, hgr, hevr⟩ := hres_mul hner
            refine ⟨hltr, er, hgr, fun env => ?_⟩
            rw [hevr env, ← hev2 env, hevmul env]
            exact (rw_extract_mul_lo (by omega) _ _).symm

private theorem slice_append_tail_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a0 b0 aw32 bw32 : BitVec 32} {aw bw : Nat} {hsum : w.toNat = aw + bw}
    {ea : BVExpr aw} {eb : BVExpr bw} {eT : BVExpr w.toNat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (ha0 : a0.toNat < s.nn) (hb0 : b0.toNat < s.nn)
    (hga : s.ndMap.get? a0.toNat = some (.bv aw ea))
    (hgb : s.ndMap.get? b0.toNat = some (.bv bw eb))
    (haw_nat : aw32.toNat = aw) (hbw_nat : bw32.toNat = bw)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opAppend w.toNat a0.toNat b0.toNat 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opAppend w.toNat a0.toNat b0.toNat 0 =
      some (.bv w.toNat eT))
    (hevapp : ∀ env, hsum ▸ (ea.eval env ++ eb.eval env) = eT.eval env) :
    wp Γ Q X
      (Expr.group
        (fun _Js => Blocks.cons (ts := [i64, i64]) (fun p21 =>
          Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
            (Arg.var cfg.stPtr, Arg.imm 17, Arg.var w, Arg.var a0, Arg.var b0, Arg.imm 0, ())
            fun p22 =>
          Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
            (Arg.var cfg.stPtr, Arg.var p22.fst, Arg.var w,
              Arg.var p21.fst, Arg.var p21.snd.fst, ())
            fun r => Expr.ret (Arg.var r.fst, ())) Blocks.nil)
        (fun JA0 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool (by decide),
                      args := (Arg.var w, Arg.imm 64, ()) } fun p21 =>
          Expr.jnz (Arg.var p21.fst)
            (Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (Arg.var w, ()) fun p22 =>
            Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (Arg.var bw32, ()) fun p23 =>
            Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (Arg.var aw32, ()) fun p24 =>
            Expr.group
              (fun _Js1 => Blocks.cons (ts := [i64]) (fun p25 =>
                Expr.group
                  (fun _Js2 => Blocks.cons (ts := [i64]) (fun p26 =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var b0, ()) } fun p27 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p27.fst, Arg.imm 8, ()) } fun p28 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var cfg.ok0Ptr, Arg.var p28.fst, ()) } fun p29 =>
                    Expr.load i64 (Arg.var p29.fst) fun ldb0 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var ldb0, Arg.var p23.fst, ()) } fun p30 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                                args := (Arg.var p25.fst, Arg.var p30.fst, ()) } fun p31 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var p31.fst, Arg.var p22.fst, ()) } fun p32 =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (Arg.var b0, ()) } fun p33 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p33.fst, Arg.imm 8, ()) } fun p34 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var cfg.ok1Ptr, Arg.var p34.fst, ()) } fun p35 =>
                    Expr.load i64 (Arg.var p35.fst) fun ldb1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var ldb1, Arg.var p23.fst, ()) } fun p36 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                                args := (Arg.var p26.fst, Arg.var p36.fst, ()) } fun p37 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var p37.fst, Arg.var p22.fst, ()) } fun p38 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                                args := (Arg.var p32.fst, Arg.var p38.fst, ()) } fun p39 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                                args := (Arg.var p39.fst, Arg.var p22.fst, ()) } fun p40 =>
                    Expr.let_
                      { sig := [i64, i64],
                        code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                        args := (Arg.var p40.fst, Arg.var p22.fst, ()) } fun p41 =>
                    Expr.jnz (Arg.var p41.fst)
                      (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                        (Arg.var cfg.stPtr, Arg.var w, Arg.var p38.fst, ())
                        fun r => Expr.ret (Arg.var r.fst, ()))
                      (Expr.jump JA0.fst (Arg.var p32.fst, Arg.var p38.fst, ())))
                    Blocks.nil)
                  (fun Jho =>
                    Expr.let_
                      { sig := [i32, i32],
                        code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                        args := (Arg.var bw32, Arg.imm 64, ()) } fun p26 =>
                    Expr.jnz (Arg.var p26.fst)
                      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                   args := (Arg.var a0, ()) } fun qa0 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var qa0.fst, Arg.imm 8, ()) } fun qa1 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var cfg.ok1Ptr, Arg.var qa1.fst, ()) } fun qa2 =>
                      Expr.load i64 (Arg.var qa2.fst) fun ld4 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                                  args := (Arg.var ld4, Arg.var p24.fst, ()) } fun qm =>
                      Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var bw32, ()) } fun qbw =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                  args := (Arg.var qm.fst, Arg.var qbw.fst, ()) } fun qs =>
                      Expr.jump Jho.fst (Arg.var qs.fst, ()))
                      (Expr.jump Jho.fst (Arg.imm 0, ()))))
                Blocks.nil)
              (fun Jhz =>
                Expr.let_
                  { sig := [i32, i32],
                    code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var bw32, Arg.imm 64, ()) } fun p25 =>
                Expr.jnz (Arg.var p25.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                               args := (Arg.var a0, ()) } fun qa0 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var qa0.fst, Arg.imm 8, ()) } fun qa1 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var cfg.ok0Ptr, Arg.var qa1.fst, ()) } fun qa2 =>
                  Expr.load i64 (Arg.var qa2.fst) fun ld4 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                              args := (Arg.var ld4, Arg.var p24.fst, ()) } fun qm =>
                  Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var bw32, ()) } fun qbw =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                              args := (Arg.var qm.fst, Arg.var qbw.fst, ()) } fun qs =>
                  Expr.jump Jhz.fst (Arg.var qs.fst, ()))
                  (Expr.jump Jhz.fst (Arg.imm 0, ()))))
            (Expr.jump JA0.fst (Arg.imm 0, Arg.imm 0, ())))) mem := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hok0Len := hBox.hInv.ok0Len; have hok1Len := hBox.hInv.ok1Len
  obtain ⟨_, _, _, _, _, _, _, _, _, hda8, hma8⟩ :=
    rw_idx_arith hndCapLt (by omega : a0.toNat < cfg.ndCap)
  obtain ⟨_, _, _, _, _, _, _, _, _, hdb8, hmb8⟩ :=
    rw_idx_arith hndCapLt (by omega : b0.toNat < cfg.ndCap)
  have ha_ok0 : a0.toNat < s.ok0.length := by rw [hok0Len]; omega
  have ha_ok1 : a0.toNat < s.ok1.length := by rw [hok1Len]; omega
  have hb_ok0 : b0.toNat < s.ok0.length := by rw [hok0Len]; omega
  have hb_ok1 : b0.toNat < s.ok1.length := by rw [hok1Len]; omega
  unfold RwMem rwStWords at hm
  refine wp_join_state (ts := [i64, i64])
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p m1 => m1 = mem ∧
      ∀ env, KnownBitsSound w.toNat p.1 p.2 (eT.eval env)) ?_ ?_
  · intro _JA0 ⟨k0, k1⟩ m1 ⟨rfl, hkb⟩
    dsimp only at hkb ⊢
    exact slice_emit_finish_wp hRaw hFin hBox hm 17 hwf hdec (fun _ => rfl) hkb
  · intro JA0 hJA0
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hw64 : w.toNat ≤ 64 := by bv_omega
          refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
          dsimp only [rwMask64Spec]
          refine wp_call_of_spec _ _ (hMask (bw32, ()) mem _ X ?_)
          dsimp only [rwMask64Spec]
          refine wp_call_of_spec _ _ (hMask (aw32, ()) mem _ X ?_)
          dsimp only [rwMask64Spec]
          rw [haw_nat, hbw_nat]
          have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha0 hga
          have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb0 hgb
          have hbw64_eq : (BitVec.setWidth 64 bw32).toNat = bw := by
            rw [BitVec.toNat_setWidth, hbw_nat, Nat.mod_eq_of_lt (by omega)]
          refine wp_join_state (ts := [i64]) (fun hz : BitVec 64 => (hz, ()))
            (fun hz m2 => m2 = mem ∧
              hz = if bw < 64 then (s.ok0.getD a0.toNat 0#64 &&& mask64 aw) <<< bw
                   else 0#64) ?_ ?_
          · intro _Jhz hz m2 ⟨rfl, hhz⟩
            refine wp_join_state (ts := [i64]) (fun ho : BitVec 64 => (ho, ()))
              (fun ho m3 => m3 = m2 ∧
                ho = if bw < 64 then (s.ok1.getD a0.toNat 0#64 &&& mask64 aw) <<< bw
                     else 0#64) ?_ ?_
            · intro _Jho ho m3 ⟨rfl, hho⟩
              have hkb_app : ∀ env,
                  KnownBitsSound w.toNat
                    ((hz ||| (s.ok0[b0.toNat]'hb_ok0 &&& mask64 bw)) &&& mask64 w.toNat)
                    ((ho ||| (s.ok1[b0.toNat]'hb_ok1 &&& mask64 bw)) &&& mask64 w.toNat)
                    (eT.eval env) := fun env => by
                rw [← hevapp env, hhz, hho, ok_getElem_eq_getD hb_ok0,
                  ok_getElem_eq_getD hb_ok1]
                exact kb_append hsum (hkba env) (hkbb env)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hfull : ((((hz ||| (s.ok0[b0.toNat]'hb_ok0 &&& mask64 bw)) &&&
                        mask64 w.toNat) |||
                        ((ho ||| (s.ok1[b0.toNat]'hb_ok1 &&& mask64 bw)) &&&
                          mask64 w.toNat)) &&& mask64 w.toNat) = mask64 w.toNat :=
                      by assumption
                    exact ret_c64_t hConst hBox hm
                      ((ho ||| (s.ok1[b0.toNat]'hb_ok1 &&& mask64 bw)) &&&
                        mask64 w.toNat)
                      (fun env => kb_is_const hw64 (hkb_app env) hfull)
                · ftactic => exact hJA0 (_, _) m3 ⟨rfl, hkb_app⟩
            · intro Jho hJho
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hlt : bw < 64 := by rw [← hbw_nat]; bv_omega
                    refine ⟨rfl, ?_⟩
                    simp only [hlt, ↓reduceIte, ok_getElem_eq_getD ha_ok1]
                    rw [hbw64_eq, Nat.mod_eq_of_lt (by omega)]
                · ftactic =>
                    have hge : ¬ bw < 64 := by rw [← hbw_nat]; bv_omega
                    exact ⟨rfl, by simp [hge]⟩
          · intro Jhz hJhz
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : bw < 64 := by rw [← hbw_nat]; bv_omega
                  refine ⟨rfl, ?_⟩
                  simp only [hlt, ↓reduceIte, ok_getElem_eq_getD ha_ok0]
                  rw [hbw64_eq, Nat.mod_eq_of_lt (by omega)]
              · ftactic =>
                  have hge : ¬ bw < 64 := by rw [← hbw_nat]; bv_omega
                  exact ⟨rfl, by simp [hge]⟩
      · ftactic => exact hJA0 (0#64, 0#64) mem ⟨rfl, fun _ => kb_top _ _⟩

private theorem extract_append_ret_lo {cfg : RwCfg} {s : RwState}
    {w lo : BitVec 32} {bw1 hiw low : Nat} {hsum1 : bw1 = hiw + low}
    {ehi : BVExpr hiw} {elo : BVExpr low} {eb1 : BVExpr bw1} {eT : BVExpr w.toNat}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i32]}
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m2)
    (hlo_nn : lo.toNat < s.nn) (hglo : s.ndMap.get? lo.toNat = some (.bv low elo))
    (hlow_w : low = w.toNat)
    (hev1 : ∀ env, BitVec.extractLsb' 0 w.toNat (eb1.eval env) = eT.eval env)
    (hevapp : ∀ env, eb1.eval env = hsum1 ▸ (ehi.eval env ++ elo.eval env)) :
    Q (lo, ()) m2 := by
  obtain ⟨elo', hglo', helo'⟩ := bv_cast_map_eq hlow_w hglo
  exact hBox.hQ lo s m2 hBox.hInv (OutDagExt.refl s) hm
    (fun _ => ⟨hlo_nn, elo', hglo', fun env => by
      rw [helo' env, ← hev1 env, hevapp env, rw_extract_append_lo hsum1 (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb']; simp [hj]⟩)

private theorem extract_append_ret_hi {cfg : RwCfg} {s : RwState}
    {w a1 hi : BitVec 32} {bw1 hiw low : Nat} {hsum1 : bw1 = hiw + low}
    {ehi : BVExpr hiw} {elo : BVExpr low} {eb1 : BVExpr bw1} {eT : BVExpr w.toNat}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i32]}
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m2)
    (hhi_nn : hi.toNat < s.nn) (hghi : s.ndMap.get? hi.toNat = some (.bv hiw ehi))
    (hhiw_w : hiw = w.toNat) (hge : low ≤ a1.toNat) (hns0 : a1.toNat - low = 0)
    (hev1 : ∀ env, BitVec.extractLsb' a1.toNat w.toNat (eb1.eval env) = eT.eval env)
    (hevapp : ∀ env, eb1.eval env = hsum1 ▸ (ehi.eval env ++ elo.eval env)) :
    Q (hi, ()) m2 := by
  obtain ⟨ehi', hghi', hehi'⟩ := bv_cast_map_eq hhiw_w hghi
  exact hBox.hQ hi s m2 hBox.hInv (OutDagExt.refl s) hm
    (fun _ => ⟨hhi_nn, ehi', hghi', fun env => by
      rw [hehi' env, ← hev1 env, hevapp env, rw_extract_append_hi hsum1 hge, hns0]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb']; simp [hj]⟩)

private theorem slice_replicate_zero_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a0 b0 : BitVec 32} {eT : BVExpr w.toNat} {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i32]} {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opReplicate w.toNat a0.toNat b0.toNat 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opReplicate w.toNat a0.toNat b0.toNat 0 =
      some (.bv w.toNat eT))
    (hb0_0 : b0.toNat = 0) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
        (Arg.var cfg.stPtr, Arg.imm 0, Arg.imm 0, ())
        fun r => Expr.ret (Arg.var r.fst, ())) mem := by
  obtain ⟨_, _, hmul, _, _, _⟩ := decode_replicate_eq hBox.hInv hwf hdec
  have hw0 : w.toNat = (0#32).toNat := by rw [hmul, hb0_0, Nat.mul_zero]; rfl
  refine wp_call_of_spec _ _ (hConst (cfg.stPtr, 0#32, 0#64, ()) mem _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hBox.hQ res s' m' hInv' hExt' hm' ?_
      intro hne
      obtain ⟨_, hlt, e', hgr, _⟩ := hres hne
      have h0 : ∃ e0 : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e0) := by
        generalize w.toNat = wn at hw0 ⊢
        subst hw0; exact ⟨e', hgr⟩
      obtain ⟨e0, hgr0⟩ := h0
      refine ⟨hlt, e0, hgr0, fun _ => ?_⟩
      apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [hw0] at hj; simp at hj

private theorem slice_replicate_one_ret {cfg : RwCfg} {s : RwState}
    {w a0 b0 : BitVec 32} {eT : BVExpr w.toNat} {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i32]}
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opReplicate w.toNat a0.toNat b0.toNat 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opReplicate w.toNat a0.toNat b0.toNat 0 =
      some (.bv w.toNat eT))
    (hb0_1 : b0.toNat = 1) :
    Q (a0, ()) mem := by
  obtain ⟨ha0, aw, hmul, ea, hga, hevrep⟩ := decode_replicate_eq hBox.hInv hwf hdec
  have hwaw : w.toNat = aw := by rw [hmul, hb0_1, Nat.mul_one]
  subst hwaw
  exact hBox.hQ a0 s mem hBox.hInv (OutDagExt.refl s) hm (fun _ =>
    ⟨ha0, ea, hga, fun env => by
      rw [← hevrep env]
      have h1 : (BVExpr.replicate b0.toNat ea hmul).eval env =
          (BVExpr.replicate 1 ea (by omega)).eval env := by
        generalize hmul = hm1
        generalize b0.toNat = n at hm1 hb0_1 ⊢
        subst hb0_1; rfl
      rw [h1, bv_replicate_one]⟩)

private theorem slice_op_rep_of_ne {op : BitVec 32}
    (hop : op.toNat = opExtract ∨ op.toNat = opAppend ∨ op.toNat = opReplicate)
    (h1 : op ≠ 2#32) (h2 : op ≠ 17#32) : op.toNat = opReplicate := by
  rcases hop with h | h | h
  · exact absurd (BitVec.eq_of_toNat_eq h) h1
  · exact absurd (BitVec.eq_of_toNat_eq h) h2
  · exact h

set_option maxHeartbeats 800000 in
public theorem rw_opt_slice_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hMul : Γ.Has "rw_opt_mul" rwOptMulSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptSliceSpec xs m Q X → Func.wp Γ rw_opt_slice_body xs m Q X := by
  rintro ⟨stPtr, op, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, eT, R, rfl, hCfg, hInv, hm, hop, hwf, hdec, hQ⟩
  unfold Func.wp rw_opt_slice_body
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBvTargetCtx cfg s w eT R Q := ⟨hCfg, hInv, hQ⟩
  have hMeta : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a0.toNat b0.toNat 0 ∧
      decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a0.toNat b0.toNat 0 =
        some (.bv w.toNat eT) := ⟨hwf, hdec⟩
  clear hCfg hInv hwf hdec hQ
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- Branch 1: `op == BV_OP_EXTRACT`
        have hop2 : op.toNat = opExtract := by
          have htmp : op = 2#32 := by assumption
          rw [htmp]; rfl
        obtain ⟨hwf, hdec⟩ := hMeta
        rw [hop2] at hwf hdec
        obtain ⟨hb0, bw0, eb0, hgb0, hwb0, hev0⟩ := decode_extract_eq hBox.hInv hwf hdec
        obtain ⟨_, hdb0, hmb0, hdb1, hmb1, hdb2, hmb2, hdb3, hmb3, _, _⟩ :=
          rw_idx_arith hndCapLt (by omega : b0.toNat < cfg.ndCap)
        sym =>
          fsteps_nogrp
          ftactic =>
            generalize hbop0_eq : s.outNd[(BitVec.setWidth 64 b0 * 5#64 * 4#64).toNat / 4]'(by
              rw [hdb0]; omega) = bop0
            generalize hbw0_eq :
              s.outNd[((BitVec.setWidth 64 b0 * 5#64 + 1#64) * 4#64).toNat / 4]'(by
                rw [hdb1]; omega) = bw0_32
            have hbop0_nat : bop0.toNat = ndW s.outNd (5 * b0.toNat) := by
              rw [← hbop0_eq, ndW_of_getElem (by omega)]; simp only [hdb0]
            have hbw0_nat : bw0_32.toNat = bw0 := by
              rw [← hbw0_eq, ← hwb0, ndW_of_getElem (by omega)]; simp only [hdb1]
            clear hbop0_eq hbw0_eq hdb0 hmb0 hdb1 hmb1
            -- Join E0: after `if (a == 0 && w == bw) return b;`
            refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m0 => m0 = mem) ?_ ?_
            · intro _JE0 _ m0 rfl
              -- Join E1: after `if (a >= bw && w <= 64) return const 0;`
              refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m1 => m1 = m0) ?_ ?_
              · intro _JE1 _ m1 rfl
                -- Join E2: after `if (bop == EXTRACT && a + w <= bw) { ... }`
                let E2P :
                    BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 →
                      Mem 64 → Prop :=
                  fun p m2 => m2 = m1 ∧ p.2.1.toNat < s.nn ∧
                    p.2.2.1 = BitVec.setWidth 64 p.2.1 * 5#64 ∧
                    p.2.2.2.1.toNat = ndW s.outNd (5 * p.2.1.toNat) ∧
                    p.2.2.2.2.toNat = ndW s.outNd (5 * p.2.1.toNat + 1) ∧
                    ∃ (bw' : Nat) (eb : BVExpr bw'), bw' = p.2.2.2.2.toNat ∧
                      s.ndMap.get? p.2.1.toNat = some (.bv bw' eb) ∧
                      ∀ env, BitVec.extractLsb' p.1.toNat w.toNat (eb.eval env) = eT.eval env
                refine wp_join_state (ts := [i32, i32, i64, i32, i32])
                  (fun p : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 =>
                    (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, ())) E2P ?_ ?_
                · intro _JE2 ⟨a1, b1, bb1, bop1, bw1⟩ m2 hE2
                  obtain ⟨rfl, hb1, hbb1, hbop1, hbw1, bw1', eb1, hbw1', hgb1, hev1⟩ := hE2
                  dsimp only at hb1 hbb1 hbop1 hbw1 hbw1' hgb1 hev1 ⊢
                  subst hbb1; subst hbw1'
                  clear hdb2 hmb2 hdb3 hmb3
                  obtain ⟨_, _, _, _, _, hdb12, hmb12, hdb13, hmb13, _, _⟩ :=
                    rw_idx_arith hndCapLt (by omega : b1.toNat < cfg.ndCap)
                  -- Join E3: after `if (bop == APPEND) { ... }`
                  let E3P : BitVec 32 × BitVec 32 × BitVec 32 → Mem 64 → Prop :=
                    fun p m3 => m3 = m2 ∧ p.2.1.toNat < s.nn ∧
                      p.2.2.toNat = ndW s.outNd (5 * p.2.1.toNat + 1) ∧
                      ∃ (bw' : Nat) (eb : BVExpr bw'), bw' = p.2.2.toNat ∧
                        s.ndMap.get? p.2.1.toNat = some (.bv bw' eb) ∧
                        ∀ env, BitVec.extractLsb' p.1.toNat w.toNat (eb.eval env) = eT.eval env
                  refine wp_join_state (ts := [i32, i32, i32])
                    (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ())) E3P ?_ ?_
                  · intro _JE3 ⟨a2, b2, bw2⟩ m3 hE3
                    obtain ⟨rfl, hb2, hbw2, bw2', eb2, hbw2', hgb2, hev2⟩ := hE3
                    dsimp only at hb2 hbw2 hbw2' hgb2 hev2 ⊢
                    subst hbw2'
                    clear hdb12 hmb12 hdb13 hmb13
                    obtain ⟨_, hdb20, hmb20, _, _, hdb22, hmb22, hdb23, hmb23, hdb28, hmb28⟩ :=
                      rw_idx_arith hndCapLt (by omega : b2.toNat < cfg.ndCap)
                    have hb2_ok0 : b2.toNat < s.ok0.length := by rw [hok0Len]; omega
                    have hb2_ok1 : b2.toNat < s.ok1.length := by rw [hok1Len]; omega
                    -- Join E4: after `if (a == 0 && w < bw && nd[b*5] == MUL)`
                    refine wp_join_state (ts := []) (fun _ : Unit => ())
                      (fun _ m4 => m4 = m3) ?_ ?_
                    · intro _JE4 _ m4 rfl
                      exact slice_extract_tail_wp hMask hRaw hConst hFin hBox hm hb2 hgb2 hev2
                    · intro JE4 hJE4
                      -- `if (a == 0 && w < bw && nd[b*5] == MUL)`
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have ha2_0 : a2.toNat = 0 := by rw [‹a2 = 0#32›]; rfl
                            have hw_lt : w.toNat < bw2.toNat := by assumption
                            have hb0' :
                                b2.toNat * 5 * 4 % 18446744073709551616 / 4 = 5 * b2.toNat := by
                              omega
                            have hmul_b : ndW s.outNd (5 * b2.toNat) = opMul := by
                              rw [ndW_of_getElem (by omega)]
                              exact congrArg BitVec.toNat (by simpa [hb0'] using hc)
                            obtain ⟨hmx_lt, hmy_lt, emx, emy, hgmx, hgmy, _, _, _, _, hevmul⟩ :=
                              outDag_inv_bin hBox.hInv hb2 hgb2 hmul_b (by decide) (by decide)
                            generalize hmx_eq :
                              s.outNd[((BitVec.setWidth 64 b2 * 5#64 + 2#64) * 4#64).toNat /
                                4]'(by rw [hdb22]; omega) = mx
                            generalize hmy_eq :
                              s.outNd[((BitVec.setWidth 64 b2 * 5#64 + 3#64) * 4#64).toNat /
                                4]'(by rw [hdb23]; omega) = my
                            have hmx_nat : mx.toNat = ndW s.outNd (5 * b2.toNat + 2) := by
                              rw [← hmx_eq, ndW_of_getElem (by omega)]; simp only [hdb22]
                            have hmy_nat : my.toNat = ndW s.outNd (5 * b2.toNat + 3) := by
                              rw [← hmy_eq, ndW_of_getElem (by omega)]; simp only [hdb23]
                            rw [← hmx_nat] at hgmx; rw [← hmy_nat] at hgmy
                            rw [ha2_0] at hev2
                            exact slice_extract_mul_wp hRaw hMul hBox hm hw_lt
                              (by rw [hmx_nat]; omega) (by rw [hmy_nat]; omega)
                              hgmx hgmy hev2 (hevmul rfl)
                        · ftactic => exact hJE4 () m3 rfl
                        · ftactic => exact hJE4 () m3 rfl
                        · ftactic => exact hJE4 () m3 rfl
                  · intro JE3 hJE3
                    -- `if (bop == APPEND)`
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have happ_b : ndW s.outNd (5 * b1.toNat) = opAppend := by
                            rw [← hbop1, ‹bop1 = 17#32›]; rfl
                          obtain ⟨hhi_lt, hlo_lt, hsum1, ehi, elo, hghi, hglo, hevapp⟩ :=
                            outDag_inv_append hBox.hInv hb1 hgb1 happ_b
                          generalize hhi_eq :
                            s.outNd[((BitVec.setWidth 64 b1 * 5#64 + 2#64) * 4#64).toNat /
                              4]'(by rw [hdb12]; omega) = hi
                          generalize hlo_eq :
                            s.outNd[((BitVec.setWidth 64 b1 * 5#64 + 3#64) * 4#64).toNat /
                              4]'(by rw [hdb13]; omega) = lo
                          have hhi_nat : hi.toNat = ndW s.outNd (5 * b1.toNat + 2) := by
                            rw [← hhi_eq, ndW_of_getElem (by omega)]; simp only [hdb12]
                          have hlo_nat : lo.toNat = ndW s.outNd (5 * b1.toNat + 3) := by
                            rw [← hlo_eq, ndW_of_getElem (by omega)]; simp only [hdb13]
                          have hhi_nn : hi.toNat < s.nn := by rw [hhi_nat]; omega
                          have hlo_nn : lo.toNat < s.nn := by rw [hlo_nat]; omega
                          have hghi' : s.ndMap.get? hi.toNat = some (.bv _ ehi) := by rwa [hhi_nat]
                          have hglo' : s.ndMap.get? lo.toNat = some (.bv _ elo) := by rwa [hlo_nat]
                          clear hhi_eq hlo_eq hdb12 hmb12 hdb13 hmb13
                          obtain ⟨_, _, _, hdlo1, hmlo1, _, _, _, _, _, _⟩ :=
                            rw_idx_arith hndCapLt (by omega : lo.toNat < cfg.ndCap)
                          obtain ⟨_, _, _, hdhi1, hmhi1, _, _, _, _, _, _⟩ :=
                            rw_idx_arith hndCapLt (by omega : hi.toNat < cfg.ndCap)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              generalize hlow_eq' :
                                s.outNd[((BitVec.setWidth 64 lo * 5#64 + 1#64) * 4#64).toNat /
                                  4]'(by rw [hdlo1]; omega) = low32
                              have hlow_nat : low32.toNat = ndW s.outNd (5 * lo.toNat + 1) := by
                                rw [← hlow_eq', ndW_of_getElem (by omega)]; simp only [hdlo1]
                              clear hlow_eq' hdlo1 hmlo1
                              refine wp_join_state (ts := [i32, i32, i32])
                                (fun p : BitVec 32 × BitVec 32 × BitVec 32 =>
                                  (p.1, p.2.1, p.2.2, ())) E3P
                                (by intro _ p m' h; exact hJE3 p m' h) ?_
                              intro JE3' hJE3'
                              have hLoStep :
                                  a1.toNat + w.toNat ≤ ndW s.outNd (5 * lo.toNat + 1) →
                                    E3P (a1, lo, low32) m2 := fun hle =>
                                ⟨rfl, hlo_nn, hlow_nat, _, elo, by rw [hlow_nat, hlo_nat], hglo',
                                  fun env => by
                                    rw [← hev1 env, hevapp env,
                                      rw_extract_append_lo hsum1 (by rw [← hlo_nat]; exact hle)]⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have ha1_0 : a1.toNat = 0 := by rw [‹a1 = 0#32›]; rfl
                                    rw [ha1_0] at hev1
                                    exact extract_append_ret_lo (hsum1 := hsum1) hBox hm hlo_nn
                                      hglo' (by rw [← hlo_nat, ← hlow_nat, ‹w = low32›])
                                      hev1 hevapp
                                · ftactic =>
                                    have h : (a1.toNat + w.toNat) % 2 ^ 64 ≤
                                        low32.toNat % 2 ^ 64 := by assumption
                                    exact hJE3' (a1, lo, low32) m2 (hLoStep (by omega))
                                · ftactic =>
                                    have h : (a1.toNat + w.toNat) % 2 ^ 64 ≤
                                        low32.toNat % 2 ^ 64 := by assumption
                                    exact hJE3' (a1, lo, low32) m2 (hLoStep (by omega))
                                · ftactic =>
                                    refine wp_join_state (ts := [i32, i32, i32])
                                      (fun p : BitVec 32 × BitVec 32 × BitVec 32 =>
                                        (p.1, p.2.1, p.2.2, ())) E3P
                                      (by intro _ p m' h; exact hJE3' p m' h) ?_
                                    intro JE3'' hJE3''
                                    let hiw32 :=
                                      s.outNd[((BitVec.setWidth 64 hi * 5#64 + 1#64) *
                                        4#64).toNat / 4]'(by rw [hdhi1]; omega)
                                    have hhiw_nat :
                                        hiw32.toNat = ndW s.outNd (5 * hi.toNat + 1) := by
                                      rw [ndW_of_getElem (by omega)]; simp only [hiw32, hdhi1]
                                    have hHiStep :
                                        ndW s.outNd (5 * lo.toNat + 1) ≤ a1.toNat →
                                          E3P (a1 - low32, hi, hiw32) m2 := fun hge => by
                                      have hns_nat : (a1 - low32).toNat =
                                          a1.toNat - ndW s.outNd (5 * lo.toNat + 1) := by
                                        have := a1.isLt; have := low32.isLt
                                        rw [BitVec.toNat_sub]; omega
                                      have hge' :
                                          ndW s.outNd (5 * ndW s.outNd (5 * b1.toNat + 3) + 1) ≤
                                            a1.toNat := by
                                        rw [← hlo_nat]; exact hge
                                      exact ⟨rfl, hhi_nn, hhiw_nat, _, ehi,
                                        by rw [hhiw_nat, hhi_nat], hghi',
                                        fun env => by
                                          rw [← hev1 env, hevapp env,
                                            rw_extract_append_hi hsum1 hge']
                                          dsimp only; rw [hns_nat, hlo_nat]⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hge :
                                              ndW s.outNd (5 * lo.toNat + 1) ≤ a1.toNat := by
                                            have : low32.toNat ≤ a1.toNat := by bv_omega
                                            omega
                                          have hns0 :
                                              a1.toNat - ndW s.outNd (5 * lo.toNat + 1) = 0 := by
                                            have : a1 - low32 = 0#32 := by assumption
                                            have : a1.toNat = low32.toNat := by bv_omega
                                            omega
                                          have hhiw_w :
                                              ndW s.outNd (5 * hi.toNat + 1) = w.toNat :=
                                            ndW_idx1_eq_of_eq_3a hndCapLt hi w (by omega) hndLen
                                              (Eq.symm (by assumption))
                                          exact extract_append_ret_hi (hsum1 := hsum1) hBox hm
                                            hhi_nn hghi' (by rw [← hhi_nat, hhiw_w])
                                            (by rw [← hlo_nat]; exact hge)
                                            (by rw [← hlo_nat]; exact hns0) hev1 hevapp
                                      · ftactic =>
                                          have h : low32.toNat ≤ a1.toNat := by bv_omega
                                          exact hJE3'' (a1 - low32, hi, hiw32) m2
                                            (hHiStep (by omega))
                                      · ftactic =>
                                          have h : low32.toNat ≤ a1.toNat := by bv_omega
                                          exact hJE3'' (a1 - low32, hi, hiw32) m2
                                            (hHiStep (by omega))
                                      · ftactic =>
                                          exact hJE3'' (a1, b1, bw1) m2
                                            ⟨rfl, hb1, hbw1, _, eb1, rfl, hgb1, hev1⟩
                      · ftactic =>
                          exact hJE3 (a1, b1, bw1) m2 ⟨rfl, hb1, hbw1, _, eb1, rfl, hgb1, hev1⟩
                · intro JE2 hJE2
                  -- `if (bop == EXTRACT && a + w <= bw)`
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hex_b : ndW s.outNd (5 * b0.toNat) = opExtract := by
                          rw [← hbop0_nat, ‹bop0 = 2#32›]; rfl
                        have hle : a0.toNat + w.toNat ≤ bw0 := by
                          have h : (a0.toNat + w.toNat) % 2 ^ 64 ≤ bw0_32.toNat % 2 ^ 64 :=
                            by assumption
                          omega
                        obtain ⟨hnb_lt, enb, hgnb, hevex⟩ :=
                          outDag_inv_extract hBox.hInv hb0 hgb0 hex_b
                        generalize hst_eq :
                          s.outNd[((BitVec.setWidth 64 b0 * 5#64 + 2#64) * 4#64).toNat / 4]'(by
                            rw [hdb2]; omega) = st32
                        have hst_nat : st32.toNat = ndW s.outNd (5 * b0.toNat + 2) := by
                          rw [← hst_eq, ndW_of_getElem (by omega)]; simp only [hdb2]
                        clear hst_eq hdb2 hmb2
                        refine wp_join_state (ts := [i32, i32, i64, i32, i32])
                          (fun p : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 =>
                            (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, ())) E2P
                          (by intro _ p m' h; exact hJE2 p m' h) ?_
                        intro JE2' hJE2'
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hns_lt : a0.toNat + st32.toNat < 2 ^ 32 := by
                                have h : (a0.toNat + st32.toNat) % 2 ^ 64 < 4294967296 :=
                                  by assumption
                                omega
                              have hns_nat : (BitVec.setWidth 32
                                  (BitVec.setWidth 64 a0 + BitVec.setWidth 64 st32)).toNat =
                                  a0.toNat + st32.toNat := by
                                rw [BitVec.toNat_setWidth, BitVec.toNat_add,
                                  BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                                  Nat.mod_eq_of_lt (by omega : a0.toNat < 2 ^ 64),
                                  Nat.mod_eq_of_lt (by omega : st32.toNat < 2 ^ 64),
                                  Nat.mod_eq_of_lt (by omega : a0.toNat + st32.toNat < 2 ^ 64),
                                  Nat.mod_eq_of_lt hns_lt]
                              generalize hnb_eq :
                                s.outNd[((BitVec.setWidth 64 b0 * 5#64 + 3#64) * 4#64).toNat /
                                  4]'(by rw [hdb3]; omega) = nb
                              have hnb_nat : nb.toNat = ndW s.outNd (5 * b0.toNat + 3) := by
                                rw [← hnb_eq, ndW_of_getElem (by omega)]; simp only [hdb3]
                              have hnb_nn : nb.toNat < s.nn := by rw [hnb_nat]; omega
                              clear hnb_eq hdb3 hmb3
                              obtain ⟨_, hdnb0, hmnb0, hdnb1, hmnb1, _, _, _, _, _, _⟩ :=
                                rw_idx_arith hndCapLt (by omega : nb.toNat < cfg.ndCap)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hnb0_nat :
                                      (s.outNd[(BitVec.setWidth 64 nb * 5#64 * 4#64).toNat /
                                        4]'(by rw [hdnb0]; omega)).toNat =
                                        ndW s.outNd (5 * nb.toNat) := by
                                    rw [ndW_of_getElem (by omega)]; simp only [hdnb0]
                                  have hnb1_nat :
                                      (s.outNd[((BitVec.setWidth 64 nb * 5#64 + 1#64) *
                                        4#64).toNat / 4]'(by rw [hdnb1]; omega)).toNat =
                                        ndW s.outNd (5 * nb.toNat + 1) := by
                                    rw [ndW_of_getElem (by omega)]; simp only [hdnb1]
                                  have hgnb' : s.ndMap.get? nb.toNat = some (.bv _ enb) := by
                                    rwa [hnb_nat]
                                  exact hJE2'
                                    (BitVec.setWidth 32
                                      (BitVec.setWidth 64 a0 + BitVec.setWidth 64 st32),
                                      nb, BitVec.setWidth 64 nb * 5#64, _, _) m1
                                    ⟨rfl, hnb_nn, rfl, hnb0_nat, hnb1_nat, _, enb,
                                      by rw [hnb1_nat, hnb_nat], hgnb', fun env => by
                                        rw [← hev0 env, hevex env, hns_nat, hst_nat,
                                          rw_extract_extract hle]⟩
                          · ftactic =>
                              exact hJE2' (a0, b0, BitVec.setWidth 64 b0 * 5#64, bop0, bw0_32) m1
                                ⟨rfl, hb0, rfl, hbop0_nat, by rw [hbw0_nat, hwb0],
                                  bw0, eb0, hbw0_nat.symm, hgb0, hev0⟩
                    · ftactic =>
                        exact hJE2 (a0, b0, BitVec.setWidth 64 b0 * 5#64, bop0, bw0_32) m1
                          ⟨rfl, hb0, rfl, hbop0_nat, by rw [hbw0_nat, hwb0],
                            bw0, eb0, hbw0_nat.symm, hgb0, hev0⟩
                    · ftactic =>
                        exact hJE2 (a0, b0, BitVec.setWidth 64 b0 * 5#64, bop0, bw0_32) m1
                          ⟨rfl, hb0, rfl, hbop0_nat, by rw [hbw0_nat, hwb0],
                            bw0, eb0, hbw0_nat.symm, hgb0, hev0⟩
              · intro JE1 hJE1
                -- `if (a >= bw && w <= 64) return const 0;`
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hge : bw0 ≤ a0.toNat := by
                        have h : bw0_32.toNat ≤ a0.toNat := by bv_omega
                        omega
                      exact ret_c64_t hConst hBox hm 0#64 (fun env => by
                        rw [← hev0 env]; exact rw_extract_ge hge _)
                  · ftactic => exact hJE1 () m0 rfl
                  · ftactic => exact hJE1 () m0 rfl
            · intro JE0 hJE0
              -- `if (a == 0 && w == bw) return b;`
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have ha0_0 : a0.toNat = 0 := by
                      have htmp : a0 = 0#32 := by assumption
                      rw [htmp]; rfl
                    have hw_eq : w.toNat = bw0 := by
                      have : w = bw0_32 := by assumption
                      rw [this, hbw0_nat]
                    subst hw_eq
                    exact hBox.hQ b0 s mem hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                      ⟨hb0, eb0, hgb0, fun env => by
                        rw [← hev0 env, ha0_0, rw_extract_full]⟩)
                · ftactic => exact hJE0 () mem rfl
                · ftactic => exact hJE0 () mem rfl
    · ftactic =>
        -- Branch 2: `op == BV_OP_APPEND`
        have hop17 : op.toNat = opAppend := by
          have htmp : op = 17#32 := by assumption
          rw [htmp]; rfl
        obtain ⟨hwf, hdec⟩ := hMeta
        rw [hop17] at hwf hdec
        obtain ⟨ha0, hb0, aw, bw, hsum, ea, eb, hga, hgb, hwa, hwb, hevapp⟩ :=
          decode_append_eq hBox.hInv hwf hdec
        obtain ⟨_, _, _, hda1, hma1, _, _, _, _, hda8, hma8⟩ :=
          rw_idx_arith hndCapLt (by omega : a0.toNat < cfg.ndCap)
        obtain ⟨_, _, _, hdb1, hmb1, _, _, _, _, hdb8, hmb8⟩ :=
          rw_idx_arith hndCapLt (by omega : b0.toNat < cfg.ndCap)
        have ha_ok0 : a0.toNat < s.ok0.length := by rw [hok0Len]; omega
        have ha_ok1 : a0.toNat < s.ok1.length := by rw [hok1Len]; omega
        have hb_ok0 : b0.toNat < s.ok0.length := by rw [hok0Len]; omega
        have hb_ok1 : b0.toNat < s.ok1.length := by rw [hok1Len]; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have haw0 : aw = 0 := by
                rw [← hwa]
                exact ndW_idx1_eq_of_eq_3a hndCapLt a0 0#32 (by omega) hndLen (by assumption)
              have hwbw : w.toNat = bw := by omega
              subst hwbw
              exact hBox.hQ b0 s mem hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨hb0, eb, hgb, fun env => by
                  rw [← hevapp env]
                  apply BitVec.eq_of_getLsbD_eq; intro j hj
                  rw [bv_cast_getLsbD_3a (by omega), BitVec.getLsbD_append]; simp [hj]⟩)
          · ftactic =>
              have hbw0 : bw = 0 := by
                rw [← hwb]
                exact ndW_idx1_eq_of_eq_3a hndCapLt b0 0#32 (by omega) hndLen (by assumption)
              have hwaw : w.toNat = aw := by omega
              subst hwaw
              exact hBox.hQ a0 s mem hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨ha0, ea, hga, fun env => by
                  rw [← hevapp env]
                  apply BitVec.eq_of_getLsbD_eq; intro j hj
                  rw [bv_cast_getLsbD_3a (by omega), BitVec.getLsbD_append]; simp [hbw0]⟩)
          · ftactic =>
              generalize haw_eq :
                s.outNd[((BitVec.setWidth 64 a0 * 5#64 + 1#64) * 4#64).toNat / 4]'(by
                  rw [hda1]; omega) = aw32
              generalize hbw_eq :
                s.outNd[((BitVec.setWidth 64 b0 * 5#64 + 1#64) * 4#64).toNat / 4]'(by
                  rw [hdb1]; omega) = bw32
              have haw_nat : aw32.toNat = aw := by
                rw [← haw_eq, ← hwa, ndW_of_getElem (by omega)]; simp only [hda1]
              have hbw_nat : bw32.toNat = bw := by
                rw [← hbw_eq, ← hwb, ndW_of_getElem (by omega)]; simp only [hdb1]
              exact slice_append_tail_wp (hsum := hsum) hMask hRaw hConst hFin hBox hm
                ha0 hb0 hga hgb haw_nat hbw_nat hwf hdec hevapp
    · ftactic =>
        obtain ⟨hwf, hdec⟩ := hMeta
        rw [slice_op_rep_of_ne hop ‹op ≠ 2#32› ‹op ≠ 17#32›] at hwf hdec
        exact slice_replicate_zero_wp hConst hBox hm hwf hdec (by rw [‹b0 = 0#32›]; rfl)
    · ftactic =>
        obtain ⟨hwf, hdec⟩ := hMeta
        rw [slice_op_rep_of_ne hop ‹op ≠ 2#32› ‹op ≠ 17#32›] at hwf hdec
        exact slice_replicate_one_ret hBox hm hwf hdec (by rw [‹b0 = 1#32›]; rfl)
    · ftactic =>
        obtain ⟨hwf, hdec⟩ := hMeta
        rw [slice_op_rep_of_ne hop ‹op ≠ 2#32› ‹op ≠ 17#32›] at hwf hdec
        refine wp_call_of_spec _ _
          (hRaw (cfg.stPtr, 18#32, w, a0, b0, 0#32, ()) mem _ X ?_)
        refine ⟨cfg, s, .bv w.toNat eT, R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
        intro res s' m' hInv' hExt' hm' hres
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hBox.hQ res s' m' hInv' hExt' hm' ?_
            intro hne; obtain ⟨hlt, hgr⟩ := hres hne
            exact ⟨hlt, eT, hgr, fun _ => rfl⟩

end LeanQbe.T.Examples.Bitblast.Rewrite
