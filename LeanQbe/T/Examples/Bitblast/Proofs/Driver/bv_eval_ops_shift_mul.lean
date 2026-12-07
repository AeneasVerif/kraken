/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_ops_shift_mul
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotl
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashrc
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_reverse
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_clz
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_replicate
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_shl
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ushr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_mul
public import LeanQbe.T.Examples.Bitblast.Src.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Driver0Helpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverParsed
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsShiftMulSpecs
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `bv_eval_ops_shift_mul` (`Proofs.Driver.bv_eval_ops_shift_mul`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_eval_ops_shift_mul` (`BV_OP_ROTL`, `BV_OP_ROTR`,
`BV_OP_ASHRC`, `BV_OP_REVERSE`, `BV_OP_CLZ`, `BV_OP_REPLICATE`, `BV_OP_SHL`, `BV_OP_USHR`,
`BV_OP_ASHR`, `BV_OP_MUL`) against `bvEvalOpsShiftMulSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ## 1. Pure Reindexing & Semantic Closing Helpers -/

local macro "drv_step_so_loads" hok:ident hm:ident kTac:tactic : tactic => `(tactic| (
  obtain ⟨F_so_, hm_so_, hunf_so_⟩ := blast_so_only_focus ($hok).hdr_so $hm
  clear $hm
  sym =>
    fsteps
    tactic =>
      have $hm := hunf_so_ _ _ hm_so_
      clear F_so_ hm_so_ hunf_so_
      $kTac))

private theorem drv_read_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec) {p : BitVec 64} {progBytes : List UInt8}
    {idxNat : Nat} {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [i32] → Expr Val Cont rs}
    (hfit : p.toNat + progBytes.length < 2 ^ 64)
    (hidx : (vals args).2.1.toNat = idxNat ∧ 4 * ((vals args).2.1.toNat + 1) ≤ progBytes.length)
    (hm : m =*> bytes p progBytes)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32At progBytes idxNat), ())) m)
    (hp : (vals args).1 = p := by rfl) :
    wp Γ Q X (.call "bv_read_u32" args k) m := by
  subst hp; obtain ⟨R', hm'⟩ := hm; rw [← hidx.1] at hk
  exact wp_call_of_spec args k (hRead _ _ _ _ ⟨progBytes, R', hfit, hidx.2, hm', hk⟩)

private theorem drv_child_sm_ok {pin : Bool} {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {hdr : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {nodeIdx : BitVec 32} {a aw_n : Nat} {ea : BVExpr aw_n}
    (ha_lt : a < 4294967296) (ha_lt_ni : a < nodeIdx.toNat) (hoom0 : hdr.oom = 0#32)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hni_lt : nodeIdx.toNat < cfg.n_nodes) (hga : nodes.get? a = some (.bv aw_n ea)) :
    ∃ ha_so : (BitVec.ofNat 32 a).toNat < so.length,
      let off := so[(BitVec.ofNat 32 a).toNat]'ha_so
      off.toNat + aw_n ≤ hdr.lits_len.toNat ∧
      SliceLitsWf g lp off.toNat aw_n ∧
      ∀ assign : BVExpr.Assignment,
        SliceDenotes g (atomAssign progBytes assign) (litsSlice lp off.toNat aw_n)
          (ea.eval assign) := by
  obtain ⟨h0, _, h2, _, h4, _, h6⟩ :=
    drv_child_bv_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
  have ha_so : (BitVec.ofNat 32 a).toNat < so.length := by
    rwa [bv32_setWidth64_toNat] at h0
  have heq : so[(BitVec.ofNat 32 a).toNat]'ha_so =
      so[(BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat]'h0 := by
    rw [list_getD_eq_getElem _ 0#32, list_getD_eq_getElem _ 0#32, bv32_setWidth64_toNat]
  exact ⟨ha_so, heq ▸ h2, heq ▸ h4, heq ▸ h6⟩

private theorem dsm_getLsbD_rotl {w : Nat} (v : BitVec w) (n j : Nat) (hj : j < w) :
    (v.rotateLeft n).getLsbD j =
      v.getLsbD (if j < n % w then w - n % w + j else j - n % w) := by
  rw [BitVec.getLsbD_rotateLeft]; split <;> simp [hj]

private theorem dsm_getLsbD_rotr {w : Nat} (v : BitVec w) (n j : Nat) (hj : j < w) :
    (v.rotateRight n).getLsbD j =
      v.getLsbD (if j < w - n % w then n % w + j else j - (w - n % w)) := by
  rw [BitVec.getLsbD_rotateRight]; split <;> simp [hj]

private theorem dsm_getLsbD_ashrc {w : Nat} (v : BitVec w) (n j : Nat) (hj : j < w) :
    (v.sshiftRight n).getLsbD j =
      v.getLsbD (if n + j < w then n + j else w - 1) := by
  rw [BitVec.getLsbD_sshiftRight]
  simp only [show ¬(w ≤ j) by omega, decide_false, Bool.not_false, Bool.true_and]
  split <;> simp [BitVec.msb_eq_getLsbD_last]

private theorem dsm_getLsbD_reverse {w : Nat} (v : BitVec w) (j : Nat) (hj : j < w) :
    v.reverse.getLsbD j = v.getLsbD (w - 1 - j) := by
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD]; simp [hj]

private theorem dsm_getLsbD_replicate {aw n : Nat} (v : BitVec aw) (j : Nat) (hj : j < aw * n) :
    (v.replicate n).getLsbD j = v.getLsbD (j % aw) := by
  rw [BitVec.getLsbD_replicate]; simp [hj]

private theorem bv_clz_cast {w1 w2 : Nat} (h : w1 = w2) (v : BitVec w1) :
    (BitVec.cast h v).clz = BitVec.cast h v.clz := by
  subst h; rfl

private theorem bv_shl_cast {w1 w2 n1 n2 : Nat} (hw : w1 = w2) (hn : n1 = n2)
    (v : BitVec w1) (s : BitVec n1) :
    BitVec.shiftLeft (BitVec.cast hw v) (BitVec.cast hn s).toNat =
      BitVec.cast hw (BitVec.shiftLeft v s.toNat) := by
  subst hw hn; rfl

private theorem bv_ushr_cast {w1 w2 n1 n2 : Nat} (hw : w1 = w2) (hn : n1 = n2)
    (v : BitVec w1) (s : BitVec n1) :
    BitVec.ushiftRight (BitVec.cast hw v) (BitVec.cast hn s).toNat =
      BitVec.cast hw (BitVec.ushiftRight v s.toNat) := by
  subst hw hn; rfl

private theorem bv_ashr_cast {w1 w2 n1 n2 : Nat} (hw : w1 = w2) (hn : n1 = n2)
    (v : BitVec w1) (s : BitVec n1) :
    BitVec.sshiftRight' (BitVec.cast hw v) (BitVec.cast hn s) =
      BitVec.cast hw (BitVec.sshiftRight' v s) := by
  subst hw hn; rfl

private theorem bv_mul_cast {w1 w2 : Nat} (hw : w1 = w2) (a b : BitVec w1) :
    BitVec.cast hw a * BitVec.cast hw b = BitVec.cast hw (a * b) := by
  subst hw; rfl

private theorem dsm_aig_ok_post {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g g1 : Aig}
    {ab so : List (BitVec 32)} {aw aw1 : List (BitVec 64)} {ht ht1 lp lp1 : List (BitVec 32)}
    {nodeIdx res : BitVec 32} {w : Nat} {e : BVExpr w} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [.bool]} (hoom0 : hdr.oom = 0#32) (hoom1 : hdr1.oom = 0#32)
    (hni_lt : nodeIdx.toNat < cfg.n_nodes) (hw_lt : w < 4294967296)
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp)
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 ab so aw1 ht1 lp1)
    (haig1 : AigInv hdr1 g1 aw1 ht1) (hfr1 : hdr.OpsFrame hdr1) (hext1 : g ≤ g1)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hlits_le : hdr.lits_len.toNat ≤ hdr1.lits_len.toNat)
    (hlcap1 : hdr1.lits_len.toNat ≤ hdr1.lits_cap.toNat)
    (hret : res = hdr.lits_len) (hlen1 : hdr1.lits_len = hdr.lits_len + BitVec.ofNat 32 w)
    (hagree : ∀ p < hdr.lits_len.toNat, lp1.getD p 0#32 = lp.getD p 0#32)
    (hwf1 : SliceLitsWf g1 lp1 res.toNat (BitVec.ofNat 32 w).toNat)
    (hnd : nodes.get? nodeIdx.toNat = some (.bv w e))
    (hsd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g1 (atomAssign progBytes assign)
        (litsSlice lp1 res.toNat (BitVec.ofNat 32 w).toNat)
        (BitVec.cast (m := (BitVec.ofNat 32 w).toNat)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]) (e.eval assign)))
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 ab (so.set nodeIdx.toNat res) aw1 ht1 lp1 ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  have hlc_eq := bvWorkspaceOk_litsCap_eq hok1
  have hl1_nat : hdr1.lits_len.toNat = hdr.lits_len.toNat + w := by
    have hmod : hdr1.lits_len.toNat = (hdr.lits_len.toNat + w) % 2 ^ 32 := by
      rw [hlen1, BitVec.toNat_add, hw32]
    by_cases hlt : hdr.lits_len.toNat + w < 2 ^ 32
    · rw [hmod, Nat.mod_eq_of_lt hlt]
    · have := hdr.lits_len.isLt
      have hlt2 : hdr.lits_len.toNat + w - 2 ^ 32 < 2 ^ 32 := by omega
      have hsum : hdr.lits_len.toNat + w = (hdr.lits_len.toNat + w - 2 ^ 32) + 2 ^ 32 := by omega
      have hwrap : (hdr.lits_len.toNat + w) % 2 ^ 32 = hdr.lits_len.toNat + w - 2 ^ 32 := by
        conv => lhs; rw [hsum]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hwrap] at hmod; omega
  have hm_so : (array (t := i32) hdr.slice_off_ptr
      (so.set (BitVec.setWidth 64 nodeIdx).toNat res) ⋆
      blastSoRestAt hp cfg hdr1 progPtr progBytes ab aw1 ht1 lp1 R) m' := by
    rw [bv32_setWidth64_toNat, ← hfr1.slice_off_ptr]
    exact blast_so_focus hok1.hdr_so hm_fin
  refine drv_sub_bv_ok hoom0 hoom1 hni_lt hok hok1 haig1 hext1 hinv
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    hlits_le (by omega) hagree hnd (by rw [hret]; omega)
    (fun j hj => hwf1 j (by omega)) (fun assign => ?_) hm_so hQ
  have h := hsd assign
  rw [sliceDenotes_iff (by rw [hok1.lits_len, hret]; omega)]
  rw [sliceDenotes_iff (by rw [hok1.lits_len, hret]; omega)] at h
  intro j hj; simpa [BitVec.getLsbD_cast] using h j (by omega)

private theorem dsm_pure_oom {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp lp1 : List (BitVec 32)}
    {nodeIdx : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [.bool]}
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp) (hfr1 : hdr.OpsFrame hdr1)
    (hal1 : hdr1.aig_len = hdr.aig_len) (hlp1 : lp1.length = lp.length)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hm1 : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr1 ab so aw ht lp1 ⋆ R) m1)
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (false, ⟨⟩) m1 := by
  have haig1 := aigInv_of_smOpsFrame hinv.aig_inv hfr1 hal1
  have hok1 := bvWorkspaceOk_of_smOpsFrame hok hfr1 haig1 hlp1
  exact hQ false hdr1 g so aw ht lp1 m1 hok1 haig1 (Aig.extends_rfl g)
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (fun hf => absurd hf Bool.false_ne_true) hm1

private theorem dsm_aig_oom {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g g1 : Aig}
    {ab so : List (BitVec 32)} {aw aw1 : List (BitVec 64)} {ht ht1 lp lp1 : List (BitVec 32)}
    {nodeIdx : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [.bool]}
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 ab so aw1 ht1 lp1) (haig1 : AigInv hdr1 g1 aw1 ht1)
    (hfr1 : hdr.OpsFrame hdr1) (hext1 : g ≤ g1)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hm1 : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr1 ab so aw1 ht1 lp1 ⋆ R) m1)
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (false, ⟨⟩) m1 :=
  hQ false hdr1 g1 so aw1 ht1 lp1 m1 hok1 haig1 hext1
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (fun hf => absurd hf Bool.false_ne_true) hm1

private theorem dsm_pure_unop_idx {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp lp1 : List (BitVec 32)}
    {nodeIdx res : BitVec 32} {w : Nat} {e : BVExpr w} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [.bool]} {idxFn : Nat → Nat} {ok : Bool}
    (hoom0 : hdr.oom = 0#32) (hoom1 : hdr1.oom = 0#32) (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hw_lt : w < 4294967296) (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp)
    (hfr1 : hdr.OpsFrame hdr1) (hal1 : hdr1.aig_len = hdr.aig_len) (hlp1 : lp1.length = lp.length)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hgood : ok = true → hdr1.oom = 0#32 ∧ res = hdr.lits_len ∧
      hdr1.lits_len = hdr.lits_len + BitVec.ofNat 32 w ∧
      ∀ j < (BitVec.ofNat 32 w).toNat, lp1.getD (res.toNat + j) 0#32 = lp.getD (idxFn j) 0#32)
    (hbad : ok = false → hdr1.oom = 1#32 ∧ hdr1.lits_len = hdr.lits_len ∧
      res = 0xFFFFFFFF#32 ∧ lp1 = lp)
    (hok_room : ok = true → w ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat)
    (hagree : ∀ p < hdr.lits_len.toNat, lp1.getD p 0#32 = lp.getD p 0#32)
    (hbd : ∀ j < w, (lp.getD (idxFn j) 0#32 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hnd : nodes.get? nodeIdx.toNat = some (.bv w e))
    (hev : ∀ assign : BVExpr.Assignment, ∀ j < w,
      g.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec (lp.getD (idxFn j) 0#32)) =
        (e.eval assign).getLsbD j)
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 ab (so.set nodeIdx.toNat res) aw ht lp1 ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have hok_t : ok = true := by
    cases hc : ok
    · have := (hbad hc).1; rw [hoom1] at this; cases this
    · rfl
  obtain ⟨_, hret, hlen1, hbits⟩ := hgood hok_t
  have hroom := hok_room hok_t
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  have haig1 := aigInv_of_smOpsFrame hinv.aig_inv hfr1 hal1
  have hok1 := bvWorkspaceOk_of_smOpsFrame hok hfr1 haig1 hlp1
  have hlc_eq := bvWorkspaceOk_litsCap_eq hok; have hlen_le := hinv.lits_le_cap
  have hl1_nat : hdr1.lits_len.toNat = hdr.lits_len.toNat + w := by
    have := hok.lcap_lt; rw [hlen1, BitVec.toNat_add, hw32, Nat.mod_eq_of_lt (by omega)]
  have hm_so : (array (t := i32) hdr.slice_off_ptr
      (so.set (BitVec.setWidth 64 nodeIdx).toNat res) ⋆
      blastSoRestAt hp cfg hdr1 progPtr progBytes ab aw ht lp1 R) m' := by
    rw [bv32_setWidth64_toNat, ← hfr1.slice_off_ptr]; exact blast_so_focus hok1.hdr_so hm_fin
  refine drv_sub_bv_ok hoom0 hoom1 hni_lt hok hok1 haig1 (Aig.extends_rfl g) hinv
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (by omega) (by omega) hagree hnd (by rw [hret]; omega)
    (fun j hj => by rw [hbits j (by omega)]; exact hbd j hj) (fun assign => ?_) hm_so hQ
  rw [sliceDenotes_iff (by rw [hok1.lits_len, hret]; omega)]
  intro j hj; rw [hbits j (by omega)]; exact hev assign j hj

private theorem dsm_shift_mul_sd {g g1 : Aig} {progBytes : List UInt8}
    {lp lp1 : List (BitVec 32)} {aOff bOff res : BitVec 32} {w nw : Nat}
    {ea : BVExpr w} {eb : BVExpr nw} {e : BVExpr w}
    {sem : BitVec (BitVec.ofNat 32 w).toNat → BitVec (BitVec.ofNat 32 nw).toNat →
      BitVec (BitVec.ofNat 32 w).toNat}
    (hw_lt : w < 4294967296) (hnw_lt : nw < 4294967296)
    (ha_sd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g (atomAssign progBytes assign) (litsSlice lp aOff.toNat w) (ea.eval assign))
    (hb_sd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g (atomAssign progBytes assign) (litsSlice lp bOff.toNat nw) (eb.eval assign))
    (hsem : ∀ (ρ : Nat → Bool) (va : BitVec (BitVec.ofNat 32 w).toNat)
      (vb : BitVec (BitVec.ofNat 32 nw).toNat),
      SliceDenotes g ρ (litsSlice lp aOff.toNat (BitVec.ofNat 32 w).toNat) va →
      SliceDenotes g ρ (litsSlice lp bOff.toNat (BitVec.ofNat 32 nw).toNat) vb →
      SliceDenotes g1 ρ (litsSlice lp1 res.toNat (BitVec.ofNat 32 w).toNat) (sem va vb))
    (hcast : ∀ assign : BVExpr.Assignment,
      sem (BitVec.cast (m := (BitVec.ofNat 32 w).toNat)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]) (ea.eval assign))
        (BitVec.cast (m := (BitVec.ofNat 32 nw).toNat)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnw_lt]) (eb.eval assign)) =
        BitVec.cast (m := (BitVec.ofNat 32 w).toNat)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]) (e.eval assign)) :
    ∀ assign : BVExpr.Assignment,
      SliceDenotes g1 (atomAssign progBytes assign)
        (litsSlice lp1 res.toNat (BitVec.ofNat 32 w).toNat)
        (BitVec.cast (m := (BitVec.ofNat 32 w).toNat)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]) (e.eval assign)) := by
  intro assign; rw [← hcast assign]
  exact hsem (atomAssign progBytes assign) _ _
    (sliceDenotes_cast (w2 := (BitVec.ofNat 32 w).toNat)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]) (ha_sd assign))
    (sliceDenotes_cast (w2 := (BitVec.ofNat 32 nw).toNat)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnw_lt]) (hb_sd assign))

local macro "dsm_finish_pure" hok:ident hinv:ident hoom0:ident hni_lt:ident hw_lt:ident
    hnd:ident hQ:ident hdr1:ident hfr1:ident hal1:ident hlp1:ident hpres1:ident
    hgood1:ident hbad1:ident hm1:ident
    hroom:term:max hbd:term:max hev:term:max : tactic => `(tactic| (
  have hm1_b_ := blast_hdr_lits_unfocus (($hfr1).lits_ptr.trans ($hok).hdr_lits) $hm1
  obtain ⟨F_p_, hm_p_, hunf_p_⟩ := blast_hdr_so_only_focus ($hok).hdr_so hm1_b_
  clear $hm1 hm1_b_
  sym =>
    fsteps
    · tactic => exact dsm_pure_oom $hok $hfr1 $hal1 $hlp1 $hinv (hunf_p_ _ _ hm_p_) $hQ
    · tactic =>
        have hoom1_ : ($hdr1).oom = 0#32 := by bv_omega
        exact dsm_pure_unop_idx $hoom0 hoom1_ $hni_lt $hw_lt $hok $hfr1 $hal1 $hlp1 $hinv
          $hgood1 $hbad1 $hroom $hpres1 $hbd $hnd $hev (hunf_p_ _ _ (by framecalc)) $hQ))

local macro "dsm_unop_b_branch" hOp:ident bitLem:ident hok:ident hinv:ident hoom0:ident
    hni_lt:ident hw_lt:ident hw32:ident hb32:ident ha_lt:ident ha_lt_ni:ident hga:ident
    hnd:ident hlp_cap:ident hQ:ident hdr:ident litsPool:ident hm:ident w:ident b:ident :
    tactic => `(tactic| (
  obtain ⟨_, _, ha_wf, ha_sd⟩ := drv_child_sm_ok $ha_lt $ha_lt_ni $hoom0 $hinv $hni_lt $hga
  drv_step_so_loads $hok $hm (
    refine wp_call_of_spec _ _ ($hOp _ _ _ _ ?_)
    try dsimp only [vals, Arg.val]
    refine ⟨$hdr, $litsPool, _, $hlp_cap, blast_hdr_lits_focus ($hok).hdr_lits $hm, ?_⟩
    intro res hdr1 lp1 m1 hfr1 hal1 hlp1 hpres1 hgood1 hbad1 hm1
    dsm_finish_pure $hok $hinv $hoom0 $hni_lt $hw_lt $hnd $hQ hdr1 hfr1 hal1 hlp1 hpres1
      hgood1 hbad1 hm1
      (fun h => by dsimp only at h; rw [decide_eq_true_eq, ($hw32)] at h; exact h.2.2)
      (fun j hj => by
        simp only [($hw32), ($hb32)]; have := Nat.mod_lt $b (by omega : 0 < $w)
        split <;> exact ha_wf _ (by omega))
      (fun assign j hj => by
        have hsd := (sliceDenotes_iff
          (by rw [($hok).lits_len]; have := ($hinv).lits_le_cap; omega)).mp (ha_sd assign)
        simp only [($hw32), ($hb32), BVExpr.eval, BVUnOp.eval]; rw [($bitLem) _ $b j hj]
        have := Nat.mod_lt $b (by omega : 0 < $w); split <;> exact hsd _ (by omega)))))

local macro "dsm_finish_aig" hok:ident hinv:ident hoom0:ident hni_lt:ident hw_lt:ident
    hnd:ident hQ:ident hdr1:ident hfr1:ident hext1:ident haig1:ident hlp1:ident
    hlits_le:ident hlcap_fn:ident hpres1:ident hm1:ident hoom1:ident hret:ident
    hlen1:ident hwf1:ident prepTac:tactic hsdTac:tactic : tactic => `(tactic| (
  have hok1_ := bvWorkspaceOk_of_smOpsFrame $hok $hfr1 $haig1 $hlp1
  have hm1_b_ := blast_full_unfocus hok1_.hdr_aig hok1_.hdr_ht hok1_.hdr_lits $hm1
  obtain ⟨F_p_, hm_p_, hunf_p_⟩ := blast_hdr_so_only_focus ($hok).hdr_so hm1_b_
  clear $hm1 hm1_b_
  sym =>
    fsteps
    · tactic => exact dsm_aig_oom hok1_ $haig1 $hfr1 $hext1 $hinv (hunf_p_ _ _ hm_p_) $hQ
    · tactic =>
        have $hoom1 : ($hdr1).oom = 0#32 := by bv_omega
        $prepTac
        have hlcap1_ := $hlcap_fn
          (by rw [bvWorkspaceOk_litsCap_eq $hok]; exact ($hinv).lits_le_cap)
        refine dsm_aig_ok_post $hoom0 $hoom1 $hni_lt $hw_lt $hok hok1_ $haig1 $hfr1 $hext1 $hinv
          $hlits_le hlcap1_ $hret $hlen1 $hpres1 $hwf1 $hnd ?_
          (hunf_p_ _ _ (by framecalc)) $hQ
        $hsdTac))

local macro "dsm_shift_branch" hOp:ident castLem:ident hRead:ident hok:ident hinv:ident
    hoom0:ident hni_lt:ident hw_lt:ident hw32:ident ha_lt:ident ha_lt_ni:ident
    hb_lt:ident hb_lt_ni:ident hga:ident hgb:ident hnd:ident haig:ident hlp_cap:ident
    hfit':ident hpb:ident hm:ident hQ:ident cfg:ident hdr:ident g:ident aigWords:ident
    htSlots:ident litsPool:ident progBytes:ident b:ident : tactic => `(tactic| (
  refine drv_read_step $hRead $hfit' (drv0_node_width_read $hinv $hok $hb_lt $hb_lt_ni $hni_lt)
    ($hpb).val ?_
  let nw_n := u32At $progBytes (nodesOff ($cfg).n_vars ($hdr).n_cwords.toNat + 5 * $b + 1)
  have hnw_lt : nw_n < 4294967296 := u32At_lt ..
  have hnw32 : (BitVec.ofNat 32 nw_n).toNat = nw_n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnw_lt]
  obtain ⟨_, _, ha_wf, ha_sd⟩ := drv_child_sm_ok $ha_lt $ha_lt_ni $hoom0 $hinv $hni_lt $hga
  obtain ⟨_, _, hb_wf, hb_sd⟩ := drv_child_sm_ok $hb_lt $hb_lt_ni $hoom0 $hinv $hni_lt $hgb
  drv_step_so_loads $hok $hm (
    refine wp_call_of_spec _ _ ($hOp _ _ _ _ ?_)
    try dsimp only [vals, Arg.val]
    refine ⟨$hdr, $g, $aigWords, $htSlots, $litsPool, _, $haig, $hlp_cap,
      fun hf => absurd hf Bool.false_ne_true,
      fun _ _ _ _ => ⟨by rw [($hw32)]; exact ha_wf, by rw [hnw32]; exact hb_wf⟩,
      blast_full_focus ($hok).hdr_aig ($hok).hdr_ht ($hok).hdr_lits $hm, ?_⟩
    intro res hdr1 g1 aw1 ht1 lp1 m1 hfr1 hext1 haig1 hlp1 hlits_le hlcap_fn hpres1 _ _
      hok_res hm1
    dsm_finish_aig $hok $hinv $hoom0 $hni_lt $hw_lt $hnd $hQ hdr1 hfr1 hext1 haig1 hlp1
      hlits_le hlcap_fn hpres1 hm1 hoom1 hret hlen1 hwf1
      (obtain ⟨_, _, _, _, hret, hlen1, hwf1, hsd1⟩ := hok_res hoom1)
      (exact dsm_shift_mul_sd $hw_lt hnw_lt ha_sd hb_sd hsd1
        (fun _ => $castLem ($hw32).symm hnw32.symm ..)))))

/-! ## 2. `bv_eval_ops_shift_mul_wp` -/

private structure HideProp (P : Prop) : Prop where
  val : P

private abbrev dsmLoOp (op : Nat) : Prop :=
  op = opRotL ∨ op = opRotR ∨ op = opAshrC ∨ op = opReverse ∨ op = opClz

local macro "dsm_setup_reads" hRead:ident cfg:ident progBytes:ident hdr:ident sliceOffs:ident
    litsPool:ident nodeIdx:ident hni_lt:ident hinv:ident hm:ident hok:ident hp:ident haig:ident
    hn_lt:ident hfit':ident hpb:ident F_hdr:ident hm_hdr:ident hunf_hdr:ident hlp_cap:ident
    hop_eq:ident hw_eq:ident ha_eq:ident hb_eq:ident op:ident w:ident a:ident b:ident
    hop_lt:ident hw_lt:ident ha_lt:ident hb_lt:ident hw32:ident hb32:ident
    body:tactic : tactic => `(tactic| (
  have $hok := ($hinv).ws_ok; have $hp := ($hinv).parsed; have $haig := ($hinv).aig_inv
  have hfit_ := ($hinv).prog_fit
  have $hn_lt : ($nodeIdx).toNat < u32At $progBytes 3 := ($hinv).nn_eq ▸ $hni_lt
  have _ := ($hinv).prog_ptr_eq; have _ := ($hok).hdr_so
  have _ := ($hok).hdr_aig; have _ := ($hok).hdr_ht; have _ := ($hok).hdr_lits
  have _ : ($nodeIdx).toNat < ($sliceOffs).length := ($hok).so_len ▸ $hni_lt
  have hnw0_ := drv_node_word0_ok $hp ($hinv).nv_eq ($hinv).nn_eq ($hinv).nc_eq
    ($hok).hdr_nv ($hok).nv_lt $hni_lt
  have hnw1_ := drv_node_word_ok $hp ($hinv).nv_eq ($hinv).nn_eq ($hinv).nc_eq
    ($hok).hdr_nv ($hok).nv_lt $hni_lt 1 1 rfl (by decide)
  have hnw2_ := drv_node_word_ok $hp ($hinv).nv_eq ($hinv).nn_eq ($hinv).nc_eq
    ($hok).hdr_nv ($hok).nv_lt $hni_lt 2 2 rfl (by decide)
  have hnw3_ := drv_node_word_ok $hp ($hinv).nv_eq ($hinv).nn_eq ($hinv).nc_eq
    ($hok).hdr_nv ($hok).nv_lt $hni_lt 3 3 rfl (by decide)
  have $hfit' : ($hdr).prog_ptr.toNat + ($progBytes).length < 2 ^ 64 :=
    ($hinv).prog_ptr_eq ▸ hfit_
  have $hpb := mk_progRo ($hinv).prog_ptr_eq $hm
  obtain ⟨$F_hdr, $hm_hdr, $hunf_hdr⟩ := blast_hdr_only_focus $hm
  clear $hm
  sym =>
    fsteps_nogrp
    ftactic => refine drv_read_step $hRead $hfit' hnw0_ ($hpb).val ?_
    fsteps_nogrp
    ftactic => refine drv_read_step $hRead $hfit' hnw1_ ($hpb).val ?_
    fsteps_nogrp
    ftactic => refine drv_read_step $hRead $hfit' hnw2_ ($hpb).val ?_
    fsteps_nogrp
    tactic =>
      refine drv_read_step $hRead $hfit' hnw3_ ($hpb).val ?_
      clear hnw0_ hnw1_ hnw2_ hnw3_
      generalize $hop_eq :
        u32At $progBytes (nodesOff ($cfg).n_vars ($hdr).n_cwords.toNat + 5 * ($nodeIdx).toNat) =
          $op
      generalize $hw_eq :
        u32At $progBytes (nodesOff ($cfg).n_vars ($hdr).n_cwords.toNat + 5 * ($nodeIdx).toNat +
          1) = $w
      generalize $ha_eq :
        u32At $progBytes (nodesOff ($cfg).n_vars ($hdr).n_cwords.toNat + 5 * ($nodeIdx).toNat +
          2) = $a
      generalize $hb_eq :
        u32At $progBytes (nodesOff ($cfg).n_vars ($hdr).n_cwords.toNat + 5 * ($nodeIdx).toNat +
          3) = $b
      have $hop_lt : $op < 4294967296 := $hop_eq ▸ u32At_lt ..
      have $hw_lt : $w < 4294967296 := $hw_eq ▸ u32At_lt ..
      have $ha_lt : $a < 4294967296 := $ha_eq ▸ u32At_lt ..
      have $hb_lt : $b < 4294967296 := $hb_eq ▸ u32At_lt ..
      have $hlp_cap : ($litsPool).length = ($hdr).lits_cap.toNat :=
        bvWorkspaceOk_litsPool_eq_cap $hok
      have $hw32 : (BitVec.ofNat 32 $w).toNat = $w :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt $hw_lt)
      have $hb32 : (BitVec.ofNat 32 $b).toNat = $b :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt $hb_lt)
      $body))

private theorem dsm_gen_unops1_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hRotl : Γ.Has "bv_blast_rotl" bvBlastRotlSpec)
    (hRotr : Γ.Has "bv_blast_rotr" bvBlastRotrSpec)
    (hAshrc : Γ.Has "bv_blast_ashrc" bvBlastAshrcSpec)
    {h : BitVec 64} {nodeIdx : BitVec 32} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr : BVHdrState} {g : Aig} {atomBases sliceOffs : List (BitVec 32)}
    {aigWords : List (BitVec 64)} {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop}
    (hni_lt : nodeIdx.toNat < cfg.n_nodes) (hoom0 : hdr.oom = 0#32)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hm : (bytes progPtr progBytes ⋆
      bvBlastMemAt h cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m)
    (hQ : BvEvalSubQGen pin h cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases nodeIdx R Q)
    (hlo : HideProp (
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opRotL ∨
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opRotR ∨
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opAshrC)) :
    Func.wp Γ bv_eval_ops_shift_mul_body ⟨h, nodeIdx, ()⟩ m Q X := by
  dsm_setup_reads hRead cfg progBytes hdr sliceOffs litsPool nodeIdx hni_lt hinv hm hok hp haig
    hn_lt hfit' hpb F_hdr hm_hdr hunf_hdr hlp_cap hop_eq hw_eq ha_eq hb_eq op w a b
    hop_lt hw_lt ha_lt hb_lt hw32 hb32 (
    clear hfit' hpb
    sym =>
      fsteps_nogrp
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop11 : op = opRotL := op_eq_of_bv32 hop_lt (by unfold opRotL; bv_omega)
          have hun := parsed_node_unop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop11]; unfold opUmod opRotL; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop11]; unfold opCpop opRotL; decide)
          dsimp only at hun; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hun
          rcases hun with ⟨ha_lt_ni, uop, ea, _, huop, _, _, _, _, _, hga, hnd⟩
          rw [huop hop11] at hnd
          dsm_unop_b_branch hRotl dsm_getLsbD_rotl hok hinv hoom0 hni_lt hw_lt hw32 hb32 ha_lt
            ha_lt_ni hga hnd hlp_cap hQ hdr litsPool hm w b
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop12 : op = opRotR := op_eq_of_bv32 hop_lt (by unfold opRotR; bv_omega)
          have hun := parsed_node_unop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop12]; unfold opUmod opRotR; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop12]; unfold opCpop opRotR; decide)
          dsimp only at hun; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hun
          rcases hun with ⟨ha_lt_ni, uop, ea, _, _, huop, _, _, _, _, hga, hnd⟩
          rw [huop hop12] at hnd
          dsm_unop_b_branch hRotr dsm_getLsbD_rotr hok hinv hoom0 hni_lt hw_lt hw32 hb32 ha_lt
            ha_lt_ni hga hnd hlp_cap hQ hdr litsPool hm w b
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop13 : op = opAshrC := op_eq_of_bv32 hop_lt (by unfold opAshrC; bv_omega)
          have hun := parsed_node_unop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop13]; unfold opUmod opAshrC; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop13]; unfold opCpop opAshrC; decide)
          dsimp only at hun; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hun
          rcases hun with ⟨ha_lt_ni, uop, ea, _, _, _, huop, _, _, _, hga, hnd⟩
          rw [huop hop13] at hnd
          dsm_unop_b_branch hAshrc dsm_getLsbD_ashrc hok hinv hoom0 hni_lt hw_lt hw32 hb32 ha_lt
            ha_lt_ni hga hnd hlp_cap hQ hdr litsPool hm w b
      all_goals
        tactic =>
          exfalso
          have h_ := hlo.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl | rfl <;>
            (unfold opRotL opRotR opAshrC at *;
             first | exact absurd hc (by decide) | contradiction | bv_omega))

private theorem dsm_gen_unops2_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hRev : Γ.Has "bv_blast_reverse" bvBlastReverseSpec)
    (hClz : Γ.Has "bv_blast_clz" bvBlastClzSpec)
    {h : BitVec 64} {nodeIdx : BitVec 32} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr : BVHdrState} {g : Aig} {atomBases sliceOffs : List (BitVec 32)}
    {aigWords : List (BitVec 64)} {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop}
    (hni_lt : nodeIdx.toNat < cfg.n_nodes) (hoom0 : hdr.oom = 0#32)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hm : (bytes progPtr progBytes ⋆
      bvBlastMemAt h cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m)
    (hQ : BvEvalSubQGen pin h cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases nodeIdx R Q)
    (hlo : HideProp (
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opReverse ∨
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opClz)) :
    Func.wp Γ bv_eval_ops_shift_mul_body ⟨h, nodeIdx, ()⟩ m Q X := by
  dsm_setup_reads hRead cfg progBytes hdr sliceOffs litsPool nodeIdx hni_lt hinv hm hok hp haig
    hn_lt hfit' hpb F_hdr hm_hdr hunf_hdr hlp_cap hop_eq hw_eq ha_eq hb_eq op w a b
    hop_lt hw_lt ha_lt hb_lt hw32 hb32 (
    clear hfit' hpb hb_eq hb_lt hb32
    sym =>
      fsteps_nogrp
      · tactic =>
          exfalso; have h_ := hlo.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          exfalso; have h_ := hlo.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          exfalso; have h_ := hlo.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop14 : op = opReverse := op_eq_of_bv32 hop_lt (by unfold opReverse; bv_omega)
          have hun := parsed_node_unop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop14]; unfold opUmod opReverse; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop14]; unfold opCpop opReverse; decide)
          dsimp only at hun; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq] at hun
          rcases hun with ⟨ha_lt_ni, uop, ea, _, _, _, _, huop, _, _, hga, hnd⟩
          rw [huop hop14] at hnd
          obtain ⟨_, _, ha_wf, ha_sd⟩ := drv_child_sm_ok ha_lt ha_lt_ni hoom0 hinv hni_lt hga
          drv_step_so_loads hok hm (
            refine wp_call_of_spec _ _ (hRev _ _ _ _ ?_)
            try dsimp only [vals, Arg.val]
            refine ⟨hdr, litsPool, _, hlp_cap, blast_hdr_lits_focus hok.hdr_lits hm, ?_⟩
            intro res hdr1 lp1 m1 hfr1 hal1 hlp1 hpres1 hgood1 hbad1 hm1
            dsm_finish_pure hok hinv hoom0 hni_lt hw_lt hnd hQ hdr1 hfr1 hal1 hlp1 hpres1
              hgood1 hbad1 hm1
              (fun h => by dsimp only at h; rw [decide_eq_true_eq, hw32] at h; exact h.2.2)
              (fun j hj => by simp only [hw32]; exact ha_wf _ (by omega))
              (fun assign j hj => by
                have hsd := (sliceDenotes_iff
                  (by rw [hok.lits_len]; have := hinv.lits_le_cap; omega)).mp (ha_sd assign)
                simp only [hw32, BVExpr.eval, BVUnOp.eval]
                rw [dsm_getLsbD_reverse _ j hj]; exact hsd _ (by omega)))
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop15 : op = opClz := op_eq_of_bv32 hop_lt (by unfold opClz; bv_omega)
          have hun := parsed_node_unop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop15]; unfold opUmod opClz; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop15]; unfold opCpop opClz; decide)
          dsimp only at hun; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq] at hun
          rcases hun with ⟨ha_lt_ni, uop, ea, _, _, _, _, _, huop, _, hga, hnd⟩
          rw [huop hop15] at hnd
          obtain ⟨_, _, ha_wf, ha_sd⟩ := drv_child_sm_ok ha_lt ha_lt_ni hoom0 hinv hni_lt hga
          drv_step_so_loads hok hm (
            refine wp_call_of_spec _ _ (hClz _ _ _ _ ?_)
            try dsimp only [vals, Arg.val]
            refine ⟨hdr, g, aigWords, htSlots, litsPool, _, haig, hlp_cap,
              fun _ _ => by rw [hw32]; exact ha_wf,
              blast_full_focus hok.hdr_aig hok.hdr_ht hok.hdr_lits hm, ?_⟩
            intro res hdr1 g1 aw1 ht1 lp1 m1 hfr1 hext1 haig1 hlp1 hlits_le hlcap_fn hpres1
              _ _ hok_res hm1
            dsm_finish_aig hok hinv hoom0 hni_lt hw_lt hnd hQ hdr1 hfr1 hext1 haig1 hlp1
              hlits_le hlcap_fn hpres1 hm1 hoom1 hret hlen1 hwf1
              (obtain ⟨_, _, hret, hlen1, hwf1, hsd1⟩ := hok_res hoom1)
              (intro assign
               have h := hsd1 (atomAssign progBytes assign) _
                 (sliceDenotes_cast hw32.symm (ha_sd assign))
               rwa [bv_clz_cast] at h))
      all_goals
        tactic =>
          exfalso
          have h_ := hlo.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;>
            (unfold opReverse opClz at *;
             first | exact absurd hc (by decide) | contradiction | bv_omega))

private theorem dsm_gen_shifts_mul_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hRep : Γ.Has "bv_blast_replicate" bvBlastReplicateSpec)
    (hShl : Γ.Has "bv_blast_shl" bvBlastShlSpec)
    (hUshr : Γ.Has "bv_blast_ushr" bvBlastUshrSpec)
    (hAshr : Γ.Has "bv_blast_ashr" bvBlastAshrSpec)
    (hMul : Γ.Has "bv_blast_mul" bvBlastMulSpec)
    {h : BitVec 64} {nodeIdx : BitVec 32} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr : BVHdrState} {g : Aig} {atomBases sliceOffs : List (BitVec 32)}
    {aigWords : List (BitVec 64)} {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop}
    (hni_lt : nodeIdx.toNat < cfg.n_nodes) (hoom0 : hdr.oom = 0#32)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hm : (bytes progPtr progBytes ⋆
      bvBlastMemAt h cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m)
    (hQ : BvEvalSubQGen pin h cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases nodeIdx R Q)
    (hhi : HideProp (¬ dsmLoOp
      (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat)))) :
    Func.wp Γ bv_eval_ops_shift_mul_body ⟨h, nodeIdx, ()⟩ m Q X := by
  dsm_setup_reads hRead cfg progBytes hdr sliceOffs litsPool nodeIdx hni_lt hinv hm hok hp haig
    hn_lt hfit' hpb F_hdr hm_hdr hunf_hdr hlp_cap hop_eq hw_eq ha_eq hb_eq op w a b
    hop_lt hw_lt ha_lt hb_lt hw32 hb32 (
    sym =>
      fsteps_nogrp
      · tactic =>
          exact (hhi.val (Or.inl
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opRotL; bv_omega))))).elim
      · tactic =>
          exact (hhi.val (Or.inr (Or.inl
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opRotR; bv_omega)))))).elim
      · tactic =>
          exact (hhi.val (Or.inr (Or.inr (Or.inl
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opAshrC; bv_omega))))))).elim
      · tactic =>
          exact (hhi.val (Or.inr (Or.inr (Or.inr (Or.inl
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opReverse; bv_omega)))))))).elim
      · tactic =>
          exact (hhi.val (Or.inr (Or.inr (Or.inr (Or.inr
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opClz; bv_omega)))))))).elim
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop18 : op = opReplicate := op_eq_of_bv32 hop_lt (by unfold opReplicate; bv_omega)
          have hrep := parsed_node_replicate hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop18)
          dsimp only at hrep; rw [← hinv.nv_eq, ← hinv.nc_eq, hw_eq, ha_eq, hb_eq] at hrep
          rcases hrep with ⟨ha_lt_ni, haw_mul, ea, hmul_eq, hga, hnd⟩
          refine drv_read_step hRead hfit' (drv0_node_width_read hinv hok ha_lt ha_lt_ni hni_lt)
            hpb.val ?_
          clear hpb
          let aw_n := u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * a + 1)
          have haw_lt : aw_n < 4294967296 := u32At_lt ..
          have haw32 : (BitVec.ofNat 32 aw_n).toNat = aw_n := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haw_lt]
          obtain ⟨_, _, ha_wf, ha_sd⟩ := drv_child_sm_ok ha_lt ha_lt_ni hoom0 hinv hni_lt hga
          drv_step_so_loads hok hm (
            refine wp_call_of_spec _ _ (hRep _ _ _ _ ?_)
            try dsimp only [vals, Arg.val]
            refine ⟨hdr, litsPool, _, hlp_cap, blast_hdr_lits_focus hok.hdr_lits hm, ?_⟩
            intro res hdr1 lp1 m1 hfr1 hal1 hlp1 hpres1 hgood1 hbad1 hm1
            rw [haw32, hb32, haw_mul] at hgood1 hbad1
            have haw_pos : 0 < w → 0 < aw_n := fun _ => by
              rcases Nat.eq_zero_or_pos aw_n with h0 | hpos
              · dsimp only [aw_n] at h0; rw [h0] at haw_mul; simp at haw_mul; omega
              · exact hpos
            dsm_finish_pure hok hinv hoom0 hni_lt hw_lt hnd hQ hdr1 hfr1 hal1 hlp1 hpres1
              hgood1 hbad1 hm1
              (fun h => by dsimp only at h; rw [decide_eq_true_eq] at h; exact h.2.2)
              (fun j hj => ha_wf (j % aw_n) (Nat.mod_lt j (haw_pos (by omega))))
              (fun assign j hj => by
                have hsd := (sliceDenotes_iff
                  (by rw [hok.lits_len]; have := hinv.lits_le_cap; omega)).mp (ha_sd assign)
                have hpos := haw_pos (by omega)
                subst hmul_eq; simp only [BVExpr.eval]
                rw [dsm_getLsbD_replicate _ j hj]; exact hsd (j % aw_n) (Nat.mod_lt j hpos)))
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop19 : op = opShl := op_eq_of_bv32 hop_lt (by unfold opShl; bv_omega)
          have hsh := parsed_node_shift hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop19]; unfold opReplicate opShl; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop19]; unfold opShl opAshr; decide)
          dsimp only at hsh; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hsh
          rcases hsh with ⟨ha_lt_ni, hb_lt_ni, ea, eb, hga, hgb, hnd_f, _, _⟩
          have hnd := hnd_f hop19
          dsm_shift_branch hShl bv_shl_cast hRead hok hinv hoom0 hni_lt hw_lt hw32 ha_lt ha_lt_ni
            hb_lt hb_lt_ni hga hgb hnd haig hlp_cap hfit' hpb hm hQ cfg hdr g aigWords htSlots
            litsPool progBytes b
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop20 : op = opUshr := op_eq_of_bv32 hop_lt (by unfold opUshr; bv_omega)
          have hsh := parsed_node_shift hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop20]; unfold opReplicate opUshr; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop20]; unfold opUshr opAshr; decide)
          dsimp only at hsh; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hsh
          rcases hsh with ⟨ha_lt_ni, hb_lt_ni, ea, eb, hga, hgb, _, hnd_f, _⟩
          have hnd := hnd_f hop20
          dsm_shift_branch hUshr bv_ushr_cast hRead hok hinv hoom0 hni_lt hw_lt hw32 ha_lt
            ha_lt_ni hb_lt hb_lt_ni hga hgb hnd haig hlp_cap hfit' hpb hm hQ cfg hdr g aigWords
            htSlots litsPool progBytes b
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop21 : op = opAshr := op_eq_of_bv32 hop_lt (by unfold opAshr; bv_omega)
          have hsh := parsed_node_shift hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop21]; unfold opReplicate opAshr; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop21]; unfold opAshr; decide)
          dsimp only at hsh; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hsh
          rcases hsh with ⟨ha_lt_ni, hb_lt_ni, ea, eb, hga, hgb, _, _, hnd_f⟩
          have hnd := hnd_f hop21
          dsm_shift_branch hAshr bv_ashr_cast hRead hok hinv hoom0 hni_lt hw_lt hw32 ha_lt
            ha_lt_ni hb_lt hb_lt_ni hga hgb hnd haig hlp_cap hfit' hpb hm hQ cfg hdr g aigWords
            htSlots litsPool progBytes b
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr hpb
          have hop7 : op = opMul := op_eq_of_bv32 hop_lt (by unfold opMul; bv_omega)
          have hbin := parsed_node_binop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop7]; unfold opMul; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop7]; unfold opMul opUmod; decide)
          dsimp only at hbin; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hbin
          rcases hbin with
            ⟨ha_lt_ni, hb_lt_ni, bop, ea, eb, _, _, _, _, hbop, _, _, hga, hgb, hnd⟩
          rw [hbop hop7] at hnd
          obtain ⟨_, _, ha_wf, ha_sd⟩ := drv_child_sm_ok ha_lt ha_lt_ni hoom0 hinv hni_lt hga
          obtain ⟨_, _, hb_wf, hb_sd⟩ := drv_child_sm_ok hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
          drv_step_so_loads hok hm (
            refine wp_call_of_spec _ _ (hMul _ _ _ _ ?_)
            try dsimp only [vals, Arg.val]
            refine ⟨hdr, g, aigWords, htSlots, litsPool, _, haig, hlp_cap,
              fun hf => absurd hf Bool.false_ne_true,
              fun _ _ _ _ => ⟨by rw [hw32]; exact ha_wf, by rw [hw32]; exact hb_wf⟩,
              blast_full_focus hok.hdr_aig hok.hdr_ht hok.hdr_lits hm, ?_⟩
            intro res hdr1 g1 aw1 ht1 lp1 m1 hfr1 hext1 haig1 hlp1 hlits_le hlcap_fn hpres1
              _ _ hok_res hm1
            dsm_finish_aig hok hinv hoom0 hni_lt hw_lt hnd hQ hdr1 hfr1 hext1 haig1 hlp1
              hlits_le hlcap_fn hpres1 hm1 hoom1 hret hlen1 hwf1
              (obtain ⟨_, _, _, _, hret, hlen1, hwf1, hsd1⟩ := hok_res hoom1)
              (exact dsm_shift_mul_sd hw_lt hw_lt ha_sd hb_sd hsd1
                (fun _ => bv_mul_cast hw32.symm ..)))
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr hpb
          exact hQ false hdr g sliceOffs aigWords htSlots litsPool m hok haig
            (Aig.extends_rfl g) hinv.prog_ptr_eq rfl rfl
            (fun hf => absurd hf Bool.false_ne_true) hm)

/-- Header-move-polymorphic WP soundness proof for `bv_eval_ops_shift_mul`. -/
public theorem bv_eval_ops_shift_mul_gen_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hRotl : Γ.Has "bv_blast_rotl" bvBlastRotlSpec)
    (hRotr : Γ.Has "bv_blast_rotr" bvBlastRotrSpec)
    (hAshrc : Γ.Has "bv_blast_ashrc" bvBlastAshrcSpec)
    (hRev : Γ.Has "bv_blast_reverse" bvBlastReverseSpec)
    (hClz : Γ.Has "bv_blast_clz" bvBlastClzSpec)
    (hRep : Γ.Has "bv_blast_replicate" bvBlastReplicateSpec)
    (hShl : Γ.Has "bv_blast_shl" bvBlastShlSpec)
    (hUshr : Γ.Has "bv_blast_ushr" bvBlastUshrSpec)
    (hAshr : Γ.Has "bv_blast_ashr" bvBlastAshrSpec)
    (hMul : Γ.Has "bv_blast_mul" bvBlastMulSpec) :
    (bvEvalSubSpecGen pin).Le (Func.wp Γ bv_eval_ops_shift_mul_body) := by
  rintro ⟨h, nodeIdx, ⟨⟩⟩ m Q X
    ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, atomBases, sliceOffs,
      aigWords, htSlots, litsPool, R, _, hni_lt, hoom0, hinv, hm, hQ⟩
  by_cases hlo : dsmLoOp
      (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat))
  · rcases hlo with h1 | h2 | h3 | h4 | h5
    · exact dsm_gen_unops1_wp pin Γ hRead hRotl hRotr hAshrc hni_lt hoom0 hinv hm hQ ⟨Or.inl h1⟩
    · exact dsm_gen_unops1_wp pin Γ hRead hRotl hRotr hAshrc hni_lt hoom0 hinv hm hQ
        ⟨Or.inr (Or.inl h2)⟩
    · exact dsm_gen_unops1_wp pin Γ hRead hRotl hRotr hAshrc hni_lt hoom0 hinv hm hQ
        ⟨Or.inr (Or.inr h3)⟩
    · exact dsm_gen_unops2_wp pin Γ hRead hRev hClz hni_lt hoom0 hinv hm hQ ⟨Or.inl h4⟩
    · exact dsm_gen_unops2_wp pin Γ hRead hRev hClz hni_lt hoom0 hinv hm hQ ⟨Or.inr h5⟩
  · exact dsm_gen_shifts_mul_wp pin Γ hRead hRep hShl hUshr hAshr hMul hni_lt hoom0 hinv hm hQ
      ⟨hlo⟩

/-- Unpinned WP soundness proof for `bv_eval_ops_shift_mul` against `bvEvalOpsShiftMulAtSpec`. -/
public theorem bv_eval_ops_shift_mul_at_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hRotl : Γ.Has "bv_blast_rotl" bvBlastRotlSpec)
    (hRotr : Γ.Has "bv_blast_rotr" bvBlastRotrSpec)
    (hAshrc : Γ.Has "bv_blast_ashrc" bvBlastAshrcSpec)
    (hRev : Γ.Has "bv_blast_reverse" bvBlastReverseSpec)
    (hClz : Γ.Has "bv_blast_clz" bvBlastClzSpec)
    (hRep : Γ.Has "bv_blast_replicate" bvBlastReplicateSpec)
    (hShl : Γ.Has "bv_blast_shl" bvBlastShlSpec)
    (hUshr : Γ.Has "bv_blast_ushr" bvBlastUshrSpec)
    (hAshr : Γ.Has "bv_blast_ashr" bvBlastAshrSpec)
    (hMul : Γ.Has "bv_blast_mul" bvBlastMulSpec) :
    bvEvalOpsShiftMulAtSpec.Le (Func.wp Γ bv_eval_ops_shift_mul_body) :=
  bv_eval_ops_shift_mul_gen_wp false Γ hRead hRotl hRotr hAshrc hRev hClz hRep hShl hUshr hAshr hMul

/-- WP soundness proof for `bv_eval_ops_shift_mul` against `bvEvalOpsShiftMulSpec`. -/
public theorem bv_eval_ops_shift_mul_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hRotl : Γ.Has "bv_blast_rotl" bvBlastRotlSpec)
    (hRotr : Γ.Has "bv_blast_rotr" bvBlastRotrSpec)
    (hAshrc : Γ.Has "bv_blast_ashrc" bvBlastAshrcSpec)
    (hRev : Γ.Has "bv_blast_reverse" bvBlastReverseSpec)
    (hClz : Γ.Has "bv_blast_clz" bvBlastClzSpec)
    (hRep : Γ.Has "bv_blast_replicate" bvBlastReplicateSpec)
    (hShl : Γ.Has "bv_blast_shl" bvBlastShlSpec)
    (hUshr : Γ.Has "bv_blast_ushr" bvBlastUshrSpec)
    (hAshr : Γ.Has "bv_blast_ashr" bvBlastAshrSpec)
    (hMul : Γ.Has "bv_blast_mul" bvBlastMulSpec) :
    bvEvalOpsShiftMulSpec.Le (Func.wp Γ bv_eval_ops_shift_mul_body) :=
  fun xs m Q X h =>
    bv_eval_ops_shift_mul_gen_wp true Γ hRead hRotl hRotr hAshrc hRev hClz hRep hShl hUshr hAshr
      hMul xs m Q X (bvEvalSubSpec_le_genTrue xs m Q X h)

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
