/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_ops_core
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_extract
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_and
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_or
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_xor
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_add
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_not
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_append
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_eq
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_ult
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_get_lsb_d
public import LeanQbe.T.Examples.Bitblast.Src.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Driver0Helpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverParsed
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `bv_eval_ops_core` (`Proofs.Driver.bv_eval_ops_core`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_eval_ops_core` (`VAR`, `CONST`, `EXTRACT`,
`AND`, `OR`, `XOR`, `ADD`, `NOT`, `APPEND`, `EQ`, `ULT`, `GETLSBD`) against `bvEvalOpsCoreSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul (SliceLitsWf)
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ## 1. `OpsCore` Step & Postcondition Closing Helpers -/

private theorem blast_hdr_ab_only_focus {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {hdr : BVHdrState} {progPtr : BitVec 64} {progBytes : List UInt8}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hab : hdr.atom_base_ptr = cfg.work_base + 128)
    (hm : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bvHdrMem hp hdr ⋆ array (t := i32) hdr.atom_base_ptr ab ⋆ F) m ∧
      ((bvHdrMem hp hdr ⋆ array (t := i32) hdr.atom_base_ptr ab ⋆ F) m →
        (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr ab so aw ht lp ⋆ R) m) := by
  refine ⟨bytes progPtr progBytes ⋆
    region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
      (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
    array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) so ⋆
    region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
      (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
    array64 cfg.aig_ptr aw ⋆ array (t := i32) cfg.ht_ptr ht ⋆
    array (t := i32) cfg.lits_ptr lp ⋆
    region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
      (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ R, ?_, fun hm' => ?_⟩
  · rw [hab]; unfold bvBlastMemAt at hm; exact sep_ac hm
  · rw [hab] at hm'; unfold bvBlastMemAt; exact sep_ac hm'

private theorem blast_lits_only_focus {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {hdr : BVHdrState} {progPtr : BitVec 64} {progBytes : List UInt8}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlp : hdr.lits_ptr = cfg.lits_ptr)
    (hm : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (array (t := i32) hdr.lits_ptr lp ⋆ F) m ∧
      ∀ lp' m', (array (t := i32) hdr.lits_ptr lp' ⋆ F) m' →
        (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr ab so aw ht lp' ⋆ R) m' :=
  ⟨bvHdrMem hp hdr ⋆ blastHdrLitsRest cfg progPtr progBytes ab so aw ht R,
    sep_ac (blast_hdr_lits_focus hlp hm),
    fun _ _ hm' => blast_hdr_lits_unfocus hlp (sep_ac hm')⟩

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

private theorem drv_child_oc_ok {pin : Bool} {progBytes : List UInt8} {vars : BinTree VarEntry}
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
      SliceAigWf hdr.aig_len.toNat lp off.toNat aw_n ∧
      SliceLitsWf g lp off.toNat aw_n ∧
      ∀ assign : BVExpr.Assignment,
        SliceDenotes g (atomAssign progBytes assign) (litsSlice lp off.toNat aw_n)
          (ea.eval assign) := by
  obtain ⟨h0, _, h2, h3, h4, _, h6⟩ :=
    drv_child_bv_prep ha_lt ha_lt_ni hoom0 hinv hni_lt hga
  have ha_so : (BitVec.ofNat 32 a).toNat < so.length := by
    rwa [bv32_setWidth64_toNat] at h0
  have heq : so[(BitVec.ofNat 32 a).toNat]'ha_so =
      so[(BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat]'h0 := by
    rw [list_getD_eq_getElem _ 0#32, list_getD_eq_getElem _ 0#32, bv32_setWidth64_toNat]
  exact ⟨ha_so, heq ▸ h2, heq ▸ h3, heq ▸ h4, heq ▸ h6⟩

private theorem bv_add_cast {w1 w2 : Nat} (h : w1 = w2) (a b : BitVec w1) :
    BitVec.cast h a + BitVec.cast h b = BitVec.cast h (a + b) := by
  subst h; rfl

private theorem bv_ult_cast {w1 w2 : Nat} (h : w1 = w2) (a b : BitVec w1) :
    BitVec.ult (BitVec.cast h a) (BitVec.cast h b) = BitVec.ult a b := by
  subst h; rfl

private theorem u32At_ofNat_toNat (bs : List UInt8) (i : Nat) :
    (BitVec.ofNat 32 (u32At bs i)).toNat = u32At bs i := by
  have h := u32At_lt bs i; unfold u32Bound at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem oc_lits_oom {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp lp1 : List (BitVec 32)}
    {nodeIdx : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [.bool]}
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp) (hfr1 : hdr.BlastFrame hdr1)
    (hal1 : hdr1.aig_len = hdr.aig_len) (hlp1 : lp1.length = lp.length)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hm1 : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr1 ab so aw ht lp1 ⋆ R) m1)
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (false, ⟨⟩) m1 := by
  have haig1 := aigInv_of_ocBlastFrame hinv.aig_inv hfr1 hal1
  have hok1 := bvWorkspaceOk_of_ocBlastFrame hok hfr1 haig1 hlp1
  exact hQ false hdr1 g so aw ht lp1 m1 hok1 haig1 (Aig.extends_rfl g)
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (fun hf => absurd hf Bool.false_ne_true) hm1

private theorem oc_aig_oom {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g g1 : Aig}
    {ab so : List (BitVec 32)} {aw aw1 : List (BitVec 64)} {ht ht1 lp lp1 : List (BitVec 32)}
    {nodeIdx : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [.bool]}
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 ab so aw1 ht1 lp1) (haig1 : AigInv hdr1 g1 aw1 ht1)
    (hext1 : g ≤ g1) (hpp : hdr1.prog_ptr = hdr.prog_ptr) (hnc : hdr1.n_cwords = hdr.n_cwords)
    (hrt : hdr1.root_node = hdr.root_node)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hm1 : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr1 ab so aw1 ht1 lp1 ⋆ R) m1)
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (false, ⟨⟩) m1 :=
  hQ false hdr1 g1 so aw1 ht1 lp1 m1 hok1 haig1 hext1
    (hpp.trans hinv.prog_ptr_eq) hnc hrt (fun hf => absurd hf Bool.false_ne_true) hm1

private theorem oc_lits_bv_ok {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp lp1 : List (BitVec 32)}
    {nodeIdx res : BitVec 32} {w : Nat} {e : BVExpr w} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [.bool]} (hoom0 : hdr.oom = 0#32) (hoom1 : hdr1.oom = 0#32)
    (hni_lt : nodeIdx.toNat < cfg.n_nodes) (hw_lt : w < 4294967296)
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp) (hfr1 : hdr.BlastFrame hdr1)
    (hal1 : hdr1.aig_len = hdr.aig_len) (hlp1 : lp1.length = lp.length)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hroom : w ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat)
    (hret : res = hdr.lits_len) (hlen1 : hdr1.lits_len = hdr.lits_len + BitVec.ofNat 32 w)
    (hagree : ∀ p < hdr.lits_len.toNat, lp1.getD p 0#32 = lp.getD p 0#32)
    (hnd : nodes.get? nodeIdx.toNat = some (.bv w e))
    (hbd : ∀ j < w, (lp1.getD (res.toNat + j) 0#32 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hsd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g (atomAssign progBytes assign) (litsSlice lp1 res.toNat w) (e.eval assign))
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 ab (so.set nodeIdx.toNat res) aw ht lp1 ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have haig1 := aigInv_of_ocBlastFrame hinv.aig_inv hfr1 hal1
  have hok1 := bvWorkspaceOk_of_ocBlastFrame hok hfr1 haig1 hlp1
  have hlc_eq := bvWorkspaceOk_litsCap_eq hok; have hlen_le := hinv.lits_le_cap
  have hl1_nat : hdr1.lits_len.toNat = hdr.lits_len.toNat + w := by
    have := hok.lcap_lt
    rw [hlen1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt,
      Nat.mod_eq_of_lt (by omega)]
  have hm_so : (array (t := i32) hdr.slice_off_ptr
      (so.set (BitVec.setWidth 64 nodeIdx).toNat res) ⋆
      blastSoRestAt hp cfg hdr1 progPtr progBytes ab aw ht lp1 R) m' := by
    rw [bv32_setWidth64_toNat, ← hfr1.slice_off_ptr]; exact blast_so_focus hok1.hdr_so hm_fin
  exact drv_sub_bv_ok hoom0 hoom1 hni_lt hok hok1 haig1 (Aig.extends_rfl g) hinv
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (by omega) (by omega) hagree hnd (by rw [hret]; omega) hbd hsd hm_so hQ

private theorem oc_aig_bv_ok {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g g1 : Aig}
    {ab so : List (BitVec 32)} {aw aw1 : List (BitVec 64)} {ht ht1 lp lp1 : List (BitVec 32)}
    {nodeIdx res : BitVec 32} {w : Nat} {e : BVExpr w} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [.bool]} (hoom0 : hdr.oom = 0#32) (hoom1 : hdr1.oom = 0#32)
    (hni_lt : nodeIdx.toNat < cfg.n_nodes) (hw_lt : w < 4294967296)
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp)
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 ab so aw1 ht1 lp1)
    (haig1 : AigInv hdr1 g1 aw1 ht1) (hfr1 : hdr.BlastFrame hdr1) (hext1 : g ≤ g1)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hroom : w ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat)
    (hret : res = hdr.lits_len) (hlen1 : hdr1.lits_len = hdr.lits_len + BitVec.ofNat 32 w)
    (hagree : ∀ p < hdr.lits_len.toNat, lp1.getD p 0#32 = lp.getD p 0#32)
    (hwf1 : SliceAigWf hdr1.aig_len.toNat lp1 res.toNat (BitVec.ofNat 32 w).toNat)
    (hnd : nodes.get? nodeIdx.toNat = some (.bv w e))
    (hsd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g1 (atomAssign progBytes assign) (litsSlice lp1 res.toNat w) (e.eval assign))
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 ab (so.set nodeIdx.toNat res) aw1 ht1 lp1 ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  have hlc_eq := bvWorkspaceOk_litsCap_eq hok; have hlen_le := hinv.lits_le_cap
  have hl1_nat : hdr1.lits_len.toNat = hdr.lits_len.toNat + w := by
    have := hok.lcap_lt; rw [hlen1, BitVec.toNat_add, hw32, Nat.mod_eq_of_lt (by omega)]
  have hm_so : (array (t := i32) hdr.slice_off_ptr
      (so.set (BitVec.setWidth 64 nodeIdx).toNat res) ⋆
      blastSoRestAt hp cfg hdr1 progPtr progBytes ab aw1 ht1 lp1 R) m' := by
    rw [bv32_setWidth64_toNat, ← hfr1.slice_off_ptr]; exact blast_so_focus hok1.hdr_so hm_fin
  exact drv_sub_bv_ok hoom0 hoom1 hni_lt hok hok1 haig1 hext1 hinv
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node
    (by omega) (by omega) hagree hnd (by rw [hret]; omega)
    (fun j hj => by rw [← haig1.aig_len_eq]; exact hwf1 j (by omega)) hsd hm_so hQ

private theorem oc_extract_ok {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp lp1 : List (BitVec 32)}
    {nodeIdx bOff res : BitVec 32} {w a bw_n : Nat} {eb : BVExpr bw_n}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [.bool]}
    (hoom0 : hdr.oom = 0#32) (hoom1 : hdr1.oom = 0#32) (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hw_lt : w < 4294967296) (ha_lt : a < 4294967296) (hbw_lt : bw_n < 4294967296)
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp) (hfr1 : hdr.BlastFrame hdr1)
    (hal1 : hdr1.aig_len = hdr.aig_len) (hlp1 : lp1.length = lp.length)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hb_le : bOff.toNat + bw_n ≤ hdr.lits_len.toNat) (hb_wf : SliceLitsWf g lp bOff.toNat bw_n)
    (hb_sd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g (atomAssign progBytes assign) (litsSlice lp bOff.toNat bw_n) (eb.eval assign))
    (hroom : (BitVec.ofNat 32 w).toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat)
    (hret : res = hdr.lits_len) (hlen1 : hdr1.lits_len = hdr.lits_len + BitVec.ofNat 32 w)
    (hagree : ∀ p < hdr.lits_len.toNat, lp1.getD p 0#32 = lp.getD p 0#32)
    (hbits : ∀ j < (BitVec.ofNat 32 w).toNat,
      lp1.getD (res.toNat + j) 0#32 =
        if (BitVec.ofNat 32 a).toNat + j < (BitVec.ofNat 32 bw_n).toNat then
          lp.getD (bOff.toNat + ((BitVec.ofNat 32 a).toNat + j)) 0#32 else 0#32)
    (hnd : nodes.get? nodeIdx.toNat = some (.bv w (.extract a w eb)))
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 ab (so.set nodeIdx.toNat res) aw ht lp1 ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  have ha32 : (BitVec.ofNat 32 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]
  have hbw32 : (BitVec.ofNat 32 bw_n).toNat = bw_n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw_lt]
  have hlc := bvWorkspaceOk_litsCap_eq hok; have hle_c := hinv.lits_le_cap
  refine oc_lits_bv_ok hoom0 hoom1 hni_lt hw_lt hok hfr1 hal1 hlp1 hinv (hw32 ▸ hroom)
    hret hlen1 hagree hnd (fun j hj => ?_) (fun assign => ?_) hm_fin hQ
  · have hb1 := hbits j (by omega); rw [hbw32, ha32] at hb1; rw [hb1]
    split
    · next hlt => exact hb_wf _ hlt
    · simp; omega
  · exact sliceDenotes_extract_eval (by rw [hok.lits_len]; omega)
      (by rw [hlp1, hok.lits_len, hret]; omega) (hb_sd assign)
      fun j hj => by simpa only [hbw32, ha32] using hbits j (by omega)

private theorem oc_append_ok {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp lp1 : List (BitVec 32)}
    {nodeIdx aOff bOff res : BitVec 32} {w lw_n rw_n : Nat}
    {ea : BVExpr lw_n} {eb : BVExpr rw_n} {hsum_eq : w = lw_n + rw_n}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [.bool]}
    (hoom0 : hdr.oom = 0#32) (hoom1 : hdr1.oom = 0#32) (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hw_lt : w < 4294967296) (hlw_lt : lw_n < 4294967296) (hrw_lt : rw_n < 4294967296)
    (hsum_w : lw_n + rw_n = w) (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp)
    (hfr1 : hdr.BlastFrame hdr1) (hal1 : hdr1.aig_len = hdr.aig_len) (hlp1 : lp1.length = lp.length)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (ha_le : aOff.toNat + lw_n ≤ hdr.lits_len.toNat)
    (hb_le : bOff.toNat + rw_n ≤ hdr.lits_len.toNat)
    (ha_wf : SliceLitsWf g lp aOff.toNat lw_n) (hb_wf : SliceLitsWf g lp bOff.toNat rw_n)
    (ha_sd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g (atomAssign progBytes assign) (litsSlice lp aOff.toNat lw_n) (ea.eval assign))
    (hb_sd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g (atomAssign progBytes assign) (litsSlice lp bOff.toNat rw_n) (eb.eval assign))
    (hroom : (BitVec.ofNat 32 lw_n).toNat + (BitVec.ofNat 32 rw_n).toNat ≤
      hdr.lits_cap.toNat - hdr.lits_len.toNat) (hret : res = hdr.lits_len)
    (hlen1 : hdr1.lits_len = hdr.lits_len + (BitVec.ofNat 32 lw_n + BitVec.ofNat 32 rw_n))
    (hsum32 : (BitVec.ofNat 32 lw_n + BitVec.ofNat 32 rw_n).toNat =
      (BitVec.ofNat 32 lw_n).toNat + (BitVec.ofNat 32 rw_n).toNat)
    (hagree : ∀ p < hdr.lits_len.toNat, lp1.getD p 0#32 = lp.getD p 0#32)
    (hbitsR : ∀ j < (BitVec.ofNat 32 rw_n).toNat,
      lp1.getD (res.toNat + j) 0#32 = lp.getD (bOff.toNat + j) 0#32)
    (hbitsL : ∀ j < (BitVec.ofNat 32 lw_n).toNat,
      lp1.getD (res.toNat + (BitVec.ofNat 32 rw_n).toNat + j) 0#32 = lp.getD (aOff.toNat + j) 0#32)
    (hnd : nodes.get? nodeIdx.toNat = some (.bv w (.append ea eb hsum_eq)))
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 ab (so.set nodeIdx.toNat res) aw ht lp1 ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  have hlw32 : (BitVec.ofNat 32 lw_n).toNat = lw_n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlw_lt]
  have hrw32 : (BitVec.ofNat 32 rw_n).toNat = rw_n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrw_lt]
  have hsum_bv : BitVec.ofNat 32 lw_n + BitVec.ofNat 32 rw_n = BitVec.ofNat 32 w := by
    apply BitVec.eq_of_toNat_eq; rw [hsum32, hlw32, hrw32, hw32, hsum_w]
  rw [hsum_bv] at hlen1; rw [hlw32, hrw32, hsum_w] at hroom
  have hlc := bvWorkspaceOk_litsCap_eq hok; have hle_c := hinv.lits_le_cap
  refine oc_lits_bv_ok hoom0 hoom1 hni_lt hw_lt hok hfr1 hal1 hlp1 hinv hroom hret hlen1 hagree
    hnd (fun j hj => ?_) (fun assign => ?_) hm_fin hQ
  · by_cases hjr : j < rw_n
    · rw [hbitsR j (by omega)]; exact hb_wf j hjr
    · have h1 := hbitsL (j - rw_n) (by omega)
      rw [hrw32, show res.toNat + rw_n + (j - rw_n) = res.toNat + j by omega] at h1
      rw [h1]; exact ha_wf (j - rw_n) (by omega)
  · subst hsum_eq
    exact sliceDenotes_append_bits (by rw [hok.lits_len]; omega) (by rw [hok.lits_len]; omega)
      (by rw [hlp1, hok.lits_len, hret, hsum_w]; omega) (ha_sd assign) (hb_sd assign)
      (fun j hj => hbitsR j (by omega))
      (fun j hj => by simpa only [hrw32] using hbitsL j (by omega))

private theorem oc_bool_ok {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog eb : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g g1 : Aig}
    {ab so : List (BitVec 32)} {aw aw1 : List (BitVec 64)} {ht ht1 lp : List (BitVec 32)}
    {nodeIdx res : BitVec 32} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [.bool]}
    (hoom0 : hdr.oom = 0#32) (hoom1 : hdr1.oom = 0#32) (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp)
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 ab so aw1 ht1 lp)
    (haig1 : AigInv hdr1 g1 aw1 ht1) (hfr1 : hdr.AigFrame hdr1) (hext1 : g ≤ g1)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hnd : nodes.get? nodeIdx.toNat = some (.bool eb))
    (hbd : (res >>> 1).toNat < g1.A + 1 + g1.nodes.size)
    (hev : ∀ assign : BVExpr.Assignment,
      g1.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec res) = eb.eval assign)
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 ab (so.set nodeIdx.toNat res) aw1 ht1 lp ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have hm_so : (array (t := i32) hdr.slice_off_ptr
      (so.set (BitVec.setWidth 64 nodeIdx).toNat res) ⋆
      blastSoRestAt hp cfg hdr1 progPtr progBytes ab aw1 ht1 lp R) m' := by
    rw [bv32_setWidth64_toNat, ← hfr1.slice_off_ptr]; exact blast_so_focus hok1.hdr_so hm_fin
  exact drv_sub_bool_ok hoom0 hoom1 hni_lt hok hok1 haig1 hext1 hinv
    (hfr1.prog_ptr.trans hinv.prog_ptr_eq) hfr1.n_cwords hfr1.root_node hfr1.lits_len
    hnd hbd hev hm_so hQ

private theorem oc_getlsbd_ok {pin : Bool} {hp : BitVec 64} {cfg : BVWorkspaceCfg}
    {progPtr : BitVec 64} {progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {nodeIdx aOff res : BitVec 32} {ew b : Nat} {ea : BVExpr ew}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [.bool]}
    (hoom0 : hdr.oom = 0#32) (hoom1 : hdr1.oom = 0#32) (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hew_lt : ew < 4294967296) (hb_lt : b < 4294967296)
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp)
    (hok1 : BVWorkspaceOkGen pin cfg hdr1 ab so aw ht lp)
    (haig1 : AigInv hdr1 g aw ht) (hfr1 : hdr.AigFrame hdr1)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (_ha_le : aOff.toNat + ew ≤ hdr.lits_len.toNat) (ha_wf : SliceLitsWf g lp aOff.toNat ew)
    (ha_sd : ∀ assign : BVExpr.Assignment,
      SliceDenotes g (atomAssign progBytes assign) (litsSlice lp aOff.toNat ew) (ea.eval assign))
    (hres_eq : res = if BitVec.ofNat 32 b < BitVec.ofNat 32 ew then
      lp.getD (aOff.toNat + (BitVec.ofNat 32 b).toNat) 0#32 else 0#32)
    (hnd : nodes.get? nodeIdx.toNat = some (.bool (.literal (.getLsbD ea b))))
    (hm_fin : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr1 ab (so.set nodeIdx.toNat res) aw ht lp ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g ab nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  have hew32 : (BitVec.ofNat 32 ew).toNat = ew := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hew_lt]
  have hb32 : (BitVec.ofNat 32 b).toNat = b := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt]
  have hlt_iff : (BitVec.ofNat 32 b < BitVec.ofNat 32 ew) ↔ b < ew := by
    rw [BitVec.lt_def, hb32, hew32]
  have hres_n : res = if b < ew then lp.getD (aOff.toNat + b) 0#32 else 0#32 := by
    rw [hres_eq, hb32]; by_cases h : b < ew
    · rw [ite_eq_left (hlt_iff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hlt_iff.mp h')), ite_eq_right h]
  refine oc_bool_ok hoom0 hoom1 hni_lt hok hok1 haig1 hfr1 (Aig.extends_rfl g) hinv hnd ?_
    (fun assign => ?_) hm_fin hQ
  · rw [hres_n]; split
    · next hlt => exact ha_wf b hlt
    · simp; omega
  · rw [hres_n]
    exact sliceDenotes_getLsbD
      (by rw [hok.lits_len]; have := hinv.lits_le_cap; omega) (ha_sd assign)

private theorem oc_eq_eval {cfg : BVWorkspaceCfg} {progBytes : List UInt8}
    {hdr : BVHdrState} {g g1 : Aig} {lp : List (BitVec 32)} {ew : Nat}
    {aOff bOff res : BitVec 32} {ea eb : BVExpr ew}
    (hew32 : (BitVec.ofNat 32 ew).toNat = ew)
    (ha_le : aOff.toNat + ew ≤ hdr.lits_len.toNat) (hb_le : bOff.toNat + ew ≤ hdr.lits_len.toNat)
    (ha_sd : ∀ a, SliceDenotes g (atomAssign progBytes a)
      (litsSlice lp aOff.toNat ew) (ea.eval a))
    (hb_sd : ∀ a, SliceDenotes g (atomAssign progBytes a)
      (litsSlice lp bOff.toNat ew) (eb.eval a))
    (hev1 : ∀ ρ, g1.evalLit ρ (UInt32.ofBitVec res) = decide (∀ j < (BitVec.ofNat 32 ew).toNat,
      g.evalLit ρ (UInt32.ofBitVec (lp.getD (aOff.toNat + j) 0#32)) =
      g.evalLit ρ (UInt32.ofBitVec (lp.getD (bOff.toNat + j) 0#32))))
    (hl : lp.length = cfg.lits_cap) (hlc : hdr.lits_len.toNat ≤ cfg.lits_cap)
    (assign : BVExpr.Assignment) :
    g1.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec res) =
      (BVLogicalExpr.literal (.bin ea .eq eb)).eval assign :=
  evalLit_eq_of_slices (by rw [hl]; omega) (by rw [hl]; omega) (ha_sd assign) (hb_sd assign)
    (by simpa only [hew32] using hev1 (atomAssign progBytes assign))

private theorem oc_ult_eval {cfg : BVWorkspaceCfg} {progBytes : List UInt8}
    {hdr : BVHdrState} {g g1 : Aig} {lp : List (BitVec 32)} {ew : Nat}
    {aOff bOff res : BitVec 32} {ea eb : BVExpr ew}
    (hew32 : (BitVec.ofNat 32 ew).toNat = ew)
    (_ : aOff.toNat + ew ≤ hdr.lits_len.toNat) (_ : bOff.toNat + ew ≤ hdr.lits_len.toNat)
    (ha_sd : ∀ a, SliceDenotes g (atomAssign progBytes a)
      (litsSlice lp aOff.toNat ew) (ea.eval a))
    (hb_sd : ∀ a, SliceDenotes g (atomAssign progBytes a)
      (litsSlice lp bOff.toNat ew) (eb.eval a))
    (hev1 : ∀ ρ (va vb : BitVec (BitVec.ofNat 32 ew).toNat),
      SliceDenotes g ρ (litsSlice lp aOff.toNat (BitVec.ofNat 32 ew).toNat) va →
      SliceDenotes g ρ (litsSlice lp bOff.toNat (BitVec.ofNat 32 ew).toNat) vb →
      g1.evalLit ρ (UInt32.ofBitVec res) = BitVec.ult va vb)
    (_ : lp.length = cfg.lits_cap) (_ : hdr.lits_len.toNat ≤ cfg.lits_cap)
    (assign : BVExpr.Assignment) :
    g1.evalLit (atomAssign progBytes assign) (UInt32.ofBitVec res) =
      (BVLogicalExpr.literal (.bin ea .ult eb)).eval assign := by
  have h := hev1 (atomAssign progBytes assign) _ _
    (sliceDenotes_cast hew32.symm (ha_sd assign))
    (sliceDenotes_cast hew32.symm (hb_sd assign))
  rwa [bv_ult_cast] at h

local macro "oc_finish_aig" hoom0:ident hni_lt:ident hw_lt:ident hw32:ident hok:ident hinv:ident
    hnd:ident hQ:ident hdr1:ident hfr1:ident hext1:ident haig1:ident hlp1:ident hpres1:ident
    hm1:ident hoom1:ident hroom:ident hret:ident hlen1:ident hwf1:ident
    prepTac:tactic hsdTac:tactic : tactic => `(tactic| (
  have hok1_ := bvWorkspaceOk_of_ocBlastFrame $hok $hfr1 $haig1 $hlp1
  have hm1_b_ := blast_full_unfocus hok1_.hdr_aig hok1_.hdr_ht hok1_.hdr_lits $hm1
  obtain ⟨F_p_, hm_p_, hunf_p_⟩ := blast_hdr_so_only_focus ($hok).hdr_so hm1_b_
  clear $hm1 hm1_b_
  sym =>
    fsteps
    · tactic =>
        exact oc_aig_oom hok1_ $haig1 $hext1 ($hfr1).prog_ptr ($hfr1).n_cwords ($hfr1).root_node
          $hinv (hunf_p_ _ _ hm_p_) $hQ
    · tactic =>
        have $hoom1 : ($hdr1).oom = 0#32 := by bv_omega
        $prepTac
        refine oc_aig_bv_ok $hoom0 $hoom1 $hni_lt $hw_lt $hok hok1_ $haig1 $hfr1 $hext1 $hinv
          ($hw32 ▸ $hroom) $hret $hlen1 $hpres1 $hwf1 $hnd ?_
          (hunf_p_ _ _ (by framecalc)) $hQ
        $hsdTac))

local macro "oc_bitwise_branch" hOp:ident bitLem:ident hok:ident hinv:ident hoom0:ident
    hni_lt:ident hw_lt:ident hw32:ident ha_lt:ident ha_lt_ni:ident hb_lt:ident hb_lt_ni:ident
    hga:ident hgb:ident hnd:ident haig:ident hcap_le:ident hm:ident hQ:ident : tactic =>
  `(tactic| (
    obtain ⟨_, _, ha_wf, _, ha_sd⟩ :=
      drv_child_oc_ok $ha_lt $ha_lt_ni $hoom0 $hinv $hni_lt $hga
    obtain ⟨_, _, hb_wf, _, hb_sd⟩ :=
      drv_child_oc_ok $hb_lt $hb_lt_ni $hoom0 $hinv $hni_lt $hgb
    drv_step_so_loads $hok $hm (
      refine wp_call_of_spec _ _ ($hOp _ _ _ _ ?_)
      try dsimp only [vals, Arg.val]
      refine ⟨_, _, _, _, _, _, $haig, $hcap_le,
        fun _ _ _ => ⟨by rw [($hw32)]; exact ha_wf, by rw [($hw32)]; exact hb_wf⟩,
        blast_full_focus ($hok).hdr_aig ($hok).hdr_ht ($hok).hdr_lits $hm, ?_⟩
      intro res hdr1 g1 aw1 ht1 lp1 m1 hfr1 hext1 _ haig1 hlp1 hpres1 _ _ _ _ hok_res _ hm1
      oc_finish_aig $hoom0 $hni_lt $hw_lt $hw32 $hok $hinv $hnd $hQ hdr1 hfr1 hext1 haig1 hlp1
        hpres1 hm1 hoom1 hroom hret hlen1 hwf1
        (obtain ⟨_, _, _, hroom, hret, hlen1, hwf1, hbits⟩ := hok_res hoom1)
        (intro assign
         have _ := bvWorkspaceOk_litsCap_eq $hok; have _ := ($hinv).lits_le_cap
         have _ := $hw32
         exact sliceDenotes_binop_bits (by rw [($hok).lits_len]; omega)
           (by rw [($hok).lits_len]; omega) (by rw [hlp1, ($hok).lits_len, hret]; omega)
           (ha_sd assign) (hb_sd assign)
           (fun _ _ => by simp only [BVExpr.eval, BVBinOp.eval]; exact $bitLem)
           fun j hj => hbits j (by omega) (atomAssign _ assign)))))

local macro "oc_cmp_branch" hOp:ident hRead:ident hok:ident hinv:ident hoom0:ident hni_lt:ident
    hfit':ident hpb:ident hm:ident ha_lt:ident ha_lt_ni:ident hb_lt:ident hb_lt_ni:ident
    hga:ident hgb:ident hnd:ident haig:ident hlen_le_lp:ident hQ:ident evalLem:ident : tactic =>
  `(tactic| (
    refine drv_read_step $hRead $hfit' (drv0_node_width_read $hinv $hok $ha_lt $ha_lt_ni $hni_lt)
      ($hpb).val ?_
    clear $hpb
    obtain ⟨ha_so, ha_le, ha_wf, _, ha_sd⟩ :=
      drv_child_oc_ok $ha_lt $ha_lt_ni $hoom0 $hinv $hni_lt $hga
    obtain ⟨hb_so, hb_le, hb_wf, _, hb_sd⟩ :=
      drv_child_oc_ok $hb_lt $hb_lt_ni $hoom0 $hinv $hni_lt $hgb
    drv_step_so_loads $hok $hm (
      refine wp_call_of_spec _ _ ($hOp _ _ _ _ ?_)
      try dsimp only [vals, Arg.val]
      refine ⟨_, _, _, _, _, _, $haig, $hlen_le_lp,
        fun _ _ _ => ⟨by rw [u32At_ofNat_toNat]; exact ha_wf,
                      by rw [u32At_ofNat_toNat]; exact hb_wf⟩,
        blast_full_focus ($hok).hdr_aig ($hok).hdr_ht ($hok).hdr_lits $hm, ?_⟩
      intro res hdr1 g1 aw1 ht1 m1 hfr1 hext1 _ haig1 _ _ hok_res _ hm1
      have hok1 := bvWorkspaceOk_of_aigFrame $hok hfr1 haig1
      have hm1_b_ := blast_full_unfocus hok1.hdr_aig hok1.hdr_ht hok1.hdr_lits hm1
      obtain ⟨F_p_, hm_p_, hunf_p_⟩ := blast_hdr_so_only_focus ($hok).hdr_so hm1_b_
      clear hm1 hm1_b_
      sym =>
        fsteps
        · tactic =>
            exact oc_aig_oom hok1 haig1 hext1 hfr1.prog_ptr hfr1.n_cwords hfr1.root_node
              $hinv (hunf_p_ _ _ hm_p_) $hQ
        · tactic =>
            have hoom1 : hdr1.oom = 0#32 := by bv_omega
            obtain ⟨_, _, _, hbd1, hev1⟩ := hok_res hoom1
            refine oc_bool_ok $hoom0 hoom1 $hni_lt $hok hok1 haig1 hfr1 hext1 $hinv $hnd
              (by rw [← haig1.aig_len_eq]; exact hbd1) (fun assign => ?_)
              (hunf_p_ _ _ (by framecalc)) $hQ
            exact $evalLem (u32At_ofNat_toNat ..) ha_le hb_le ha_sd hb_sd hev1 ($hok).lits_len
              ($hinv).lits_le_cap assign)))

local macro "oc_lits_alloc_ok" hLitsAlloc:ident h:ident cfg:ident progPtr:ident progBytes:ident
    hdr:ident atomBases:ident sliceOffs:ident aigWords:ident htSlots:ident litsPool:ident
    R:ident w:ident hw_lt:ident hoom0:ident hok:ident haig:ident hinv:ident hm:ident hQ:ident
    hfit_lits:ident hlits1_len:ident m1:ident hdr1:ident hok1:ident hm1_blast:ident : tactic =>
  `(tactic| (
    refine wp_call_of_spec _ _ ($hLitsAlloc _ _ _ _ ?_)
    try dsimp only [vals, Arg.val]
    refine ⟨$hdr, _, blast_hdr_left $hm, ?_⟩
    clear $hm
    by_cases $hfit_lits : $w ≤ ($cfg).lits_cap - ($hdr).lits_len.toNat
    case neg =>
      rw [ite_eq_right (drv0_lits_alloc_oom_cond $hok $hw_lt $hfit_lits)]; dsimp only
      rw [ite_eq_right (fun h0 => absurd $hoom0 h0)]; intro m1_ hm1_raw_
      have h1_ : (bytes $progPtr $progBytes ⋆
          bvBlastMemAt $h $cfg { $hdr with oom := 1#32 }
            $atomBases $sliceOffs $aigWords $htSlots $litsPool ⋆ $R) m1_ := by
        rw [bvBlastMemAt_hdr_left]; exact sep_ac hm1_raw_
      clear hm1_raw_
      obtain ⟨F_o_, hm_o_, hunf_o_⟩ := blast_hdr_only_focus h1_
      clear h1_
      sym =>
        fsteps
        all_goals
          tactic =>
            first
            | contradiction
            | exact drv0_oom_close $hok $haig $hinv (hunf_o_ hm_o_) $hQ
    obtain ⟨hc_cond_, $hlits1_len⟩ :=
      drv0_lits_alloc_cond_ok $hok $hoom0 ($hinv).lits_le_cap $hw_lt $hfit_lits
    rw [ite_eq_left hc_cond_]; intro $m1 hm1_raw_
    let $hdr1 : BVHdrState := { $hdr with lits_len := ($hdr).lits_len + BitVec.ofNat 32 $w }
    have $hok1 := bvWorkspaceOk_set_litsLen (($hdr).lits_len + BitVec.ofNat 32 $w) $hok
    have $hm1_blast : (bytes $progPtr $progBytes ⋆
        bvBlastMemAt $h $cfg $hdr1 $atomBases $sliceOffs $aigWords $htSlots $litsPool ⋆ $R) $m1 :=
      by rw [bvBlastMemAt_hdr_left]; exact sep_ac hm1_raw_
    clear hm1_raw_))

private theorem oc_with_unfocus {Q : Post [.bool]} {P : Mem 64 → Prop} {m' : Mem 64}
    (hP : P m') (hk : P m' → Q (true, ⟨⟩) m') : Q (true, ⟨⟩) m' :=
  hk hP

local macro "oc_call_lits" hOp:ident hdr:ident sliceOffs:ident nodeIdx:ident litsPool:ident
    hm:ident hcap_le:ident hok:ident hinv:ident hQ:ident res:ident hdr1:ident lp1:ident
    hfr1:ident hal1:ident hlp1:ident hpres1:ident hok_res:ident hoom1:ident hm_fin:ident
    okTac:tactic : tactic =>
  `(tactic| (
    refine wp_call_of_spec _ _ ($hOp _ _ _ _ ?_)
    try dsimp only [vals, Arg.val]
    refine ⟨$hdr, $litsPool, _, blast_hdr_lits_focus ($hok).hdr_lits $hm, $hcap_le, ?_⟩
    clear $hm
    intro $res $hdr1 $lp1 m1_ $hfr1 $hal1 $hlp1 $hpres1 _ _ $hok_res _ hm1_
    have hm1_b_ := blast_hdr_lits_unfocus (($hfr1).lits_ptr.trans ($hok).hdr_lits) hm1_
    obtain ⟨F_p_, hm_p_, hunf_p_⟩ := blast_hdr_so_only_focus ($hok).hdr_so hm1_b_
    clear hm1_ hm1_b_
    sym =>
      fsteps
      · tactic => exact oc_lits_oom $hok $hfr1 $hal1 $hlp1 $hinv (hunf_p_ _ _ hm_p_) $hQ
      · tactic =>
          have $hoom1 : ($hdr1).oom = 0#32 := by bv_omega
          refine oc_with_unfocus
            (hunf_p_ (($sliceOffs).set ($nodeIdx).toNat $res) _ (by framecalc)) fun $hm_fin => ?_
          try clear hm_p_; clear hunf_p_
          $okTac))

local macro "oc_var_branch" hLitsAlloc:ident h:ident cfg:ident progPtr:ident progBytes:ident
    hdr:ident atomBases:ident sliceOffs:ident aigWords:ident htSlots:ident litsPool:ident
    R:ident w:ident a:ident hw_lt:ident ha32_nat:ident hoom0:ident hni_lt:ident hok:ident
    haig:ident hinv:ident hp:ident hn_lt:ident hop_eq:ident hop_lt:ident ha_eq:ident
    hw_eq:ident hm:ident hQ:ident hc:ident : tactic => `(tactic| (
  have hop0 : _ = opVar := op_eq_of_bv32 $hop_lt (by unfold opVar; bv_omega)
  have hvar := parsed_node_var $hp $hn_lt
    (by rw [← ($hinv).nv_eq, ← ($hinv).nc_eq, ($hop_eq)]; exact hop0)
  dsimp only at hvar; rw [← ($hinv).nv_eq, ← ($hinv).nc_eq, ($ha_eq), ($hw_eq)] at hvar
  rcases hvar with ⟨ha_nv, hw_var, hnd_var⟩
  oc_lits_alloc_ok $hLitsAlloc $h $cfg $progPtr $progBytes $hdr $atomBases $sliceOffs $aigWords
    $htSlots $litsPool $R $w $hw_lt $hoom0 $hok $haig $hinv $hm $hQ
    hfit_lits hlits1_len m1 hdr1 hok1 hm1_blast
  have ha32 : (BitVec.ofNat 32 $a).toNat < ($atomBases).length := by
    rw [($ha32_nat), hok1.ab_len]; exact ha_nv
  have hab_eq := ($hinv).atom_bases_eq $a ha_nv
  have hcnt_a1 := countAtoms_mono_ne_zero (by omega : $a + 1 ≤ ($cfg).n_vars)
    (($hinv).nv_eq ▸ ($hinv).parsed.valid.atoms_ok)
  have hcnt_prev := countAtoms_prev_ne_zero hcnt_a1.1
  have hcnt_lt : countAtoms $progBytes ($cfg).n_vars < bvDimacsBound :=
    ($hinv).nv_eq ▸ countAtoms_lt $progBytes (u32At $progBytes 2)
  have ha_idx_get : ($atomBases)[(BitVec.ofNat 32 $a).toNat]'ha32 = ($atomBases).getD $a 0#32 :=
    by rw [list_getD_eq_getElem, ($ha32_nat)]
  obtain ⟨F_ab, hm_ab, hunf_ab⟩ := blast_hdr_ab_only_focus hok1.hdr_ab hm1_blast
  clear hm1_blast
  sym =>
    fsteps_nogrp
    all_goals
      tactic =>
        first
        | (exfalso; bv_omega)
        | (have hm1_blast := hunf_ab hm_ab; clear F_ab hm_ab hunf_ab
           refine wp_while_state (α := Nat × List (BitVec 32))
             (fun s => (BitVec.ofNat 32 s.1, ())) (fun s => $w - s.1)
             (drv0VarInvAt $h $cfg $progPtr $progBytes $hdr hdr1 $atomBases $sliceOffs
               $aigWords $htSlots $litsPool $R $w $a) ?_ ?_
           · intro J hJ
             sym =>
               fsteps
               tactic =>
                 exact hJ (0, $litsPool) m1 ⟨Nat.zero_le $w, ($hok).lits_len, fun _ _ => rfl,
                   fun _ hlt => by omega, hm1_blast⟩
           · intro J ⟨j, lp⟩ ml ⟨hj_le, hlp_len, hagree, hset, hml⟩ ih
             have hj32 : j < 2 ^ 32 := Nat.lt_of_le_of_lt hj_le $hw_lt
             obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok1.hdr_so hml
             clear hml
             sym =>
               fsteps_nogrp
               · tactic =>
                   have hml := hunf_so _ _ hm_so; clear F_so hm_so hunf_so
                   have hj_lt : j < $w := by
                     repeat (first
                       | rw [BitVec.toNat_ofNat] at $hc:ident
                       | rw [Nat.mod_eq_of_lt hj32] at $hc:ident
                       | rw [Nat.mod_eq_of_lt $hw_lt] at $hc:ident)
                     omega
                   clear $hc:ident
                   obtain ⟨_, _, hj_eq32, hagree', hset'⟩ :=
                     drv0_var_step ha32 ha_idx_get hab_eq ($hinv).lits_le_cap ($hok).lcap_lt
                       hfit_lits hj_lt $hw_lt hlp_len hcnt_a1.2 hw_var
                       hcnt_prev.2.2.symm hcnt_lt hagree hset rfl
                   obtain ⟨F_lp, hm_lp, hunf_lp⟩ := blast_lits_only_focus hok1.hdr_lits hml
                   clear hml
                   sym =>
                     fsteps
                     tactic =>
                       rw [hj_eq32]
                       exact ih (j + 1, _) _ (by omega)
                         ⟨by omega, by simp [hlp_len], hagree', hset',
                           hunf_lp _ _ (by framecalc)⟩
               · tactic =>
                   have hj_eq : j = $w := by
                     repeat (first
                       | rw [BitVec.toNat_ofNat] at $hc:ident
                       | rw [Nat.mod_eq_of_lt hj32] at $hc:ident
                       | rw [Nat.mod_eq_of_lt $hw_lt] at $hc:ident)
                     omega
                   clear $hc:ident
                   exact drv0_var_post $hoom0 $hni_lt $hok $haig $hinv hfit_lits ha_nv hw_var
                     hnd_var rfl hlits1_len hlp_len hagree (hj_eq ▸ hset)
                     (hunf_so _ _ (by framecalc)) $hQ)))

local macro "oc_const_branch" hRead:ident hLitsAlloc:ident h:ident cfg:ident progPtr:ident
    progBytes:ident hdr:ident atomBases:ident sliceOffs:ident aigWords:ident htSlots:ident
    litsPool:ident R:ident w:ident a:ident hw_lt:ident ha_lt:ident hoom0:ident hni_lt:ident
    hfit':ident hok:ident haig:ident hinv:ident hp:ident hn_lt:ident hop_eq:ident
    hop_lt:ident ha_eq:ident hw_eq:ident hm:ident hQ:ident hc:ident : tactic => `(tactic| (
  have hop1 : _ = opConst := op_eq_of_bv32 $hop_lt (by unfold opConst; bv_omega)
  have hconst := parsed_node_const $hp $hn_lt
    (by rw [← ($hinv).nv_eq, ← ($hinv).nc_eq, ($hop_eq)]; exact hop1)
  dsimp only at hconst; rw [← ($hinv).nv_eq, ← ($hinv).nc_eq, ($ha_eq), ($hw_eq)] at hconst
  rcases hconst with ⟨hcw_bd, val, _, hconst_bits, hnd_const⟩
  oc_lits_alloc_ok $hLitsAlloc $h $cfg $progPtr $progBytes $hdr $atomBases $sliceOffs $aigWords
    $htSlots $litsPool $R $w $hw_lt $hoom0 $hok $haig $hinv $hm $hQ
    hfit_lits hlits1_len m1 hdr1 hok1 hm1_blast
  obtain ⟨F_h1, hm_h1, hunf_h1⟩ := blast_hdr_only_focus hm1_blast
  clear hm1_blast
  sym =>
    fsteps_nogrp
    all_goals
      tactic =>
        first
        | (exfalso; bv_omega)
        | (have hm1_blast := hunf_h1 hm_h1; clear F_h1 hm_h1 hunf_h1
           refine wp_while_state (α := Nat × BitVec 32 × List (BitVec 32))
             (fun s => (s.2.1, BitVec.ofNat 32 s.1, ())) (fun s => $w - s.1)
             (drv0ConstInvAt $h $cfg $progPtr $progBytes $hdr hdr1 $atomBases $sliceOffs
               $aigWords $htSlots $litsPool $R $w $a) ?_ ?_
           · intro J hJ
             sym =>
               fsteps
               tactic =>
                 exact hJ (0, 0#32, $litsPool) m1 ⟨Nat.zero_le $w, fun h0 => by omega,
                   ($hok).lits_len, fun _ _ => rfl, fun _ hlt => by omega, hm1_blast⟩
           · intro J ⟨j, cw, lp⟩ ml ⟨hj_le, hcw_ok, hlp_len, hagree, hset, hml⟩ ih
             have hj32 : j < 2 ^ 32 := Nat.lt_of_le_of_lt hj_le $hw_lt
             obtain ⟨F_so, hm_so, hunf_so⟩ := blast_so_only_focus hok1.hdr_so hml
             clear hml
             sym =>
               fsteps_nogrp
               · tactic =>
                   have hml := hunf_so _ _ hm_so; clear F_so hm_so hunf_so
                   have hj_lt : j < $w := by
                     repeat (first
                       | rw [BitVec.toNat_ofNat] at $hc:ident
                       | rw [Nat.mod_eq_of_lt hj32] at $hc:ident
                       | rw [Nat.mod_eq_of_lt $hw_lt] at $hc:ident)
                     omega
                   clear $hc:ident
                   refine wp_join_state1 (α := BitVec 32) (fun cw' => cw')
                     (fun cw' ml' =>
                       cw'.toNat = u32At $progBytes (cwordsOff ($cfg).n_vars + $a + j / 32) ∧
                       (bytes $progPtr $progBytes ⋆ bvBlastMemAt $h $cfg hdr1 $atomBases
                         $sliceOffs $aigWords $htSlots lp ⋆ $R) ml') ?_ ?_
                   · intro _ cw' ml' ⟨hcw'_eq, hml'⟩
                     obtain ⟨_, _, hj_eq32, hcw_next, hagree', hset'⟩ :=
                       drv0_const_step_set $hok ($hinv).lits_le_cap hfit_lits hj_lt $hw_lt
                         hlp_len hcw'_eq hagree hset
                     obtain ⟨F_lp, hm_lp, hunf_lp⟩ := blast_lits_only_focus hok1.hdr_lits hml'
                     clear hml'
                     sym =>
                       fsteps
                       tactic =>
                         rw [hj_eq32]
                         exact ih (j + 1, cw', _) _ (by omega)
                           ⟨by omega, hcw_next, by simp [hlp_len], hagree', hset',
                             hunf_lp _ _ (by framecalc)⟩
                   · intro J2 hJ2
                     have hpb_ml := mk_progRo ($hinv).prog_ptr_eq hml
                     obtain ⟨F_mh, hm_mh, hunf_mh⟩ := blast_hdr_only_focus hml
                     clear hml
                     sym =>
                       fsteps
                       · tactic =>
                           have hrd_cw := drv0_const_read_idx $hinv $hok $ha_lt hj_lt $hw_lt
                             (fun hp_ => by rw [← ($hinv).nc_eq]; have := hcw_bd hp_; omega)
                           refine drv_read_step $hRead $hfit' hrd_cw hpb_ml.val ?_
                           sym =>
                             fsteps
                             tactic =>
                               try apply hJ2
                               exact ⟨by
                                 rw [BitVec.toNat_ofNat]
                                 exact Nat.mod_eq_of_lt (u32At_lt ..), hunf_mh hm_mh⟩
                       · tactic =>
                           have _ : j % 32 ≠ 0 := by
                             intro h0
                             have _ : (BitVec.ofNat 32 j &&& (31 : BitVec 32)) =
                                 (0 : BitVec 32) := by
                               apply BitVec.eq_of_toNat_eq
                               change (BitVec.ofNat 32 j &&& 31#32).toNat =
                                 (0#32 : BitVec 32).toNat
                               rw [bv32_and31_eq, BitVec.toNat_ofNat,
                                 Nat.mod_eq_of_lt hj32, h0]; rfl
                             contradiction
                           have hcw_eq : cw.toNat =
                               u32At $progBytes (cwordsOff ($cfg).n_vars + $a + j / 32) := by
                             rw [← show (j - 1) / 32 = j / 32 by omega]
                             exact hcw_ok (by omega)
                           try apply hJ2
                           exact ⟨hcw_eq, hunf_mh hm_mh⟩
               · tactic =>
                   have hj_eq : j = $w := by
                     repeat (first
                       | rw [BitVec.toNat_ofNat] at $hc:ident
                       | rw [Nat.mod_eq_of_lt hj32] at $hc:ident
                       | rw [Nat.mod_eq_of_lt $hw_lt] at $hc:ident)
                     omega
                   clear $hc:ident
                   exact drv0_const_post $hoom0 $hni_lt $hok $haig $hinv hfit_lits hconst_bits
                     hnd_const rfl hlits1_len hlp_len hagree (hj_eq ▸ hset)
                     (hunf_so _ _ (by framecalc)) $hQ)))

/-! ## 2. `bv_eval_ops_core_wp` -/

private structure HideProp (P : Prop) : Prop where
  val : P

private abbrev ocMidOp (op : Nat) : Prop :=
  op = opExtract ∨ op = opAnd ∨ op = opOr ∨ op = opXor ∨ op = opAdd

local macro "oc_setup_reads" hRead:ident cfg:ident progBytes:ident hdr:ident sliceOffs:ident
    litsPool:ident nodeIdx:ident hni_lt:ident hinv:ident hm:ident hok:ident hp:ident haig:ident
    hn_lt:ident hfit':ident hpb:ident F_hdr:ident hm_hdr:ident hunf_hdr:ident hcap_le:ident
    hlen_le_lp:ident hop_eq:ident hw_eq:ident ha_eq:ident hb_eq:ident op:ident w:ident a:ident
    b:ident hop_lt:ident hw_lt:ident ha_lt:ident hb_lt:ident hw32:ident ha32_nat:ident
    body:tactic : tactic => `(tactic| (
  have $hok := ($hinv).ws_ok; have $hp := ($hinv).parsed; have $haig := ($hinv).aig_inv
  have hfit_ := ($hinv).prog_fit
  have $hn_lt : ($nodeIdx).toNat < u32At $progBytes 3 := ($hinv).nn_eq ▸ $hni_lt
  have _ := ($hinv).prog_ptr_eq; have _ := ($hok).hdr_so; have _ := ($hok).hdr_ab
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
      have $hcap_le : ($hdr).lits_cap.toNat ≤ ($litsPool).length :=
        Nat.le_of_eq (bvWorkspaceOk_litsPool_eq_cap $hok).symm
      have $hlen_le_lp : ($hdr).lits_len.toNat ≤ ($litsPool).length :=
        ($hok).lits_len.symm ▸ ($hinv).lits_le_cap
      have $hw32 : (BitVec.ofNat 32 $w).toNat = $w :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt $hw_lt)
      have $ha32_nat : (BitVec.ofNat 32 $a).toNat = $a :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt $ha_lt)
      $body))

private theorem oc_gen_var_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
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
    (h0 : HideProp
      (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opVar)) :
    Func.wp Γ bv_eval_ops_core_body ⟨h, nodeIdx, ()⟩ m Q X := by
  oc_setup_reads hRead cfg progBytes hdr sliceOffs litsPool nodeIdx hni_lt hinv hm hok hp haig
    hn_lt hfit' hpb F_hdr hm_hdr hunf_hdr hcap_le hlen_le_lp hop_eq hw_eq ha_eq hb_eq op w a b
    hop_lt hw_lt ha_lt hb_lt hw32 ha32_nat (
    clear hfit' hpb hcap_le hlen_le_lp hw32 hb_eq hb_lt
    sym =>
      fsteps_nogrp
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          oc_var_branch hLitsAlloc h cfg progPtr progBytes hdr atomBases sliceOffs aigWords
            htSlots litsPool R w a hw_lt ha32_nat hoom0 hni_lt hok haig hinv hp hn_lt
            hop_eq hop_lt ha_eq hw_eq hm hQ hc
      all_goals
        tactic =>
          exfalso
          have h_ := h0.val; rw [hop_eq] at h_; subst h_; unfold opVar at *
          first | exact absurd hc (by decide) | contradiction | bv_omega)

private theorem oc_gen_const_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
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
    (h1 : HideProp
      (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opConst)) :
    Func.wp Γ bv_eval_ops_core_body ⟨h, nodeIdx, ()⟩ m Q X := by
  oc_setup_reads hRead cfg progBytes hdr sliceOffs litsPool nodeIdx hni_lt hinv hm hok hp haig
    hn_lt hfit' hpb F_hdr hm_hdr hunf_hdr hcap_le hlen_le_lp hop_eq hw_eq ha_eq hb_eq op w a b
    hop_lt hw_lt ha_lt hb_lt hw32 ha32_nat (
    clear hpb hcap_le hlen_le_lp hw32 ha32_nat hb_eq hb_lt
    sym =>
      fsteps_nogrp
      · tactic =>
          exfalso
          have h_ := h1.val; rw [hop_eq] at h_; subst h_
          exact absurd hc (by decide)
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          oc_const_branch hRead hLitsAlloc h cfg progPtr progBytes hdr atomBases sliceOffs
            aigWords htSlots litsPool R w a hw_lt ha_lt hoom0 hni_lt hfit' hok haig hinv
            hp hn_lt hop_eq hop_lt ha_eq hw_eq hm hQ hc
      all_goals
        tactic =>
          exfalso
          have h_ := h1.val; rw [hop_eq] at h_; subst h_; unfold opConst at *
          first | exact absurd hc (by decide) | contradiction | bv_omega)

private theorem oc_gen_mid1_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hExtract : Γ.Has "bv_blast_extract" bvBlastExtractSpec)
    (hAnd : Γ.Has "bv_blast_and" bvBlastAndSpec)
    (hOr : Γ.Has "bv_blast_or" bvBlastOrSpec)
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
    (hm_op : HideProp (
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opExtract ∨
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opAnd ∨
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opOr)) :
    Func.wp Γ bv_eval_ops_core_body ⟨h, nodeIdx, ()⟩ m Q X := by
  oc_setup_reads hRead cfg progBytes hdr sliceOffs litsPool nodeIdx hni_lt hinv hm hok hp haig
    hn_lt hfit' hpb F_hdr hm_hdr hunf_hdr hcap_le hlen_le_lp hop_eq hw_eq ha_eq hb_eq op w a b
    hop_lt hw_lt ha_lt hb_lt hw32 ha32_nat (
    clear hlen_le_lp ha32_nat
    sym =>
      fsteps_nogrp
      · tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop2 : op = opExtract := op_eq_of_bv32 hop_lt (by unfold opExtract; bv_omega)
          have hext := parsed_node_extract hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop2)
          dsimp only at hext; rw [← hinv.nv_eq, ← hinv.nc_eq, hw_eq, ha_eq, hb_eq] at hext
          rcases hext with ⟨hb_lt_ni, _, eb, hgb, hnd⟩
          refine drv_read_step hRead hfit' (drv0_node_width_read hinv hok hb_lt hb_lt_ni hni_lt)
            hpb.val ?_
          clear hpb
          obtain ⟨hb_so, hb_le, _, hb_wf, hb_sd⟩ :=
            drv_child_oc_ok hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
          drv_step_so_loads hok hm (
            oc_call_lits hExtract hdr sliceOffs nodeIdx litsPool hm hcap_le hok hinv hQ
              res hdr1 lp1 hfr1 hal1 hlp1 hpres1 hok_res hoom1 hm_fin (
                obtain ⟨_, _, hroom, hret, hlen1, hbits⟩ := hok_res hoom1
                exact oc_extract_ok hoom0 hoom1 hni_lt hw_lt ha_lt (u32At_lt ..) hok hfr1 hal1
                  hlp1 hinv hb_le hb_wf hb_sd hroom hret hlen1 hpres1 hbits hnd hm_fin hQ))
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr hpb
          have hop3 : op = opAnd := op_eq_of_bv32 hop_lt (by unfold opAnd; bv_omega)
          have hbin := parsed_node_binop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop3]; unfold opAnd; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop3]; unfold opAnd opUmod; decide)
          dsimp only at hbin; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hbin
          rcases hbin with
            ⟨ha_lt_ni, hb_lt_ni, bop, ea, eb, hbop, _, _, _, _, _, _, hga, hgb, hnd⟩
          rw [hbop hop3] at hnd
          oc_bitwise_branch hAnd BitVec.getLsbD_and hok hinv hoom0 hni_lt hw_lt hw32
            ha_lt ha_lt_ni hb_lt hb_lt_ni hga hgb hnd haig hcap_le hm hQ
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr hpb
          have hop4 : op = opOr := op_eq_of_bv32 hop_lt (by unfold opOr; bv_omega)
          have hbin := parsed_node_binop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop4]; unfold opOr; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop4]; unfold opOr opUmod; decide)
          dsimp only at hbin; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hbin
          rcases hbin with
            ⟨ha_lt_ni, hb_lt_ni, bop, ea, eb, _, hbop, _, _, _, _, _, hga, hgb, hnd⟩
          rw [hbop hop4] at hnd
          oc_bitwise_branch hOr BitVec.getLsbD_or hok hinv hoom0 hni_lt hw_lt hw32
            ha_lt ha_lt_ni hb_lt hb_lt_ni hga hgb hnd haig hcap_le hm hQ
      all_goals
        tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl | rfl <;>
            (unfold opExtract opAnd opOr at *;
             first | exact absurd hc (by decide) | contradiction | bv_omega))

private theorem oc_gen_mid2_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hXor : Γ.Has "bv_blast_xor" bvBlastXorSpec)
    (hAdd : Γ.Has "bv_blast_add" bvBlastAddSpec)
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
    (hm_op : HideProp (
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opXor ∨
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) = opAdd)) :
    Func.wp Γ bv_eval_ops_core_body ⟨h, nodeIdx, ()⟩ m Q X := by
  oc_setup_reads hRead cfg progBytes hdr sliceOffs litsPool nodeIdx hni_lt hinv hm hok hp haig
    hn_lt hfit' hpb F_hdr hm_hdr hunf_hdr hcap_le hlen_le_lp hop_eq hw_eq ha_eq hb_eq op w a b
    hop_lt hw_lt ha_lt hb_lt hw32 ha32_nat (
    clear hfit' hpb hlen_le_lp ha32_nat
    sym =>
      fsteps_nogrp
      · tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;> exact absurd hc (by decide)
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop5 : op = opXor := op_eq_of_bv32 hop_lt (by unfold opXor; bv_omega)
          have hbin := parsed_node_binop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop5]; unfold opXor; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop5]; unfold opXor opUmod; decide)
          dsimp only at hbin; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hbin
          rcases hbin with
            ⟨ha_lt_ni, hb_lt_ni, bop, ea, eb, _, _, hbop, _, _, _, _, hga, hgb, hnd⟩
          rw [hbop hop5] at hnd
          oc_bitwise_branch hXor BitVec.getLsbD_xor hok hinv hoom0 hni_lt hw_lt hw32
            ha_lt ha_lt_ni hb_lt hb_lt_ni hga hgb hnd haig hcap_le hm hQ
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop6 : op = opAdd := op_eq_of_bv32 hop_lt (by unfold opAdd; bv_omega)
          have hbin := parsed_node_binop hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop6]; unfold opAdd; decide)
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hop6]; unfold opAdd opUmod; decide)
          dsimp only at hbin; rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq, hw_eq, ha_eq, hb_eq] at hbin
          rcases hbin with
            ⟨ha_lt_ni, hb_lt_ni, bop, ea, eb, _, _, _, hbop, _, _, _, hga, hgb, hnd⟩
          rw [hbop hop6] at hnd
          obtain ⟨_, _, ha_wf, _, ha_sd⟩ := drv_child_oc_ok ha_lt ha_lt_ni hoom0 hinv hni_lt hga
          obtain ⟨_, _, hb_wf, _, hb_sd⟩ := drv_child_oc_ok hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
          drv_step_so_loads hok hm (
            refine wp_call_of_spec _ _ (hAdd _ _ _ _ ?_)
            try dsimp only [vals, Arg.val]
            refine ⟨hdr, g, aigWords, htSlots, litsPool, _, haig, hcap_le,
              fun _ _ _ => ⟨by rw [hw32]; exact ha_wf, by rw [hw32]; exact hb_wf⟩,
              blast_full_focus hok.hdr_aig hok.hdr_ht hok.hdr_lits hm, ?_⟩
            intro res hdr1 g1 aw1 ht1 lp1 m1 hfr1 hext1 _ haig1 hlp1 hpres1 _ _ _ _ _ hok_res
              _ hm1
            oc_finish_aig hoom0 hni_lt hw_lt hw32 hok hinv hnd hQ hdr1 hfr1 hext1 haig1 hlp1
              hpres1 hm1 hoom1 hroom hret hlen1 hwf1
              (obtain ⟨_, _, _, hroom, hret, hlen1, hwf1, hadd_sd⟩ := hok_res hoom1)
              (intro assign
               have hsd := hadd_sd (atomAssign progBytes assign) _ _
                 (sliceDenotes_cast hw32.symm (ha_sd assign))
                 (sliceDenotes_cast hw32.symm (hb_sd assign))
               rw [bv_add_cast] at hsd
               simpa [BitVec.cast_cast] using sliceDenotes_cast hw32 hsd))
      all_goals
        tactic =>
          exfalso; have h_ := hm_op.val; rw [hop_eq] at h_
          rcases h_ with rfl | rfl <;>
            (unfold opXor opAdd at *;
             first | exact absurd hc (by decide) | contradiction | bv_omega))

private theorem oc_gen_hi_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hNot : Γ.Has "bv_blast_not" bvBlastNotSpec)
    (hAppend : Γ.Has "bv_blast_append" bvBlastAppendSpec)
    (hEq : Γ.Has "bv_blast_eq" bvBlastEqSpec)
    (hUlt : Γ.Has "bv_blast_ult" bvBlastUltSpec)
    (hGetLsbD : Γ.Has "bv_blast_get_lsb_d" bvBlastGetLsbDSpec)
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
    (hhi : HideProp (
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) ≠ opVar ∧
      u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) ≠ opConst ∧
      ¬ ocMidOp (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat)))) :
    Func.wp Γ bv_eval_ops_core_body ⟨h, nodeIdx, ()⟩ m Q X := by
  oc_setup_reads hRead cfg progBytes hdr sliceOffs litsPool nodeIdx hni_lt hinv hm hok hp haig
    hn_lt hfit' hpb F_hdr hm_hdr hunf_hdr hcap_le hlen_le_lp hop_eq hw_eq ha_eq hb_eq op w a b
    hop_lt hw_lt ha_lt hb_lt hw32 ha32_nat (
    clear ha32_nat
    sym =>
      fsteps_nogrp
      · tactic =>
          exact (hhi.val.1
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opVar; bv_omega)))).elim
      · tactic =>
          exact (hhi.val.2.1
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opConst; bv_omega)))).elim
      · tactic =>
          exact (hhi.val.2.2 (Or.inl
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opExtract; bv_omega))))).elim
      · tactic =>
          exact (hhi.val.2.2 (Or.inr (Or.inl
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opAnd; bv_omega)))))).elim
      · tactic =>
          exact (hhi.val.2.2 (Or.inr (Or.inr (Or.inl
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opOr; bv_omega))))))).elim
      · tactic =>
          exact (hhi.val.2.2 (Or.inr (Or.inr (Or.inr (Or.inl
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opXor; bv_omega)))))))).elim
      · tactic =>
          exact (hhi.val.2.2 (Or.inr (Or.inr (Or.inr (Or.inr
            (hop_eq.trans (op_eq_of_bv32 hop_lt (by unfold opAdd; bv_omega)))))))).elim
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr hpb
          have hop10 : op = opNot := op_eq_of_bv32 hop_lt (by unfold opNot; bv_omega)
          have hnot := parsed_node_not hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop10)
          dsimp only at hnot; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hw_eq] at hnot
          rcases hnot with ⟨ha_lt_ni, _, _, ea, hga, hnd⟩
          obtain ⟨_, _, _, ha_wf, ha_sd⟩ := drv_child_oc_ok ha_lt ha_lt_ni hoom0 hinv hni_lt hga
          drv_step_so_loads hok hm (
            oc_call_lits hNot hdr sliceOffs nodeIdx litsPool hm hcap_le hok hinv hQ
              res hdr1 lp1 hfr1 hal1 hlp1 hpres1 hok_res hoom1 hm_fin (
                obtain ⟨_, _, hroom, hret, hlen1, hbits⟩ := hok_res hoom1
                have _ := bvWorkspaceOk_litsCap_eq hok; have _ := hinv.lits_le_cap
                exact oc_lits_bv_ok hoom0 hoom1 hni_lt hw_lt hok hfr1 hal1 hlp1 hinv
                  (hw32 ▸ hroom) hret hlen1 hpres1 hnd
                  (fun j hj => by rw [hbits j (by omega), bv32_xor1_lsr1]; exact ha_wf j hj)
                  (fun assign => sliceDenotes_not_bits (by rw [hok.lits_len]; omega)
                    (by rw [hlp1, hok.lits_len, hret]; omega) (ha_sd assign)
                    fun j hj => hbits j (by omega)) hm_fin hQ))
      · tactic =>
          have hop17 : op = opAppend := op_eq_of_bv32 hop_lt (by unfold opAppend; bv_omega)
          have happ := parsed_node_append hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop17)
          dsimp only at happ; rw [← hinv.nv_eq, ← hinv.nc_eq, hw_eq, ha_eq, hb_eq] at happ
          rcases happ with ⟨ha_lt_ni, hb_lt_ni, hsum_w, ea, eb, _, hga, hgb, hnd⟩
          refine drv_read_step hRead hfit' (drv0_node_width_read hinv hok ha_lt ha_lt_ni hni_lt)
            hpb.val ?_
          sym =>
            fsteps_nogrp
            tactic =>
              refine drv_read_step hRead hfit'
                (drv0_node_width_read hinv hok hb_lt hb_lt_ni hni_lt) hpb.val ?_
              have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr hpb
              obtain ⟨_, ha_le, _, ha_wf, ha_sd⟩ :=
                drv_child_oc_ok ha_lt ha_lt_ni hoom0 hinv hni_lt hga
              obtain ⟨_, hb_le, _, hb_wf, hb_sd⟩ :=
                drv_child_oc_ok hb_lt hb_lt_ni hoom0 hinv hni_lt hgb
              drv_step_so_loads hok hm (
                oc_call_lits hAppend hdr sliceOffs nodeIdx litsPool hm hcap_le hok hinv hQ
                  res hdr1 lp1 hfr1 hal1 hlp1 hpres1 hok_res hoom1 hm_fin (
                    obtain ⟨_, _, _, hroom, hret, hlen1, hsum32, hbitsR, hbitsL⟩ :=
                      hok_res hoom1
                    exact oc_append_ok hoom0 hoom1 hni_lt hw_lt (u32At_lt ..) (u32At_lt ..)
                      hsum_w hok hfr1 hal1 hlp1 hinv ha_le hb_le ha_wf hb_wf ha_sd hb_sd
                      hroom hret hlen1 hsum32 hpres1 hbitsR hbitsL hnd hm_fin hQ))
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop22 : op = opEq := op_eq_of_bv32 hop_lt (by unfold opEq; bv_omega)
          have heq := parsed_node_eq hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop22)
          dsimp only at heq; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq, hw_eq] at heq
          rcases heq with ⟨_, ha_lt_ni, hb_lt_ni, _, _, _, ea, eb, hga, hgb, hnd⟩
          oc_cmp_branch hEq hRead hok hinv hoom0 hni_lt hfit' hpb hm ha_lt ha_lt_ni hb_lt
            hb_lt_ni hga hgb hnd haig hlen_le_lp hQ oc_eq_eval
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop23 : op = opUlt := op_eq_of_bv32 hop_lt (by unfold opUlt; bv_omega)
          have hult := parsed_node_ult hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop23)
          dsimp only at hult; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq, hw_eq] at hult
          rcases hult with ⟨_, ha_lt_ni, hb_lt_ni, _, ea, eb, hga, hgb, hnd⟩
          oc_cmp_branch hUlt hRead hok hinv hoom0 hni_lt hfit' hpb hm ha_lt ha_lt_ni hb_lt
            hb_lt_ni hga hgb hnd haig hlen_le_lp hQ oc_ult_eval
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr
          have hop24 : op = opGetLsbD := op_eq_of_bv32 hop_lt (by unfold opGetLsbD; bv_omega)
          have hget := parsed_node_getlsbd hp hn_lt
            (by rw [← hinv.nv_eq, ← hinv.nc_eq, hop_eq]; exact hop24)
          dsimp only at hget; rw [← hinv.nv_eq, ← hinv.nc_eq, ha_eq, hb_eq, hw_eq] at hget
          rcases hget with ⟨_, ha_lt_ni, _, ea, hga, hnd⟩
          refine drv_read_step hRead hfit' (drv0_node_width_read hinv hok ha_lt ha_lt_ni hni_lt)
            hpb.val ?_
          clear hpb
          obtain ⟨_, ha_le, _, ha_wf, ha_sd⟩ :=
            drv_child_oc_ok ha_lt ha_lt_ni hoom0 hinv hni_lt hga
          drv_step_so_loads hok hm (
            refine wp_call_of_spec _ _ (hGetLsbD _ _ _ _ ?_)
            try dsimp only [vals, Arg.val]
            refine ⟨hdr, litsPool, _, blast_hdr_lits_focus hok.hdr_lits hm, hlen_le_lp, ?_⟩
            clear hm
            intro res hdr1 m1 hfr1 hal1 _ _ hok_res _ hm1
            have haig1 := aigInv_aigFrame haig hfr1 hal1
            have hok1 := bvWorkspaceOk_of_aigFrame hok hfr1 haig1
            have hm1_b_ := blast_hdr_lits_unfocus hok1.hdr_lits hm1
            obtain ⟨F_p, hm_p, hunf_p⟩ := blast_hdr_so_only_focus hok.hdr_so hm1_b_
            clear hm1 hm1_b_
            sym =>
              fsteps
              · tactic =>
                  exact oc_aig_oom hok1 haig1 (Aig.extends_rfl g) hfr1.prog_ptr hfr1.n_cwords
                    hfr1.root_node hinv (hunf_p _ _ hm_p) hQ
              · tactic =>
                  have hoom1 : hdr1.oom = 0#32 := by bv_omega
                  obtain ⟨_, _, hres_eq⟩ := hok_res hoom1
                  exact oc_getlsbd_ok hoom0 hoom1 hni_lt (u32At_lt ..) hb_lt hok hok1 haig1
                    hfr1 hinv ha_le ha_wf ha_sd hres_eq hnd (hunf_p _ _ (by framecalc)) hQ)
      · tactic =>
          have hm := hunf_hdr hm_hdr; clear F_hdr hm_hdr hunf_hdr hpb
          exact hQ false hdr g sliceOffs aigWords htSlots litsPool m hok haig
            (Aig.extends_rfl g) hinv.prog_ptr_eq rfl rfl
            (fun hf => absurd hf Bool.false_ne_true) hm)

/-- Header-move-polymorphic WP soundness proof for `bv_eval_ops_core`. -/
public theorem bv_eval_ops_core_gen_wp (pin : Bool) (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hExtract : Γ.Has "bv_blast_extract" bvBlastExtractSpec)
    (hAnd : Γ.Has "bv_blast_and" bvBlastAndSpec)
    (hOr : Γ.Has "bv_blast_or" bvBlastOrSpec)
    (hXor : Γ.Has "bv_blast_xor" bvBlastXorSpec)
    (hAdd : Γ.Has "bv_blast_add" bvBlastAddSpec)
    (hNot : Γ.Has "bv_blast_not" bvBlastNotSpec)
    (hAppend : Γ.Has "bv_blast_append" bvBlastAppendSpec)
    (hEq : Γ.Has "bv_blast_eq" bvBlastEqSpec)
    (hUlt : Γ.Has "bv_blast_ult" bvBlastUltSpec)
    (hGetLsbD : Γ.Has "bv_blast_get_lsb_d" bvBlastGetLsbDSpec) :
    (bvEvalSubSpecGen pin).Le (Func.wp Γ bv_eval_ops_core_body) := by
  rintro ⟨h, nodeIdx, ⟨⟩⟩ m Q X
    ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, atomBases, sliceOffs,
      aigWords, htSlots, litsPool, R, _, hni_lt, hoom0, hinv, hm, hQ⟩
  by_cases h0 : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) =
      opVar
  · exact oc_gen_var_wp pin Γ hRead hLitsAlloc hni_lt hoom0 hinv hm hQ ⟨h0⟩
  by_cases h1 : u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat) =
      opConst
  · exact oc_gen_const_wp pin Γ hRead hLitsAlloc hni_lt hoom0 hinv hm hQ ⟨h1⟩
  by_cases hm_op : ocMidOp
      (u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * nodeIdx.toNat))
  · rcases hm_op with h2 | h3 | h4 | h5 | h6
    · exact oc_gen_mid1_wp pin Γ hRead hExtract hAnd hOr hni_lt hoom0 hinv hm hQ ⟨Or.inl h2⟩
    · exact oc_gen_mid1_wp pin Γ hRead hExtract hAnd hOr hni_lt hoom0 hinv hm hQ
        ⟨Or.inr (Or.inl h3)⟩
    · exact oc_gen_mid1_wp pin Γ hRead hExtract hAnd hOr hni_lt hoom0 hinv hm hQ
        ⟨Or.inr (Or.inr h4)⟩
    · exact oc_gen_mid2_wp pin Γ hRead hXor hAdd hni_lt hoom0 hinv hm hQ ⟨Or.inl h5⟩
    · exact oc_gen_mid2_wp pin Γ hRead hXor hAdd hni_lt hoom0 hinv hm hQ ⟨Or.inr h6⟩
  · exact oc_gen_hi_wp pin Γ hRead hNot hAppend hEq hUlt hGetLsbD hni_lt hoom0 hinv hm hQ
      ⟨⟨h0, h1, hm_op⟩⟩

/-- Unpinned WP soundness proof for `bv_eval_ops_core` against `bvEvalOpsCoreAtSpec`. -/
public theorem bv_eval_ops_core_at_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hExtract : Γ.Has "bv_blast_extract" bvBlastExtractSpec)
    (hAnd : Γ.Has "bv_blast_and" bvBlastAndSpec)
    (hOr : Γ.Has "bv_blast_or" bvBlastOrSpec)
    (hXor : Γ.Has "bv_blast_xor" bvBlastXorSpec)
    (hAdd : Γ.Has "bv_blast_add" bvBlastAddSpec)
    (hNot : Γ.Has "bv_blast_not" bvBlastNotSpec)
    (hAppend : Γ.Has "bv_blast_append" bvBlastAppendSpec)
    (hEq : Γ.Has "bv_blast_eq" bvBlastEqSpec)
    (hUlt : Γ.Has "bv_blast_ult" bvBlastUltSpec)
    (hGetLsbD : Γ.Has "bv_blast_get_lsb_d" bvBlastGetLsbDSpec) :
    bvEvalOpsCoreAtSpec.Le (Func.wp Γ bv_eval_ops_core_body) :=
  bv_eval_ops_core_gen_wp false Γ hRead hLitsAlloc hExtract hAnd hOr hXor hAdd hNot hAppend hEq
    hUlt hGetLsbD

/-- WP soundness proof for `bv_eval_ops_core` against `bvEvalOpsCoreSpec`. -/
public theorem bv_eval_ops_core_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec)
    (hExtract : Γ.Has "bv_blast_extract" bvBlastExtractSpec)
    (hAnd : Γ.Has "bv_blast_and" bvBlastAndSpec)
    (hOr : Γ.Has "bv_blast_or" bvBlastOrSpec)
    (hXor : Γ.Has "bv_blast_xor" bvBlastXorSpec)
    (hAdd : Γ.Has "bv_blast_add" bvBlastAddSpec)
    (hNot : Γ.Has "bv_blast_not" bvBlastNotSpec)
    (hAppend : Γ.Has "bv_blast_append" bvBlastAppendSpec)
    (hEq : Γ.Has "bv_blast_eq" bvBlastEqSpec)
    (hUlt : Γ.Has "bv_blast_ult" bvBlastUltSpec)
    (hGetLsbD : Γ.Has "bv_blast_get_lsb_d" bvBlastGetLsbDSpec) :
    bvEvalOpsCoreSpec.Le (Func.wp Γ bv_eval_ops_core_body) :=
  fun xs m Q X h =>
    bv_eval_ops_core_gen_wp true Γ hRead hLitsAlloc hExtract hAnd hOr hXor hAdd hNot hAppend hEq
      hUlt hGetLsbD xs m Q X (bvEvalSubSpec_le_genTrue xs m Q X h)

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
