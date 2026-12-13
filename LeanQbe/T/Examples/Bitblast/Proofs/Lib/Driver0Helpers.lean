/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.AC
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Core Evaluator Step & Loop Helpers (`Proofs.Lib.Driver0Helpers`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Lib

open Std Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

public abbrev BvEvalSubQGen (pin : Bool) (hp : BitVec 64)
    (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
    (vars : BinTree VarEntry) (cwords : BinTree Nat) (nodes : BinTree ProgNode)
    (prog : BVLogicalExpr) (hdr : BVHdrState) (g : Aig)
    (atomBases : List (BitVec 32)) (nodeIdx : BitVec 32) (R : Mem 64 → Prop)
    (Q : Post [.bool]) : Prop :=
  ∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig) (sliceOffs' : List (BitVec 32))
    (aigWords' : List (BitVec 64)) (htSlots' litsPool' : List (BitVec 32)) (m' : Mem 64),
    BVWorkspaceOkGen pin cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' →
    AigInv hdr' g' aigWords' htSlots' → g ≤ g' →
    hdr'.prog_ptr = progPtr →
    hdr'.n_cwords = hdr.n_cwords → hdr'.root_node = hdr.root_node →
    (ret = true → hdr'.oom = 0#32 ∧ BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog
      hdr' g' atomBases sliceOffs' aigWords' htSlots' litsPool' (nodeIdx.toNat + 1)) →
    (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr' atomBases sliceOffs' aigWords' htSlots' litsPool' ⋆ R) m' →
    Q (ret, ⟨⟩) m'

public abbrev BvEvalSubQ (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
    (vars : BinTree VarEntry) (cwords : BinTree Nat) (nodes : BinTree ProgNode)
    (prog : BVLogicalExpr) (hdr : BVHdrState) (g : Aig)
    (atomBases : List (BitVec 32)) (nodeIdx : BitVec 32) (R : Mem 64 → Prop)
    (Q : Post [.bool]) : Prop :=
  BvEvalSubQGen true cfg.work_base cfg progPtr progBytes vars cwords nodes prog hdr g
    atomBases nodeIdx R Q

@[expose] public def drv0VarInvAt (hp : BitVec 64)
    (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
    (hdr hdr1 : BVHdrState) (atomBases sliceOffs : List (BitVec 32))
    (aigWords : List (BitVec 64)) (htSlots litsPool : List (BitVec 32))
    (R : Mem 64 → Prop) (w a : Nat) (s : Nat × List (BitVec 32)) (ml : Mem 64) : Prop :=
  s.1 ≤ w ∧ s.2.length = cfg.lits_cap ∧
  (∀ p < hdr.lits_len.toNat, s.2.getD p 0#32 = litsPool.getD p 0#32) ∧
  (∀ p < s.1, s.2.getD (hdr.lits_len.toNat + p) 0#32 =
    BitVec.ofNat 32 (countAtoms progBytes a + p) <<< 1) ∧
  (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr1 atomBases sliceOffs aigWords
    htSlots s.2 ⋆ R) ml

@[expose] public def drv0ConstInvAt (hp : BitVec 64)
    (cfg : BVWorkspaceCfg) (progPtr : BitVec 64) (progBytes : List UInt8)
    (hdr hdr1 : BVHdrState) (atomBases sliceOffs : List (BitVec 32))
    (aigWords : List (BitVec 64)) (htSlots litsPool : List (BitVec 32))
    (R : Mem 64 → Prop) (w a : Nat) (s : Nat × BitVec 32 × List (BitVec 32))
    (ml : Mem 64) : Prop :=
  s.1 ≤ w ∧
  (0 < s.1 → s.2.1.toNat = u32At progBytes (cwordsOff cfg.n_vars + a + (s.1 - 1) / 32)) ∧
  s.2.2.length = cfg.lits_cap ∧
  (∀ p < hdr.lits_len.toNat, s.2.2.getD p 0#32 = litsPool.getD p 0#32) ∧
  (∀ p < s.1, s.2.2.getD (hdr.lits_len.toNat + p) 0#32 =
    BitVec.ofNat 32 (if (u32At progBytes
      (cwordsOff cfg.n_vars + a + p / 32)).testBit (p % 32) then 1 else 0)) ∧
  (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr1 atomBases sliceOffs aigWords
    htSlots s.2.2 ⋆ R) ml

public theorem drv0_lits_alloc_cond_ok {pin : Bool} {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {w : Nat} (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp) (hoom0 : hdr.oom = 0#32)
    (hl_cap : hdr.lits_len.toNat ≤ cfg.lits_cap) (hw_lt : w < 2 ^ 32)
    (hfit : w ≤ cfg.lits_cap - hdr.lits_len.toNat) :
    (hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (BitVec.ofNat 32 w).toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat) ∧
    ({ hdr with lits_len := hdr.lits_len + BitVec.ofNat 32 w } : BVHdrState).lits_len.toNat =
      hdr.lits_len.toNat + w := by
  have hc : hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (BitVec.ofNat 32 w).toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat := by
    rw [hok.hdr_lcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok.lcap_lt,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
    exact ⟨hoom0, hl_cap, hfit⟩
  have hlen :
      ({ hdr with lits_len := hdr.lits_len + BitVec.ofNat 32 w } : BVHdrState).lits_len.toNat =
        hdr.lits_len.toNat + w := by
    have := hok.lcap_lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt,
      Nat.mod_eq_of_lt (by omega : hdr.lits_len.toNat + w < 2 ^ 32)]
  exact ⟨hc, hlen⟩

public theorem drv0_lits_alloc_oom_cond {pin : Bool} {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {w : Nat} (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp) (hw_lt : w < 2 ^ 32)
    (hnot : ¬ w ≤ cfg.lits_cap - hdr.lits_len.toNat) :
    ¬ (hdr.oom = 0#32 ∧ hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
      (BitVec.ofNat 32 w).toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat) := by
  rw [hok.hdr_lcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok.lcap_lt,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  omega

public theorem drv0_var_step {progBytes : List UInt8} {cfg : BVWorkspaceCfg}
    {hdr hdr1 : BVHdrState} {ab lp0 lp : List (BitVec 32)} {a w j : Nat}
    (ha32 : (BitVec.ofNat 32 a).toNat < ab.length)
    (ha_idx_get : ab[(BitVec.ofNat 32 a).toNat]'ha32 = ab.getD a 0#32)
    (hab_eq : (ab.getD a 0#32).toNat = countAtoms progBytes a)
    (hl_cap : hdr.lits_len.toNat ≤ cfg.lits_cap) (hlcap_lt : cfg.lits_cap < 2 ^ 32)
    (hfit : w ≤ cfg.lits_cap - hdr.lits_len.toNat) (hj_lt : j < w) (hw_lt : w < 2 ^ 32)
    (hlp_len : lp.length = cfg.lits_cap)
    (hcnt_a1 : countAtoms progBytes (a + 1) ≤ countAtoms progBytes cfg.n_vars)
    (hw_var : u32At progBytes (8 + 2 * a + 1) = w)
    (hcnt_prev : countAtoms progBytes a + u32At progBytes (8 + 2 * a + 1) =
      countAtoms progBytes (a + 1))
    (hcnt_lt : countAtoms progBytes cfg.n_vars < bvDimacsBound)
    (hagree : ∀ p < hdr.lits_len.toNat, lp.getD p 0#32 = lp0.getD p 0#32)
    (hset : ∀ p < j, lp.getD (hdr.lits_len.toNat + p) 0#32 =
      BitVec.ofNat 32 (countAtoms progBytes a + p) <<< 1)
    (_hh1 : hdr1 = { hdr with lits_len := hdr.lits_len + BitVec.ofNat 32 w }) :
    (hdr.lits_len + BitVec.ofNat 32 j).toNat = hdr.lits_len.toNat + j ∧
    (hdr.lits_len + BitVec.ofNat 32 j).toNat < lp.length ∧
    BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) ∧
    (∀ p < hdr.lits_len.toNat,
      (lp.set (hdr.lits_len + BitVec.ofNat 32 j).toNat
        ((ab[(BitVec.ofNat 32 a).toNat]'ha32 + BitVec.ofNat 32 j) <<< (1 : Nat))).getD p 0#32 =
        lp0.getD p 0#32) ∧
    (∀ p < j + 1,
      (lp.set (hdr.lits_len + BitVec.ofNat 32 j).toNat
        ((ab[(BitVec.ofNat 32 a).toNat]'ha32 + BitVec.ofNat 32 j) <<< (1 : Nat))).getD
          (hdr.lits_len.toNat + p) 0#32 = BitVec.ofNat 32 (countAtoms progBytes a + p) <<< 1) := by
  have hj32 : j < 2 ^ 32 := Nat.lt_trans hj_lt hw_lt
  have hidx_eq : (hdr.lits_len + BitVec.ofNat 32 j).toNat = hdr.lits_len.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32,
      Nat.mod_eq_of_lt (by omega : hdr.lits_len.toNat + j < 2 ^ 32)]
  have hidx_lt : (hdr.lits_len + BitVec.ofNat 32 j).toNat < lp.length := by
    rw [hlp_len, hidx_eq]; omega
  have hj_eq32 : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hj32, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)]
  have hval : ((ab[(BitVec.ofNat 32 a).toNat]'ha32 + BitVec.ofNat 32 j) <<< (1 : Nat)) =
      BitVec.ofNat 32 (countAtoms progBytes a + j) <<< 1 := by
    unfold bvDimacsBound at hcnt_lt
    have hax : countAtoms progBytes a + j < 2 ^ 32 := by omega
    rw [ha_idx_get]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hab_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hj32, Nat.mod_eq_of_lt hax]
  refine ⟨hidx_eq, hidx_lt, hj_eq32, fun p hp_lt => ?_, fun p hp_lt => ?_⟩
  · rw [list_getD_set_ne (by omega)]; exact hagree p hp_lt
  · by_cases hpj : p = j
    · subst hpj; rw [hidx_eq, list_getD_set_self _ _ _ (by rw [hlp_len]; omega), hval]
    · rw [list_getD_set_ne (by omega)]; exact hset p (by omega)

public theorem drv0_var_post {pin : Bool} {hp : BitVec 64}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool lp : List (BitVec 32)} {nodeIdx : BitVec 32} {a w : Nat}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [.bool]}
    (hoom0 : hdr.oom = 0#32) (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (haig : AigInv hdr g aigWords htSlots)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hfit : w ≤ cfg.lits_cap - hdr.lits_len.toNat) (ha_nv : a < cfg.n_vars)
    (hw_var : u32At progBytes (8 + 2 * a + 1) = w)
    (hnd_var : nodes.get? nodeIdx.toNat = some (.bv w (.var (u32At progBytes (8 + 2 * a)))))
    (hh1 : hdr1 = { hdr with lits_len := hdr.lits_len + BitVec.ofNat 32 w })
    (hl1_len : hdr1.lits_len.toNat = hdr.lits_len.toNat + w)
    (hlp_len : lp.length = cfg.lits_cap)
    (hagree : ∀ p < hdr.lits_len.toNat, lp.getD p 0#32 = litsPool.getD p 0#32)
    (hset : ∀ p < w, lp.getD (hdr.lits_len.toNat + p) 0#32 =
      BitVec.ofNat 32 (countAtoms progBytes a + p) <<< 1)
    (hm_fin : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr1 atomBases
      (sliceOffs.set nodeIdx.toNat hdr.lits_len) aigWords htSlots lp ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  subst hh1
  have haig1 := aigInv_set_litsLen (hdr.lits_len + BitVec.ofNat 32 w) haig
  have hok1 := bvWorkspaceOk_set_litsLen (hdr.lits_len + BitVec.ofNat 32 w) hok
  have hok2 := BVWorkspaceOk.set_litsPool hlp_len
    (BVWorkspaceOk.set_sliceOffs nodeIdx.toNat hdr.lits_len hok1)
  have hcnt_n := hinv.parsed.valid.atoms_ok
  have hcnt_a1 : countAtoms progBytes (a + 1) ≠ 0 ∧
      countAtoms progBytes (a + 1) ≤ countAtoms progBytes cfg.n_vars :=
    countAtoms_mono_ne_zero (by omega : a + 1 ≤ cfg.n_vars) (hinv.nv_eq ▸ hcnt_n)
  have hcnt_prev := countAtoms_prev_ne_zero hcnt_a1.1
  have hcnt_lt := countAtoms_lt progBytes (u32At progBytes 2)
  have hl_cap' := hinv.lits_le_cap
  refine hQ true _ g (sliceOffs.set nodeIdx.toNat hdr.lits_len) aigWords htSlots lp _
    hok2 haig1 (Aig.extends_rfl g) hinv.prog_ptr_eq rfl rfl
    (fun _ => ⟨hoom0, ?_⟩) hm_fin
  refine blastEvalInv_step hoom0 hinv hok2 haig1 (Aig.extends_rfl g) hni_lt hinv.prog_ptr_eq
    rfl rfl (by rw [hl1_len]; omega) (by rw [hl1_len]; omega) hagree ?_
  refine nodeDenotes_set_bv hnd_var (by rw [hl1_len]; omega) (fun k hk => ?_)
    (fun assign => ?_) (by rw [hok.so_len]; exact hni_lt)
  · rw [hset k hk]
    have hlt_a := hcnt_lt; rw [← hinv.nv_eq] at hlt_a
    have hax : countAtoms progBytes a + k < 2 ^ 31 := by
      have := hcnt_prev.2.2; have := hcnt_a1.2; unfold bvDimacsBound at hlt_a; omega
    rw [bv32_shl1_atom_lsr1 hax, hinv.atoms_eq]
    have := hcnt_prev.2.2; have := hcnt_a1.2; omega
  · have hk' : hdr.lits_len.toNat + w ≤ lp.length := by rw [hlp_len]; omega
    rw [sliceDenotes_iff hk']; intro k hk
    have hlt_a2 := hcnt_lt; rw [← hinv.nv_eq] at hlt_a2
    rw [hset k hk, evalLit_shl1_atom g _ (by
      have := hcnt_prev.2.2; have := hcnt_a1.2; unfold bvDimacsBound at hlt_a2; omega)]
    have ha_bound : 1 ≤ countAtoms progBytes a + k ∧ countAtoms progBytes a + k ≤ g.A := by
      have := countAtoms_pos_of_ne_zero (hinv.nv_eq ▸ hcnt_n)
      have hpos_a := countAtoms_mono_ne_zero (Nat.zero_le a) hcnt_prev.1
      simp only [countAtoms] at hpos_a
      have := hcnt_prev.2.2; have := hcnt_a1.2; rw [hinv.atoms_eq]; omega
    rw [Aig.evalNode_atom g _ ha_bound.1 ha_bound.2,
      atomAssign_eq hcnt_n (hinv.nv_eq ▸ ha_nv) (by omega), bvExpr_var_getLsbD _ assign hk]

public theorem drv0_const_step_set {pin : Bool} {progBytes : List UInt8} {cfg : BVWorkspaceCfg}
    {hdr : BVHdrState} {ab so lp0 lp : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht : List (BitVec 32)} {a w j : Nat} {cw' : BitVec 32}
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp0)
    (hl_cap : hdr.lits_len.toNat ≤ cfg.lits_cap)
    (hfit : w ≤ cfg.lits_cap - hdr.lits_len.toNat) (hj_lt : j < w) (hw_lt : w < 2 ^ 32)
    (hlp_len : lp.length = cfg.lits_cap)
    (hcw'_eq : cw'.toNat = u32At progBytes (cwordsOff cfg.n_vars + a + j / 32))
    (hagree : ∀ p < hdr.lits_len.toNat, lp.getD p 0#32 = lp0.getD p 0#32)
    (hset : ∀ p < j, lp.getD (hdr.lits_len.toNat + p) 0#32 =
      BitVec.ofNat 32 (if (u32At progBytes
        (cwordsOff cfg.n_vars + a + p / 32)).testBit (p % 32) then 1 else 0)) :
    (hdr.lits_len + BitVec.ofNat 32 j).toNat = hdr.lits_len.toNat + j ∧
    (hdr.lits_len + BitVec.ofNat 32 j).toNat < lp.length ∧
    BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) ∧
    (0 < j + 1 → cw'.toNat = u32At progBytes (cwordsOff cfg.n_vars + a + (j + 1 - 1) / 32)) ∧
    (∀ p < hdr.lits_len.toNat,
      (lp.set (hdr.lits_len + BitVec.ofNat 32 j).toNat
        ((cw' >>> ((BitVec.ofNat 32 j &&& 31).toNat % 32)) &&& 1)).getD p 0#32 =
        lp0.getD p 0#32) ∧
    (∀ p < j + 1,
      (lp.set (hdr.lits_len + BitVec.ofNat 32 j).toNat
        ((cw' >>> ((BitVec.ofNat 32 j &&& 31).toNat % 32)) &&& 1)).getD
          (hdr.lits_len.toNat + p) 0#32 = BitVec.ofNat 32 (if (u32At progBytes
            (cwordsOff cfg.n_vars + a + p / 32)).testBit (p % 32) then 1 else 0)) := by
  have hj32 : j < 2 ^ 32 := Nat.lt_trans hj_lt hw_lt
  have := hok.lcap_lt
  have hidx_eq : (hdr.lits_len + BitVec.ofNat 32 j).toNat = hdr.lits_len.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32,
      Nat.mod_eq_of_lt (by omega : hdr.lits_len.toNat + j < 2 ^ 32)]
  have hidx_lt : (hdr.lits_len + BitVec.ofNat 32 j).toNat < lp.length := by
    rw [hlp_len, hidx_eq]; omega
  have hj_eq32 : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hj32, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 32)]
  have hsh_eq : (BitVec.ofNat 32 j &&& 31).toNat % 32 = j % 32 := by
    change (BitVec.ofNat 32 j &&& 31#32).toNat % 32 = j % 32
    rw [bv32_and31_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32, Nat.mod_mod]
  have hlitv : ((cw' >>> ((BitVec.ofNat 32 j &&& 31).toNat % 32)) &&& 1) =
      BitVec.ofNat 32 (if (u32At progBytes
        (cwordsOff cfg.n_vars + a + j / 32)).testBit (j % 32) then 1 else 0) := by
    rw [hsh_eq]; change ((cw' >>> (j % 32)) &&& 1#32) = _; rw [bv32_bit_word, hcw'_eq]
  refine ⟨hidx_eq, hidx_lt, hj_eq32, fun _ => ?_, fun p hp_lt => ?_, fun p hp_lt => ?_⟩
  · have hdiv_eq : (j + 1 - 1) / 32 = j / 32 := by omega
    rw [hdiv_eq]; exact hcw'_eq
  · rw [list_getD_set_ne (by omega)]; exact hagree p hp_lt
  · by_cases hpj : p = j
    · subst hpj; rw [hidx_eq, list_getD_set_self _ _ _ (by rw [hlp_len]; omega), hlitv]
    · rw [list_getD_set_ne (by omega)]; exact hset p (by omega)

public theorem drv0_const_read_idx {pin : Bool} {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {hdr : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {nodeIdx : BitVec 32} {a w j : Nat}
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp) (ha_lt : a < 4294967296)
    (hj_lt : j < w) (hw_lt : w < 4294967296)
    (hcw_bd : 0 < (w + 31) / 32 → a + (w + 31) / 32 ≤ u32At progBytes 4) :
    ((8 : BitVec 64) + (hdr.n_vars.setWidth 64 <<< 1) + (BitVec.ofNat 32 a).setWidth 64 +
        (BitVec.ofNat 32 j >>> 5).setWidth 64).toNat = cwordsOff cfg.n_vars + a + j / 32 ∧
    4 * (((8 : BitVec 64) + (hdr.n_vars.setWidth 64 <<< 1) + (BitVec.ofNat 32 a).setWidth 64 +
        (BitVec.ofNat 32 j >>> 5).setWidth 64).toNat + 1) ≤ progBytes.length := by
  have hj32 : j < 2 ^ 32 := Nat.lt_trans hj_lt hw_lt
  have hnw_pos : 0 < (w + 31) / 32 := by omega
  have hac_bd := hcw_bd hnw_pos
  have hjdiv_lt : j / 32 < (w + 31) / 32 := by omega
  have htot := hinv.parsed.valid.total_len
  have hnv_eq : hdr.n_vars = BitVec.ofNat 32 cfg.n_vars := hok.hdr_nv
  have hnv_lt := hok.nv_lt
  have hlsr : (BitVec.ofNat 32 j >>> 5).toNat = j / 32 := by
    rw [bv32_lsr5_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj32]
  have heq : ((8 : BitVec 64) + (hdr.n_vars.setWidth 64 <<< 1) + (BitVec.ofNat 32 a).setWidth 64 +
      (BitVec.ofNat 32 j >>> 5).setWidth 64).toNat = cwordsOff cfg.n_vars + a + j / 32 := by
    unfold cwordsOff
    have hn64 : (hdr.n_vars.setWidth 64 <<< 1).toNat = 2 * cfg.n_vars := by
      rw [hnv_eq, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt hnv_lt,
        Nat.mod_eq_of_lt (by omega : cfg.n_vars < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cfg.n_vars * 2 < 2 ^ 64)]; omega
    have ha64 : ((BitVec.ofNat 32 a).setWidth 64).toNat = a := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    have hj64 : ((BitVec.ofNat 32 j >>> 5).setWidth 64).toNat = j / 32 := by
      rw [BitVec.toNat_setWidth, hlsr, Nat.mod_eq_of_lt (by omega : j / 32 < 2 ^ 64)]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      show (8 : BitVec 64).toNat = 8 from rfl, hn64, ha64, hj64,
      Nat.mod_eq_of_lt (by omega : 8 + 2 * cfg.n_vars < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + 2 * cfg.n_vars + a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 + 2 * cfg.n_vars + a + j / 32 < 2 ^ 64)]
  refine ⟨heq, ?_⟩
  rw [heq]
  have htot' := htot
  rw [← hinv.nv_eq, ← hinv.nn_eq] at htot'
  unfold cwordsOff; omega

public theorem drv0_const_post {pin : Bool} {hp : BitVec 64}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr hdr1 : BVHdrState} {g : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool lp : List (BitVec 32)} {nodeIdx : BitVec 32} {a w : Nat}
    {val : BitVec w} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [.bool]}
    (hoom0 : hdr.oom = 0#32) (hni_lt : nodeIdx.toNat < cfg.n_nodes)
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (haig : AigInv hdr g aigWords htSlots)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hfit : w ≤ cfg.lits_cap - hdr.lits_len.toNat)
    (hconst_bits : ∀ k < w, val.getLsbD k =
      (u32At progBytes (cwordsOff cfg.n_vars + a + k / 32)).testBit (k % 32))
    (hnd_const : nodes.get? nodeIdx.toNat = some (.bv w (.const val)))
    (hh1 : hdr1 = { hdr with lits_len := hdr.lits_len + BitVec.ofNat 32 w })
    (hl1_len : hdr1.lits_len.toNat = hdr.lits_len.toNat + w)
    (hlp_len : lp.length = cfg.lits_cap)
    (hagree : ∀ p < hdr.lits_len.toNat, lp.getD p 0#32 = litsPool.getD p 0#32)
    (hset : ∀ p < w, lp.getD (hdr.lits_len.toNat + p) 0#32 =
      BitVec.ofNat 32 (if (u32At progBytes
        (cwordsOff cfg.n_vars + a + p / 32)).testBit (p % 32) then 1 else 0))
    (hm_fin : (bytes progPtr progBytes ⋆ bvBlastMemAt hp cfg hdr1 atomBases
      (sliceOffs.set nodeIdx.toNat hdr.lits_len) aigWords htSlots lp ⋆ R) m')
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases nodeIdx R Q) :
    Q (true, ⟨⟩) m' := by
  subst hh1
  have haig1 := aigInv_set_litsLen (hdr.lits_len + BitVec.ofNat 32 w) haig
  have hok1 := bvWorkspaceOk_set_litsLen (hdr.lits_len + BitVec.ofNat 32 w) hok
  have hok2 := BVWorkspaceOk.set_litsPool hlp_len
    (BVWorkspaceOk.set_sliceOffs nodeIdx.toNat hdr.lits_len hok1)
  have hl_cap' := hinv.lits_le_cap
  refine hQ true _ g (sliceOffs.set nodeIdx.toNat hdr.lits_len) aigWords htSlots lp _
    hok2 haig1 (Aig.extends_rfl g) hinv.prog_ptr_eq rfl rfl
    (fun _ => ⟨hoom0, ?_⟩) hm_fin
  refine blastEvalInv_step hoom0 hinv hok2 haig1 (Aig.extends_rfl g) hni_lt hinv.prog_ptr_eq
    rfl rfl (by rw [hl1_len]; omega) (by rw [hl1_len]; omega) hagree ?_
  refine nodeDenotes_set_bv hnd_const (by rw [hl1_len]; omega) (fun k hk => ?_)
    (fun assign => ?_) (by rw [hok.so_len]; exact hni_lt)
  · rw [hset k hk]
    cases ((u32At progBytes (cwordsOff cfg.n_vars + a + k / 32)).testBit (k % 32)) <;>
      (simp; omega)
  · have hk' : hdr.lits_len.toNat + w ≤ lp.length := by rw [hlp_len]; omega
    rw [sliceDenotes_iff hk']; intro k hk
    rw [hset k hk, evalLit_bit01 g (atomAssign progBytes assign), ← hconst_bits k hk]; rfl

public theorem drv0_node_width_read {pin : Bool} {progBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {hdr : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {nodeIdx : BitVec 32} {a : Nat}
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      ab so aw ht lp nodeIdx.toNat)
    (hok : BVWorkspaceOkGen pin cfg hdr ab so aw ht lp) (ha_lt : a < 4294967296)
    (ha_lt_ni : a < nodeIdx.toNat) (hni_lt : nodeIdx.toNat < cfg.n_nodes) :
    (((8 : BitVec 64) + (hdr.n_vars.setWidth 64 <<< 1) + hdr.n_cwords.setWidth 64) +
        (BitVec.ofNat 32 a).setWidth 64 * 5 + 1).toNat =
      nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * a + 1 ∧
    4 * ((((8 : BitVec 64) + (hdr.n_vars.setWidth 64 <<< 1) + hdr.n_cwords.setWidth 64) +
        (BitVec.ofNat 32 a).setWidth 64 * 5 + 1).toNat + 1) ≤ progBytes.length := by
  have ha_nw := drv_node_word_ok hinv.parsed hinv.nv_eq hinv.nn_eq hinv.nc_eq hok.hdr_nv hok.nv_lt
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; omega :
      (BitVec.ofNat 32 a).toNat < cfg.n_nodes)
    1#64 1 rfl (by decide)
  have hew_idx : (((8 : BitVec 64) + (hdr.n_vars.setWidth 64 <<< 1) + hdr.n_cwords.setWidth 64) +
      (BitVec.ofNat 32 a).setWidth 64 * 5 + 1).toNat =
      nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * a + 1 := by
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt] using ha_nw.1
  exact ⟨hew_idx, ha_nw.2⟩

public theorem blast_hdr_left {hp : BitVec 64} {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {progPtr : BitVec 64} {progBytes : List UInt8}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m) :
    (bvHdrMem hp hdr ⋆ (bytes progPtr progBytes ⋆
      (array (t := i32) (cfg.work_base + 128) atomBases ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
      array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes)) sliceOffs ⋆
      region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
        (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
      array64 cfg.aig_ptr aigWords ⋆ array (t := i32) cfg.ht_ptr htSlots ⋆
      array (t := i32) cfg.lits_ptr litsPool ⋆
      region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
        (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ R))) m := by
  rw [bvBlastMemAt_hdr_left] at hm; fperm hm

public theorem drv0_oom_close {pin : Bool} {hp : BitVec 64}
    {cfg : BVWorkspaceCfg} {progPtr : BitVec 64} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr : BVHdrState} {g : Aig}
    {atomBases sliceOffs : List (BitVec 32)} {aigWords : List (BitVec 64)}
    {htSlots litsPool : List (BitVec 32)} {nodeIdx : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [.bool]}
    (hok : BVWorkspaceOkGen pin cfg hdr atomBases sliceOffs aigWords htSlots litsPool)
    (haig : AigInv hdr g aigWords htSlots)
    (hinv : BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases sliceOffs aigWords htSlots litsPool nodeIdx.toNat)
    (hm1 : (bytes progPtr progBytes ⋆
      bvBlastMemAt hp cfg { hdr with oom := 1#32 } atomBases sliceOffs aigWords htSlots litsPool ⋆
        R) m1)
    (hQ : BvEvalSubQGen pin hp cfg progPtr progBytes vars cwords nodes prog hdr g
      atomBases nodeIdx R Q) :
    Q (false, ⟨⟩) m1 :=
  hQ false { hdr with oom := 1#32 } g sliceOffs aigWords htSlots litsPool m1
    (bvWorkspaceOk_set_oom 1#32 hok) (aigInv_set_oom 1#32 haig) (Aig.extends_rfl g)
    hinv.prog_ptr_eq rfl rfl (fun hf => absurd hf Bool.false_ne_true) hm1

end LeanQbe.T.Examples.Bitblast.Proofs.Lib
