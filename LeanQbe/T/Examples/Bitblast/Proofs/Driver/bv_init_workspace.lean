/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_init_workspace
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_count_atoms
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_init
public import LeanQbe.T.Examples.Bitblast.Src.Driver
public import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# WP Soundness Proof for `bv_init_workspace` (`Proofs.Driver.bv_init_workspace`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_init_workspace` against `bvInitWorkspaceSpec`,
including `bvInitFitsCond` sufficiency, `ht_slots` budget loop, region partitioning into
`bvBlastMem`, `atom_base` prefix-sum initialization, and `bv_aig_init` handoff into
`BlastEvalInv ... 0`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

open scoped LeanQbe.T.C0Grind

c0_subexpr! initHtLoopSub from bv_init_workspace_body at
  [letSkip 1, jnzF, callSkip 5, letSkip 1, jnzF, letSkip 17, jnzF, letSkip 2, jnzF,
   letSkip 3, body 0, letSkip 2, jnzF, letSkip 4, group]

c0_subexpr! initAfterHtLoopSub from bv_init_workspace_body at
  [letSkip 1, jnzF, callSkip 5, letSkip 1, jnzF, letSkip 17, jnzF, letSkip 2, jnzF,
   letSkip 3, body 0, letSkip 2, jnzF, letSkip 4, body 0, body 0]

c0_subexpr! initAfterLcapSub from bv_init_workspace_body at
  [letSkip 1, jnzF, callSkip 5, letSkip 1, jnzF, letSkip 17, jnzF, letSkip 2, jnzF,
   letSkip 3, body 0, letSkip 2, jnzF, letSkip 4, body 0, body 0,
   letSkip 4, jnzF, letSkip 7, body 0]

/-! ## 1. Pure BitVec / Alignment / Workspace Partition Helpers -/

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

private theorem bv64_sub_of_le_bv {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    a - b = BitVec.ofNat 64 (a.toNat - b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.isLt)]

private theorem bv64_ofNat_sub1_bv {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [bv64_sub_of_le_bv (by rw [hn, h1]; exact hpos), hn, h1]

private theorem bv64_ofNat_sw32 {n : Nat} (hlt : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by c0_grind : n < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem spec_align8_ge (n : Nat) : n ≤ Spec.align8 n := by
  unfold Spec.align8; c0_grind

private theorem align8_lt_of_u32 (x : Nat) (hx : x < 2 ^ 32) :
    Spec.align8 (4 * x) < 2 ^ 35 := by
  unfold Spec.align8; c0_grind

private theorem bv64_align8_u32 (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< 2 + 7#64 &&& ~~~7#64).toNat =
      Spec.align8 (4 * x) := by
  let w : BitVec 64 := BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< 2 + 7#64
  have hw_and : w &&& ~~~7#64 = (w >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hm : (~~~7#64 : BitVec 64).getLsbD i = decide (3 ≤ i) := by revert i; decide
    rw [hm]
    by_cases h3 : i < 3
    · simp [h3, show ¬ 3 ≤ i by c0_grind]
    · simp [show 3 ≤ i by c0_grind, hi, h3]
  have hw_nat : w.toNat = 4 * x + 7 := by
    dsimp only [w]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, show (7#64 : BitVec 64).toNat = 7 from rfl,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by c0_grind : x < 2 ^ 64),
      Nat.mod_eq_of_lt (by c0_grind : x * 2 ^ 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by c0_grind : x * 4 + 7 < 2 ^ 64)]
    c0_grind
  rw [hw_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 3 = 8 from rfl, hw_nat,
    Nat.mod_eq_of_lt (by c0_grind : (4 * x + 7) / 8 * 8 < 2 ^ 64)]
  unfold Spec.align8; c0_grind

private theorem bv64_align8_bv (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
      ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (Spec.align8 (4 * x)) := by
  have ha := align8_lt_of_u32 x hx
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.setWidth 64 (BitVec.ofNat 32 x) <<< OfNat.ofNat 2 + (7 : BitVec 64) &&&
      ~~~(7 : BitVec 64)).toNat = Spec.align8 (4 * x) from bv64_align8_u32 x hx,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind : Spec.align8 (4 * x) < 2 ^ 64)]

private theorem bv64_ofNat_ushr5 (rem : Nat) (hrem : rem < 2 ^ 64) :
    BitVec.ofNat 64 rem >>> OfNat.ofNat 5 = BitVec.ofNat 64 (rem / 32) := by
  apply BitVec.eq_of_toNat_eq; wnf; rfl

private theorem bv64_ofNat_ushr2 (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> OfNat.ofNat 2 = BitVec.ofNat 64 (x / 4) := by
  apply BitVec.eq_of_toNat_eq; wnf; rfl

private theorem bv64_ofNat_ushr1 (x : Nat) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> OfNat.ofNat 1 = BitVec.ofNat 64 (x / 2) := by
  apply BitVec.eq_of_toNat_eq; wnf; rfl

private theorem bv64_ofNat_shl1 (x : Nat) (hx : x < 2 ^ 30) :
    BitVec.ofNat 64 x <<< OfNat.ofNat 1 = BitVec.ofNat 64 (2 * x) := by
  apply BitVec.eq_of_toNat_eq; wnf; rfl

private theorem bv64_ofNat_shl2 (x : Nat) (hx : 4 * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< OfNat.ofNat 2 = BitVec.ofNat 64 (4 * x) := by
  apply BitVec.eq_of_toNat_eq; wnf; rfl

private theorem bv64_ofNat_shl3 (x : Nat) (hx : 8 * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< OfNat.ofNat 3 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq; wnf; rfl

private theorem bv64_shl3_toNat (x : Nat) (hx : 8 * x < 2 ^ 64) :
    (BitVec.ofNat 64 x <<< OfNat.ofNat 3).toNat = 8 * x := by
  wnf; rfl

private theorem bv_init_litsB_bv (wb avail : BitVec 64) (fixed ac s : Nat)
    (hwb : wb.toNat + avail.toNat < 2 ^ 64)
    (hrem : fixed + 64 ≤ avail.toNat)
    (hle : 8 * ac + 4 * s ≤ avail.toNat - fixed) :
    (wb + avail) -
      (wb + BitVec.ofNat 64 fixed + BitVec.ofNat 64 (8 * ac) + BitVec.ofNat 64 (4 * s)) =
    BitVec.ofNat 64 (avail.toNat - fixed - (8 * ac + 4 * s)) := by
  have hwe_nat : (wb + avail).toNat = wb.toNat + avail.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwb]
  have hlp_nat : (wb + BitVec.ofNat 64 fixed + BitVec.ofNat 64 (8 * ac) +
      BitVec.ofNat 64 (4 * s)).toNat = wb.toNat + fixed + 8 * ac + 4 * s := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind),
      Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind),
      Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]
  rw [bv64_sub_of_le_bv (by rw [hwe_nat, hlp_nat]; c0_grind), hwe_nat, hlp_nat]
  congr 1; c0_grind

private theorem drv_init_ab_step {progBytes : List UInt8} {nv k : Nat} {ab : List (BitVec 32)}
    (htot : progBytes.length = 4 * (8 + 2 * nv + u32At progBytes 4 + 5 * u32At progBytes 3))
    (hatoms : countAtoms progBytes nv ≠ 0) (hk_lt : k < nv) (hnv_lt : nv < 2 ^ 32)
    (hcnt_lt : countAtoms progBytes nv < bvDimacsBound) (hab_len : ab.length = nv)
    (hpref : ∀ p < k, (ab.getD p 0#32).toNat = countAtoms progBytes p) :
    4 * (8 + 2 * k + 1 + 1) ≤ progBytes.length ∧
    ((8 : BitVec 64) + ((BitVec.ofNat 32 k).setWidth 64 <<< OfNat.ofNat 1) +
      (1 : BitVec 64)).toNat = 8 + 2 * k + 1 ∧
    BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) ∧
    (BitVec.ofNat 32 (countAtoms progBytes k) + BitVec.ofNat 32 (u32At progBytes (8 + 2 * k + 1)) =
      BitVec.ofNat 32 (countAtoms progBytes (k + 1))) ∧
    (∀ p < k + 1,
      ((ab.set k (BitVec.ofNat 32 (countAtoms progBytes k))).getD p 0#32).toNat =
        countAtoms progBytes p) := by
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk_lt hnv_lt
  have hk1_32 : k + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hk_lt hnv_lt
  have hcnt_k1 := countAtoms_mono_ne_zero (k := k + 1) hk_lt hatoms
  have hcnt_k := countAtoms_prev_ne_zero hcnt_k1.1
  have hvw_lt : u32At progBytes (8 + 2 * k + 1) < 2 ^ 32 := u32At_lt progBytes (8 + 2 * k + 1)
  unfold u32Bound at hvw_lt; unfold bvDimacsBound at hcnt_lt
  have _ := hcnt_k1.2; have _ := hcnt_k.2.2
  refine ⟨by c0_grind,
    by wnf; simp only [show (2 ^ OfNat.ofNat 1 : Nat) = 2 from rfl] at *; try c0_grind,
    by apply BitVec.eq_of_toNat_eq; wnf; try c0_grind,
    by apply BitVec.eq_of_toNat_eq; wnf; try c0_grind, fun p hp_lt => ?_⟩
  by_cases hpk : p = k
  · subst hpk; rw [list_getD_set_self _ _ _ (by rw [hab_len]; exact hk_lt), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by c0_grind)]
  · rw [list_getD_set_ne (Ne.symm hpk)]; exact hpref p (by c0_grind)

/-! ## 2. `bv_init_workspace_wp` -/

private theorem bv_init_post_aigInit_join {cfg : BVWorkspaceCfg} {hdr1 : BVHdrState}
    {workBase avail progPtr : BitVec 64} {progBytes initBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {ab so0 lp0 : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    {ac s lcap atomB sliceB litsB rem fixed : Nat}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwb_fit : workBase.toNat + avail.toNat < 2 ^ 64) (hinit_len : initBytes.length = avail.toNat)
    (_hrem_ge : fixed + 64 ≤ avail.toNat) (_haig_ht_le : 8 * ac + 4 * s ≤ rem)
    (hrem_eq : rem = avail.toNat - fixed) (hfix_eq : fixed = 128 + atomB + sliceB)
    (hcfg_eq : cfg = BVWorkspaceCfg.mk workBase avail.toNat (u32At progBytes 2)
      (u32At progBytes 3) ac s lcap atomB sliceB
      (workBase + BitVec.ofNat 64 (128 + atomB + sliceB))
      (workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac))
      (workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac) +
        BitVec.ofNat 64 (4 * s)) litsB)
    (hcfg_tot : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap +
      4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail)
    (hab_def : atomB = align8 (4 * cfg.n_vars)) (hsb_def : sliceB = align8 (4 * cfg.n_nodes))
    (hlb_def : litsB = rem - (8 * ac + 4 * s)) (hlc_fit : 4 * lcap ≤ litsB)
    (hlc_eq : lcap = min (litsB / 4) 0xFFFFFFFE)
    (hac_eq : ac = min ((avail.toNat - fixed) / 32) (bvDimacsBound - 1))
    (hs_exit : s = bvInitHtSlotsLoop rem 1)
    (hnv_lt : cfg.n_vars < 2 ^ 32) (hnn_lt : cfg.n_nodes < 2 ^ 32)
    (hnc_lt : u32At progBytes 4 < 2 ^ 32) (hrt_lt : u32At progBytes 5 < 2 ^ 32)
    (hac_lt : ac < bvDimacsBound) (hs_pos : 0 < s) (hs_le : s ≤ 2 ^ 30) (hlc_32 : lcap < 2 ^ 32)
    (hcnt_pos : 1 ≤ countAtoms progBytes cfg.n_vars)
    (hcnt_lt : countAtoms progBytes cfg.n_vars < bvDimacsBound)
    (hcnt_64 : countAtoms progBytes cfg.n_vars < 2 ^ 64)
    (hnum_lt : countAtoms progBytes cfg.n_vars - 1 < ac)
    (hab_len : ab.length = cfg.n_vars) (hso0_len : so0.length = cfg.n_nodes)
    (hlp0_len : lp0.length = lcap)
    (hpref : ∀ k < cfg.n_vars, (ab.getD k 0#32).toNat = countAtoms progBytes k)
    (hwe_eq : workBase + avail = cfg.work_base + BitVec.ofNat 64 cfg.avail)
    (h1_wb : hdr1.work_base = cfg.work_base) (h1_we : hdr1.work_end = workBase + avail)
    (h1_pp : hdr1.prog_ptr = progPtr) (h1_ab : hdr1.atom_base_ptr = cfg.work_base + 128)
    (h1_so : hdr1.slice_off_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
    (h1_lp : hdr1.lits_ptr = cfg.lits_ptr) (h1_nv : hdr1.n_vars = BitVec.ofNat 32 cfg.n_vars)
    (h1_nn : hdr1.n_nodes = BitVec.ofNat 32 cfg.n_nodes)
    (h1_nc : hdr1.n_cwords = BitVec.ofNat 32 (u32At progBytes 4))
    (h1_rt : hdr1.root_node = BitVec.ofNat 32 (u32At progBytes 5))
    (h1_lc : hdr1.lits_cap = BitVec.ofNat 32 lcap) (h1_ll : hdr1.lits_len = 0#32)
    (h1_mp : hdr1.marks_ptr = 0#64) (h1_ds : hdr1.dimacs_start = 0#64)
    (h1_dl : hdr1.dimacs_len = 0#32)
    (hso_bs : bytesOf (t := i32) so0 = (initBytes.drop (128 + atomB)).take (4 * cfg.n_nodes))
    (hlp_bs : bytesOf (t := i32) lp0 =
      (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s)).take (4 * lcap))
    (hm' : (bvHdrMem cfg.work_base { hdr1 with
        aig_ptr := cfg.aig_ptr,
        aig_cap := BitVec.ofNat 32 ac,
        ht_ptr := cfg.ht_ptr,
        ht_mask := BitVec.ofNat 32 (s - 1),
        num_atoms := BitVec.ofNat 32 (countAtoms progBytes cfg.n_vars - 1),
        aig_len := BitVec.ofNat 32 (countAtoms progBytes cfg.n_vars - 1) + 1#32,
        oom := 0#32 } ⋆
      array (t := i32) cfg.ht_ptr
        (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) ⋆
      bytes cfg.aig_ptr ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)) ⋆
      bytes progPtr progBytes ⋆
      array (t := i32) (cfg.work_base + 128) ab ⋆
      bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
        ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)) ⋆
      array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
      bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
        ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)) ⋆
      array (t := i32) cfg.lits_ptr lp0 ⋆
      bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
        (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)) ⋆ R) m') :
    ∃ (hdr2 : BVHdrState) (aw : List (BitVec 64)),
      hdr2.oom = 0#32 ∧
      BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr2
        ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
        ab so0 aw (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) lp0 0 ∧
      (bytes progPtr progBytes ⋆
        bvBlastMem cfg hdr2 ab so0 aw
          (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) lp0 ⋆ R) m' ∧
      bvInitCfgExact progBytes avail.toNat cfg hdr2 ∧
      (bytes progPtr progBytes ⋆ bvHdrMem workBase hdr2 ⋆
        bytes (workBase + 128#64) (bvInitOutDataBytes progBytes avail.toNat initBytes) ⋆ R) m' := by
  cases hcfg_eq; dsimp only at *
  let cfg : BVWorkspaceCfg := BVWorkspaceCfg.mk workBase avail.toNat (u32At progBytes 2)
    (u32At progBytes 3) ac s lcap atomB sliceB
    (workBase + BitVec.ofNat 64 (128 + atomB + sliceB))
    (workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac))
    (workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac) +
      BitVec.ofNat 64 (4 * s))
    litsB
  let hdr2 : BVHdrState :=
    { hdr1 with
      aig_ptr := cfg.aig_ptr
      aig_cap := BitVec.ofNat 32 ac
      ht_ptr := cfg.ht_ptr
      ht_mask := BitVec.ofNat 32 (s - 1)
      num_atoms := BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1)
      aig_len := BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1) + 1#32
      oom := 0#32 }
  let hdrAi : BVHdrState :=
    { hdr1 with
      aig_ptr := cfg.aig_ptr
      aig_cap := (BitVec.ofNat 64 ac).setWidth 32
      ht_ptr := cfg.ht_ptr
      ht_mask := BitVec.ofNat 32 (s - 1)
      num_atoms := (BitVec.ofNat 64 (countAtoms progBytes
        (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32
      aig_len := (BitVec.ofNat 64 (countAtoms progBytes
        (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32 + 1#32
      oom := 0#32 }
  let htRep := List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32
  have hm_aig : (bytes cfg.aig_ptr ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)) ⋆
      (bvHdrMem cfg.work_base hdr2 ⋆ array (t := i32) cfg.ht_ptr htRep ⋆
       bytes progPtr progBytes ⋆ array (t := i32) (cfg.work_base + 128) ab ⋆
       bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
         ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)) ⋆
       array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
       bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
         ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)) ⋆
       array (t := i32) cfg.lits_ptr lp0 ⋆
       bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
         (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)) ⋆ R)) m' := by
    framecalc using hm'
  clear hm'
  have hlen_aw : ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)).length = 8 * ac :=
    List.length_take_of_le (by simp only [List.length_drop, hinit_len]; c0_grind)
  obtain ⟨aw, haw_ex⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    bytes_to_array64 ac hlen_aw (by unfold bvDimacsBound at hac_lt; c0_grind) h) hm_aig)
  clear hm_aig
  obtain ⟨haw_len, haw_ex⟩ := sep_pure_l.mp haw_ex
  obtain ⟨haw_bs, hm_aw⟩ := sep_pure_l.mp haw_ex
  have hlen_ap :
      ((initBytes.drop (128 + 4 * cfg.n_vars)).take (atomB - 4 * cfg.n_vars)).length =
        atomB - 4 * cfg.n_vars :=
    List.length_take_of_le (by simp only [List.length_drop, hinit_len]; c0_grind)
  have hlen_sp :
      ((initBytes.drop (128 + atomB + 4 * cfg.n_nodes)).take (sliceB - 4 * cfg.n_nodes)).length =
        sliceB - 4 * cfg.n_nodes :=
    List.length_take_of_le (by simp only [List.length_drop, hinit_len]; c0_grind)
  have hlen_lp :
      (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)).length =
        litsB - 4 * lcap := by rw [List.length_drop, hinit_len]; c0_grind
  have hac_sw : (BitVec.ofNat 64 ac).setWidth 32 = BitVec.ofNat 32 ac :=
    bv64_ofNat_sw32 (by unfold bvDimacsBound at hac_lt; c0_grind)
  have hnum_sw : (BitVec.ofNat 64 (countAtoms progBytes
        (BitVec.ofNat 32 (u32At progBytes 2)).toNat) - 1).setWidth 32 =
      BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1) := by
    rw [show (BitVec.ofNat 32 (u32At progBytes 2)).toNat = u32At progBytes 2 from by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv_lt]]
    rw [bv64_ofNat_sub1_bv hcnt_pos hcnt_64]
    exact bv64_ofNat_sw32 (by unfold bvDimacsBound at hcnt_lt; c0_grind)
  have hhdr_eq : hdrAi = hdr2 := by dsimp only [hdrAi, hdr2]; rw [hac_sw, hnum_sw]
  have hm_reg : ((bvHdrMem cfg.work_base hdrAi ⋆ array (t := i32) cfg.ht_ptr htRep) ⋆
      (bytes progPtr progBytes ⋆
        array (t := i32) (cfg.work_base + 128) ab ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
          (atomB - 4 * cfg.n_vars) ⋆
        array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
        region (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * cfg.n_nodes))
          (sliceB - 4 * cfg.n_nodes) ⋆
        array64 cfg.aig_ptr aw ⋆ array (t := i32) cfg.lits_ptr lp0 ⋆
        region (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap)) (litsB - 4 * lcap) ⋆ R)) m' := by
    rw [hhdr_eq]; framecalc using hm_aw
  obtain ⟨hoom, hinv_fin, hm_blast⟩ := drv_init_post_aigInit_core
    (cfg := cfg) (hdr1 := hdr1) (ab := ab) (so0 := so0) (lp0 := lp0) (aw := aw) (R := R)
    hp hprog_fit hwb_fit rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcfg_tot
    (by dsimp only [cfg]; rw [hab_def]; exact align8_ge _)
    (by dsimp only [cfg]; rw [hsb_def]; exact align8_ge _)
    hlc_fit hnv_lt hnn_lt hnc_lt hrt_lt hac_lt hs_pos hs_le
    hlc_32 rfl rfl rfl rfl hcnt_pos hcnt_lt hnum_lt hab_len hso0_len haw_len hlp0_len hpref
    hwe_eq h1_wb h1_we h1_pp h1_ab h1_so h1_lp h1_nv h1_nn h1_nc h1_rt h1_lc h1_ll
    (fun x => by simp only [BitVec.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right) hm_reg
  have hm_out := bytes_join_data_out (cfg := cfg)
    (hdr2 := hdr2) (progPtr := progPtr) (progBytes := progBytes) (initBytes := initBytes)
    (ab := ab) (so0 := so0) (lp0 := lp0) (aw := aw) (R := R) (m := m')
    (s := s) (lcap := lcap) (atomB := atomB) (sliceB := sliceB) (litsB := litsB)
    hwb_fit hinit_len rfl rfl rfl rfl (by dsimp only [cfg]; rw [hac_eq, hfix_eq])
    rfl rfl rfl hab_def hsb_def
    (by dsimp only [cfg]; rw [hlb_def, hrem_eq, hfix_eq]) hlc_eq
    (by dsimp only [cfg]; rw [hs_exit, hrem_eq, hfix_eq])
    rfl rfl rfl hcfg_tot (by dsimp only [cfg]; rw [hab_def]; exact align8_ge _)
    (by dsimp only [cfg]; rw [hsb_def]; exact align8_ge _) hlc_fit
    (bvInitAtomBases_eq hab_len hpref) hso_bs haw_bs hlp_bs
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind : s - 1 < 2 ^ 32)]; c0_grind)
    (by framecalc using hm_aw)
  dsimp only [cfg] at hm_out
  have hex_cfg : bvInitCfgExact progBytes avail.toNat cfg hdr2 := by
    dsimp only [cfg]
    refine ⟨hab_def, hsb_def, by rw [hac_eq, hfix_eq, hab_def, hsb_def],
      by rw [hs_exit, hrem_eq, hfix_eq, hab_def, hsb_def], ?_, ?_, h1_mp, h1_ds, h1_ll, h1_dl⟩
    · rw [hlc_eq, hlb_def, hrem_eq, hfix_eq, hab_def, hsb_def, hac_eq, hs_exit, hrem_eq, hfix_eq,
        hab_def, hsb_def]
    · rw [hlb_def, hrem_eq, hfix_eq, hab_def, hsb_def, hac_eq, hs_exit, hrem_eq, hfix_eq,
        hab_def, hsb_def]
  exact ⟨hdr2, aw, hoom, hinv_fin, hm_blast, hex_cfg, hm_out⟩

private abbrev bvInitAbRest (progPtr : BitVec 64)
    (progBytes initBytes : List UInt8) (cfg : BVWorkspaceCfg) (hdr1 : BVHdrState)
    (so0 ht0 lp0 : List (BitVec 32)) (nv nn atomB sliceB ac s lcap : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes progPtr progBytes ⋆ bvHdrMem cfg.work_base hdr1 ⋆
    bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * nv))
      ((initBytes.drop (128 + 4 * nv)).take (atomB - 4 * nv)) ⋆
    array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
    bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * nn))
      ((initBytes.drop (128 + atomB + 4 * nn)).take (sliceB - 4 * nn)) ⋆
    bytes cfg.aig_ptr ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)) ⋆
    array (t := i32) cfg.ht_ptr ht0 ⋆ array (t := i32) cfg.lits_ptr lp0 ⋆
    bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
      (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)) ⋆ R

private abbrev bvInitAigRest (progPtr : BitVec 64)
    (progBytes initBytes : List UInt8) (cfg : BVWorkspaceCfg)
    (ab so0 lp0 : List (BitVec 32)) (nv nn atomB sliceB ac s lcap : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes cfg.aig_ptr ((initBytes.drop (128 + atomB + sliceB)).take (8 * ac)) ⋆
    bytes progPtr progBytes ⋆ array (t := i32) (cfg.work_base + 128) ab ⋆
    bytes (cfg.work_base + BitVec.ofNat 64 (128 + 4 * nv))
      ((initBytes.drop (128 + 4 * nv)).take (atomB - 4 * nv)) ⋆
    array (t := i32) (cfg.work_base + BitVec.ofNat 64 (128 + atomB)) so0 ⋆
    bytes (cfg.work_base + BitVec.ofNat 64 (128 + atomB + 4 * nn))
      ((initBytes.drop (128 + atomB + 4 * nn)).take (sliceB - 4 * nn)) ⋆
    array (t := i32) cfg.lits_ptr lp0 ⋆
    bytes (cfg.lits_ptr + BitVec.ofNat 64 (4 * lcap))
      (initBytes.drop (128 + atomB + sliceB + 8 * ac + 4 * s + 4 * lcap)) ⋆ R

private structure HideProp (P : Prop) : Prop where
  val : P

private theorem blast_init_hdr_focus {wb : BitVec 64} {hdr0 : BVHdrState}
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 : Mem 64 → Prop} {m : Mem 64}
    (hm : (bvHdrMem wb hdr0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9) m) :
    ∃ F : Mem 64 → Prop, (bvHdrMem wb hdr0 ⋆ F) m ∧
      ∀ hdr1 m', (bvHdrMem wb hdr1 ⋆ F) m' →
        (bvHdrMem wb hdr1 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9) m' :=
  ⟨A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9, sep_ac hm, fun _ _ hm' => sep_ac hm'⟩

private theorem blast_init_ab_focus {abPtr : BitVec 64} {ab : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) abPtr ab ⋆ Rest) m) :
    ∃ F : Mem 64 → Prop, (array (t := i32) abPtr ab ⋆ F) m ∧
      ∀ ab' m', (array (t := i32) abPtr ab' ⋆ F) m' → (array (t := i32) abPtr ab' ⋆ Rest) m' :=
  ⟨Rest, hm, fun _ _ h => h⟩

private abbrev bvInitFitsCont (workBase avail progPtr : BitVec 64)
    (progBytes initBytes : List UInt8) (vars : BinTree VarEntry)
    (cwords : BinTree Nat) (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  bvInitFitsCond progBytes avail.toNat →
    ∀ (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
      (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
      (htSlots litsPool : List (BitVec 32)) (m' : Mem 64),
      cfg.work_base = workBase →
      cfg.avail = avail.toNat →
      hdr.oom = 0#32 →
      BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr
        ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
        atomBases sliceOffs aigWords htSlots litsPool 0 →
      (bytes progPtr progBytes ⋆
        bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m' →
      128 ≤ avail.toNat →
      bvInitCfgExact progBytes avail.toNat cfg hdr →
      (bytes progPtr progBytes ⋆ bvHdrMem workBase hdr ⋆
        bytes (workBase + 128#64) (bvInitOutDataBytes progBytes avail.toNat initBytes) ⋆ R) m' →
      Q (true, ⟨⟩) m'

private theorem init_with_heap {P Q : Mem 64 → Prop} {m' : Mem 64}
    (hP : P m') (hk : P m' → Q m') : Q m' :=
  hk hP

private theorem init_with_wp_heap {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {P : Mem 64 → Prop} {m' : Mem 64}
    (hP : P m') (hk : P m' → wp Γ Q X e m') : wp Γ Q X e m' :=
  hk hP

private theorem init_ab_prog_ro {A P B1 B2 B3 B4 B5 B6 B7 B8 B9 : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (P ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9)) m) : m =*> P :=
  ⟨A ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ B8 ⋆ B9, sep_ac hm⟩

private theorem bv_init_after_lcap_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hAigInit : Γ.Has "bv_aig_init" bvAigInitSpec)
    (Q : Post [.bool]) (X : XPost)
    {workBase avail progPtr : BitVec 64}
    {progBytes initBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {R : Mem 64 → Prop} {m : Mem 64} {ac s lcap : Nat}
    {hArg wbArg avArg ppArg : BitVec 64}
    {nVars nNodes nCwords rootNode numAtoms : BitVec 32}
    {abArg acArg hsArg apArg hpArg lpArg lcArg : BitVec 64}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwb_fit : workBase.toNat + avail.toNat < 2 ^ 64)
    (hinit_len : initBytes.length = avail.toNat)
    (hm : (bytes progPtr progBytes ⋆ bytes workBase initBytes ⋆ R) m)
    (hFits : bvInitFitsCont workBase avail progPtr progBytes initBytes
      vars cwords nodes prog R Q)
    (hav_ge : 128 ≤ avail.toNat)
    (hrem_ge :
      128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3) + 64 ≤
        avail.toNat)
    (hac_eq : ac = min
      ((avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) / 32)
      (bvDimacsBound - 1))
    (hac_lt : ac < bvDimacsBound)
    (hnum_lt : countAtoms progBytes (u32At progBytes 2) - 1 < ac)
    (hs_pos : 0 < s) (hs_le : s ≤ 2 ^ 30)
    (hs_loop : bvInitHtSlotsLoop
      (avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) s =
      bvInitHtSlotsLoop
        (avail.toNat -
          (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) 1)
    (hnot_step : ¬ (8 * s ≤
      (avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) / 2 ∧
      s < 2 ^ 30))
    (haig_ht_le : 8 * ac + 4 * s ≤
      avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)))
    (hlc_eq : lcap = min
      ((avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)) -
        (8 * ac + 4 * s)) / 4)
      0xFFFFFFFE)
    (hh_eq : hArg = workBase) (hwb_eq : wbArg = workBase)
    (hav_eq : avArg = avail) (hpp_eq : ppArg = progPtr)
    (hnv_bv : nVars = BitVec.ofNat 32 (u32At progBytes 2))
    (hnn_bv : nNodes = BitVec.ofNat 32 (u32At progBytes 3))
    (hnc_bv : nCwords = BitVec.ofNat 32 (u32At progBytes 4))
    (hrt_bv : rootNode = BitVec.ofNat 32 (u32At progBytes 5))
    (hna_bv : numAtoms = BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1))
    (hab_bv : abArg = BitVec.ofNat 64 (Spec.align8 (4 * u32At progBytes 2)))
    (hac_bv : acArg = BitVec.ofNat 64 ac)
    (hhs_bv : hsArg = BitVec.ofNat 64 s)
    (hap_bv : apArg = workBase + BitVec.ofNat 64
      (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)))
    (hhp_bv : hpArg = workBase + BitVec.ofNat 64
      (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)) +
      BitVec.ofNat 64 (8 * ac))
    (hlp_bv : lpArg = workBase + BitVec.ofNat 64
      (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)) +
      BitVec.ofNat 64 (8 * ac) + BitVec.ofNat 64 (4 * s))
    (hlc_bv : lcArg = BitVec.ofNat 64 lcap) :
    wp Γ Q X
      (initAfterLcapSub hArg wbArg avArg ppArg nVars nNodes nCwords rootNode
        numAtoms abArg acArg hsArg apArg hpArg lpArg lcArg) m := by
  subst hArg wbArg avArg ppArg nVars nNodes nCwords rootNode numAtoms abArg
    acArg hsArg apArg hpArg lpArg lcArg
  unfold initAfterLcapSub
  let nv := u32At progBytes 2
  let nn := u32At progBytes 3
  let nc := u32At progBytes 4
  let rt := u32At progBytes 5
  let atomB := Spec.align8 (4 * nv)
  let sliceB := Spec.align8 (4 * nn)
  let fixed := 128 + atomB + sliceB
  let rem := avail.toNat - fixed
  let litsB := rem - (8 * ac + 4 * s)
  have hnv_lt : nv < 2 ^ 32 := u32At_lt progBytes 2
  have hnn_lt : nn < 2 ^ 32 := u32At_lt progBytes 3
  have hnc_lt : nc < 2 ^ 32 := u32At_lt progBytes 4
  have hrt_lt : rt < 2 ^ 32 := u32At_lt progBytes 5
  have hcnt_pos : 1 ≤ countAtoms progBytes nv :=
    countAtoms_pos_of_ne_zero hp.valid.atoms_ok
  have hcnt_lt : countAtoms progBytes nv < bvDimacsBound :=
    countAtoms_lt progBytes nv
  have hcnt_64 : countAtoms progBytes nv < 2 ^ 64 := by
    unfold bvDimacsBound at hcnt_lt; c0_grind
  have hs_lt64 : s < 2 ^ 64 := by c0_grind
  have hlc_32 : lcap < 2 ^ 32 := by rw [hlc_eq]; c0_grind
  have hlc_fit : 4 * lcap ≤ litsB := by
    dsimp only [litsB, rem, fixed, atomB, sliceB, nv, nn]; rw [hlc_eq]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.min_le_left ..)) (Nat.mul_div_le _ 4)
  let cfg : BVWorkspaceCfg :=
    { work_base := workBase, avail := avail.toNat, n_vars := nv,
      n_nodes := nn, aig_cap := ac, ht_slots := s, lits_cap := lcap,
      atom_bytes := atomB, slice_bytes := sliceB,
      aig_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB),
      ht_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB) + BitVec.ofNat 64 (8 * ac),
      lits_ptr := workBase + BitVec.ofNat 64 (128 + atomB + sliceB) +
        BitVec.ofNat 64 (8 * ac) + BitVec.ofNat 64 (4 * s),
      lits_bytes := litsB }
  have hcfg_tot : 128 + cfg.atom_bytes + cfg.slice_bytes +
      8 * cfg.aig_cap + 4 * cfg.ht_slots + cfg.lits_bytes = cfg.avail := by
    dsimp only [cfg, litsB, rem, fixed, atomB, sliceB, nv, nn]; c0_grind
  obtain ⟨hdr0, ab0, so0, ht0, lp0, hab0_len, hso0_len, hht0_len,
      hlp0_len, hso_bs, hlp_bs, hm_split⟩ :=
    bytes_split_initWorkspace_sep cfg initBytes (bytes progPtr progBytes ⋆ R) m
      hwb_fit hinit_len hcfg_tot (spec_align8_ge (4 * nv)) (spec_align8_ge (4 * nn))
      hlc_fit rfl rfl rfl (by framecalc using hm)
  clear hm
  dsimp only [cfg] at hab0_len hso0_len hht0_len hlp0_len hso_bs hlp_bs
  have hlcap_sw : (BitVec.ofNat 64 lcap).setWidth 32 = BitVec.ofNat 32 lcap :=
    bv64_ofNat_sw32 hlc_32
  have hwe_eq : workBase + avail = cfg.work_base + BitVec.ofNat 64 cfg.avail := by
    dsimp only [cfg]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hso_eq : workBase + (128 : BitVec 64) + BitVec.ofNat 64 atomB =
      cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes) := by
    dsimp only [cfg]
    show workBase + BitVec.ofNat 64 128 + BitVec.ofNat 64 atomB =
      workBase + BitVec.ofNat 64 (128 + atomB)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let hdr1 : BVHdrState :=
    { hdr0 with
      work_base := workBase, work_end := workBase + avail,
      prog_ptr := progPtr, atom_base_ptr := workBase + 128,
      slice_off_ptr := cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes),
      lits_ptr := cfg.lits_ptr, marks_ptr := 0#64, dimacs_start := 0#64,
      n_vars := BitVec.ofNat 32 nv, n_nodes := BitVec.ofNat 32 nn,
      n_cwords := BitVec.ofNat 32 nc, root_node := BitVec.ofNat 32 rt,
      lits_len := 0#32, lits_cap := BitVec.ofNat 32 lcap, dimacs_len := 0#32 }
  have hhdr1_eq : ({ hdr0 with
      work_base := workBase, work_end := workBase + avail,
      prog_ptr := progPtr, atom_base_ptr := workBase + (128 : BitVec 64),
      slice_off_ptr := workBase + (128 : BitVec 64) + BitVec.ofNat 64 atomB,
      lits_ptr := cfg.lits_ptr,
      marks_ptr := (0 : BitVec 64), dimacs_start := (0 : BitVec 64),
      n_vars := BitVec.ofNat 32 nv, n_nodes := BitVec.ofNat 32 nn,
      n_cwords := BitVec.ofNat 32 nc, root_node := BitVec.ofNat 32 rt,
      lits_len := (0 : BitVec 32), lits_cap := (BitVec.ofNat 64 lcap).setWidth 32,
      dimacs_len := (0 : BitVec 32) } : BVHdrState) = hdr1 := by
    dsimp only [hdr1, cfg]; rw [hso_eq, hlcap_sw]; rfl
  obtain ⟨F_h0, hm_h0, hunf_h0⟩ := blast_init_hdr_focus hm_split
  clear hm_split
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_while_state (α := Nat × List (BitVec 32))
        (fun st => (BitVec.ofNat 32 (countAtoms progBytes st.1), BitVec.ofNat 32 st.1, ()))
        (fun st => nv - st.1)
        (fun st ml => st.1 ≤ nv ∧ st.2.length = nv ∧
          (∀ k < st.1, (st.2.getD k 0#32).toNat = countAtoms progBytes k) ∧
          (array (t := i32) (cfg.work_base + 128) st.2 ⋆
            bvInitAbRest progPtr progBytes initBytes cfg hdr1 so0 ht0
              lp0 nv nn atomB sliceB ac s lcap R) ml) ?_ ?_
      · intro J4 hJ4_raw
        have hJ4 := HideProp.mk hJ4_raw; clear hJ4_raw
        sym =>
          fsteps
          tactic =>
            refine hJ4.val (0, ab0) _ ⟨Nat.zero_le _, hab0_len,
              fun _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
            refine init_with_heap
              (hunf_h0 hdr1 _ (by dsimp only [cfg]; rw [← hhdr1_eq]; framecalc)) fun hm_h1 => ?_
            try clear hm_h0; clear hunf_h0
            dsimp only [cfg] at hm_h1 ⊢
            exact sep_ac hm_h1
      · rintro J4 ⟨k, ab⟩ ml ⟨hk_le, hab_len, hpref, hm_loop⟩ ih_ab
        dsimp only at hk_le hab_len hpref hm_loop ih_ab ⊢
        have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hk_le hnv_lt
        sym =>
          fstep; fstep
          · tactic =>
              have hk_lt : k < nv := by
                repeat (first
                  | rw [BitVec.toNat_ofNat] at hc
                  | rw [Nat.mod_eq_of_lt hk32] at hc
                  | rw [Nat.mod_eq_of_lt hnv_lt] at hc)
                c0_grind
              clear hc
              obtain ⟨hk_w_fit, hk_idx_eq, hk_eq32, hca_k1, hpref'⟩ :=
                drv_init_ab_step hp.valid.total_len.symm hp.valid.atoms_ok hk_lt hnv_lt hcnt_lt
                  hab_len hpref
              have _ : k < ab.length := hab_len ▸ hk_lt
              have _ : (BitVec.ofNat 32 k).toNat < ab.length := by
                rw [hab_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]; exact hk_lt
              obtain ⟨F_ab, hm_ab, hunf_ab⟩ := blast_init_ab_focus hm_loop
              clear hm_loop
              sym =>
                fsteps_nogrp
                tactic =>
                  have hk_nat : (BitVec.ofNat 32 k).toNat = k := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]
                  let ab' := ab.set k (BitVec.ofNat 32 (countAtoms progBytes k))
                  refine init_with_wp_heap
                    (hunf_ab ab' _ (by dsimp only [ab', cfg]; rw [← hk_nat]; framecalc))
                    fun hm_ab' => ?_
                  try clear hm_ab; clear hunf_ab
                  refine drv_read_step (idxNat := 8 + 2 * k + 1) hRead hprog_fit
                    ⟨hk_idx_eq,
                      by dsimp only [vals, Arg.val]; rw [hk_idx_eq]; exact hk_w_fit⟩
                    (init_ab_prog_ro hm_ab') ?_
                  sym =>
                    fsteps
                    tactic =>
                      rw [hk_eq32, hca_k1]
                      exact ih_ab (k + 1, ab') _ (by c0_grind)
                        ⟨hk_lt, by simp [ab', hab_len], hpref', hm_ab'⟩
          · fstep
            ftactic =>
              rw [bv64_ofNat_sw32 (by unfold bvDimacsBound at hac_lt; c0_grind : ac < 2 ^ 32)]
            fstep; ftactic => rw [bv64_ofNat_sub1_bv hs_pos hs_lt64]
            fstep; ftactic => rw [bv64_ofNat_sw32 (by c0_grind : s - 1 < 2 ^ 32)]
            tactic =>
              have hk_eq : k = nv := by
                repeat (first
                  | rw [BitVec.toNat_ofNat] at hc
                  | rw [Nat.mod_eq_of_lt hk32] at hc
                  | rw [Nat.mod_eq_of_lt hnv_lt] at hc)
                c0_grind
              clear hc
              subst hk_eq
              have hht_len : ht0.length = (BitVec.ofNat 32 (s - 1)).toNat + 1 := by
                rw [hht0_len, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by c0_grind : s - 1 < 2 ^ 32)]
                c0_grind
              have hnum_pre :
                  (BitVec.ofNat 32 (countAtoms progBytes nv - 1)).toNat + 1 < 2 ^ 32 := by
                unfold bvDimacsBound at hcnt_lt
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind)]
                c0_grind
              refine wp_call_of_spec _ _ (hAigInit _ _ _ _ ?_)
              try dsimp only [vals, Arg.val]
              refine ⟨hdr1, ht0, bvInitAigRest progPtr progBytes initBytes cfg ab so0 lp0
                nv nn atomB sliceB ac s lcap R,
                hht_len, by rw [hht0_len]; exact hs_le, hnum_pre,
                by dsimp only [bvInitAigRest, bvInitAbRest, cfg] at hm_loop ⊢
                   framecalc [-FC.region_open], ?_⟩
              intro m' hm'
              sym =>
                fsteps
                tactic =>
                  have hs_exit : s = bvInitHtSlotsLoop rem 1 := by
                    rw [← hs_loop]; unfold bvInitHtSlotsLoop
                    split
                    · rename_i hstep; exact absurd ⟨hstep.1, hstep.2.1⟩ hnot_step
                    · rfl
                  obtain ⟨hdr2, aw, hoom, hinv_fin, hm_blast, hex_cfg, hm_out⟩ :=
                    bv_init_post_aigInit_join (cfg := cfg) (hdr1 := hdr1) (m' := m')
                      hp hprog_fit hwb_fit hinit_len hrem_ge haig_ht_le rfl rfl
                      rfl hcfg_tot rfl rfl rfl hlc_fit hlc_eq hac_eq hs_exit hnv_lt
                      hnn_lt hnc_lt hrt_lt hac_lt hs_pos hs_le hlc_32 hcnt_pos hcnt_lt
                      hcnt_64 hnum_lt hab_len hso0_len hlp0_len hpref hwe_eq rfl rfl
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hso_bs
                      hlp_bs (by dsimp only [bvInitAigRest, cfg] at hm' ⊢
                                 framecalc [-FC.region_open])
                  exact hFits ⟨hrem_ge, hac_eq ▸ hnum_lt⟩ cfg hdr2 ab so0 aw
                    (List.replicate ((BitVec.ofNat 32 (s - 1)).toNat + 1) 0#32) lp0 m'
                    rfl rfl hoom hinv_fin hm_blast hav_ge hex_cfg hm_out

private theorem bv_init_after_ht_loop_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hAigInit : Γ.Has "bv_aig_init" bvAigInitSpec)
    (Q : Post [.bool]) (X : XPost)
    {workBase avail progPtr : BitVec 64}
    {progBytes initBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {R : Mem 64 → Prop} {m : Mem 64} {ac s : Nat}
    {hArg wbArg avArg ppArg : BitVec 64}
    {nVars nNodes nCwords rootNode numAtoms : BitVec 32}
    {abArg fbArg remArg acArg aigBytesArg hsArg : BitVec 64}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwb_fit : workBase.toNat + avail.toNat < 2 ^ 64)
    (hinit_len : initBytes.length = avail.toNat)
    (hm : (bytes progPtr progBytes ⋆ bytes workBase initBytes ⋆ R) m)
    (hFits : bvInitFitsCont workBase avail progPtr progBytes initBytes
      vars cwords nodes prog R Q)
    (hav_ge : 128 ≤ avail.toNat)
    (hrem_ge :
      128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3) + 64 ≤
        avail.toNat)
    (hac_eq : ac = min
      ((avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) / 32)
      (bvDimacsBound - 1))
    (hac_lt : ac < bvDimacsBound)
    (hnum_lt : countAtoms progBytes (u32At progBytes 2) - 1 < ac)
    (hs_pos : 0 < s) (hs_le : s ≤ 2 ^ 30)
    (hs_bud : 4 * s ≤
      (avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) / 2)
    (hs_loop : bvInitHtSlotsLoop
      (avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) s =
      bvInitHtSlotsLoop
        (avail.toNat -
          (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) 1)
    (hnot_step : ¬ (8 * s ≤
      (avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) / 2 ∧
      s < 2 ^ 30))
    (hh_eq : hArg = workBase) (hwb_eq : wbArg = workBase)
    (hav_eq : avArg = avail) (hpp_eq : ppArg = progPtr)
    (hnv_bv : nVars = BitVec.ofNat 32 (u32At progBytes 2))
    (hnn_bv : nNodes = BitVec.ofNat 32 (u32At progBytes 3))
    (hnc_bv : nCwords = BitVec.ofNat 32 (u32At progBytes 4))
    (hrt_bv : rootNode = BitVec.ofNat 32 (u32At progBytes 5))
    (hna_bv : numAtoms = BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1))
    (hab_bv : abArg = BitVec.ofNat 64 (Spec.align8 (4 * u32At progBytes 2)))
    (hfb_bv : fbArg = BitVec.ofNat 64
      (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)))
    (hrem_bv : remArg = BitVec.ofNat 64
      (avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))))
    (hac_bv : acArg = BitVec.ofNat 64 ac)
    (haigB_bv : aigBytesArg = BitVec.ofNat 64 (8 * ac))
    (hhs_bv : hsArg = BitVec.ofNat 64 s) :
    wp Γ Q X
      (initAfterHtLoopSub hArg wbArg avArg ppArg nVars nNodes nCwords rootNode
        numAtoms abArg fbArg remArg acArg aigBytesArg hsArg) m := by
  subst hArg wbArg avArg ppArg nVars nNodes nCwords rootNode numAtoms
    abArg fbArg remArg acArg aigBytesArg hsArg
  unfold initAfterHtLoopSub
  let fixed := 128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)
  let rem := avail.toNat - fixed
  have _ : rem = avail.toNat - fixed := rfl
  have _ : 32 * ac ≤ rem := by
    rw [hac_eq]
    exact Nat.le_trans (Nat.mul_le_mul_left 32 (Nat.min_le_left ..)) (Nat.mul_div_le _ 32)
  have _ := hs_bud
  have haig_ht_le : 8 * ac + 4 * s ≤ rem := by c0_grind
  let litsB := rem - (8 * ac + 4 * s)
  have _ : litsB = rem - (8 * ac + 4 * s) := rfl
  have hlitsB_lt64 : litsB < 2 ^ 64 := by have := avail.isLt; c0_grind
  sym =>
    fstep; fstep; ftactic => rw [bv64_ofNat_shl2 s (by c0_grind)]
    fstep; fstep; fstep
    fstep; fstep; fstep; fstep
    fstep
    ftactic =>
      rw [bv_init_litsB_bv workBase avail fixed ac s hwb_fit hrem_ge haig_ht_le]
    fstep; fstep; ftactic => rw [bv64_ofNat_ushr2 litsB hlitsB_lt64]
    tactic =>
      refine wp_join_state1 (t := i64) (α := Nat)
        (fun lc => BitVec.ofNat 64 lc)
        (fun lc ml' => lc = min (litsB / 4) 0xFFFFFFFE ∧ ml' = m) ?_ ?_
      · rintro _ lcap ml' ⟨hlc_eq, hml'⟩
        subst ml'
        refine wp_blocks_get_here _ _ _ ?_; try dsimp only
        fsplit_wp (bv_init_after_lcap_wp Γ hRead hAigInit Q X hp hprog_fit
          hwb_fit hinit_len hm hFits hav_ge hrem_ge hac_eq hac_lt hnum_lt
          hs_pos hs_le hs_loop hnot_step haig_ht_le hlc_eq)
        all_goals rfl
      · intro J3 hJ3_raw
        have hJ3 := HideProp.mk hJ3_raw; clear hJ3_raw
        have hlb4_lt64 : litsB / 4 < 2 ^ 64 := by c0_grind
        sym =>
          fstep; fstep
          · fstep
            tactic =>
              try rw [BitVec.toNat_ofNat] at hc
              try rw [Nat.mod_eq_of_lt hlb4_lt64] at hc
              try rw [show BitVec.toNat (4294967295 : BitVec 64) = 0xFFFFFFFF from rfl] at hc
              exact hJ3.val 0xFFFFFFFE m ⟨by c0_grind, rfl⟩
          · fstep
            tactic =>
              try rw [BitVec.toNat_ofNat] at hc
              try rw [Nat.mod_eq_of_lt hlb4_lt64] at hc
              try rw [show BitVec.toNat (4294967295 : BitVec 64) = 0xFFFFFFFF from rfl] at hc
              exact hJ3.val (litsB / 4) m ⟨by c0_grind, rfl⟩

private theorem bv_init_ht_loop_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hAigInit : Γ.Has "bv_aig_init" bvAigInitSpec)
    (Q : Post [.bool]) (X : XPost)
    {workBase avail progPtr : BitVec 64}
    {progBytes initBytes : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {R : Mem 64 → Prop} {m : Mem 64} {ac : Nat}
    {hArg wbArg avArg ppArg : BitVec 64}
    {nVars nNodes nCwords rootNode numAtoms : BitVec 32}
    {abArg fbArg remArg acArg aigBytesArg htBudArg : BitVec 64}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwb_fit : workBase.toNat + avail.toNat < 2 ^ 64)
    (hinit_len : initBytes.length = avail.toNat)
    (hm : (bytes progPtr progBytes ⋆ bytes workBase initBytes ⋆ R) m)
    (hFits : bvInitFitsCont workBase avail progPtr progBytes initBytes
      vars cwords nodes prog R Q)
    (hav_ge : 128 ≤ avail.toNat)
    (hrem_ge :
      128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3) + 64 ≤
        avail.toNat)
    (hac_eq : ac = min
      ((avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) / 32)
      (bvDimacsBound - 1))
    (hac_lt : ac < bvDimacsBound)
    (hnum_lt : countAtoms progBytes (u32At progBytes 2) - 1 < ac)
    (hh_eq : hArg = workBase) (hwb_eq : wbArg = workBase)
    (hav_eq : avArg = avail) (hpp_eq : ppArg = progPtr)
    (hnv_bv : nVars = BitVec.ofNat 32 (u32At progBytes 2))
    (hnn_bv : nNodes = BitVec.ofNat 32 (u32At progBytes 3))
    (hnc_bv : nCwords = BitVec.ofNat 32 (u32At progBytes 4))
    (hrt_bv : rootNode = BitVec.ofNat 32 (u32At progBytes 5))
    (hna_bv : numAtoms = BitVec.ofNat 32 (countAtoms progBytes (u32At progBytes 2) - 1))
    (hab_bv : abArg = BitVec.ofNat 64 (Spec.align8 (4 * u32At progBytes 2)))
    (hfb_bv : fbArg = BitVec.ofNat 64
      (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)))
    (hrem_bv : remArg = BitVec.ofNat 64
      (avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))))
    (hac_bv : acArg = BitVec.ofNat 64 ac)
    (haigB_bv : aigBytesArg = BitVec.ofNat 64 (8 * ac))
    (hhtB_bv : htBudArg = BitVec.ofNat 64
      ((avail.toNat -
        (128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3))) / 2)) :
    wp Γ Q X
      (initHtLoopSub hArg wbArg avArg ppArg nVars nNodes nCwords rootNode
        numAtoms abArg fbArg remArg acArg aigBytesArg htBudArg) m := by
  subst hArg wbArg avArg ppArg nVars nNodes nCwords rootNode numAtoms
    abArg fbArg remArg acArg aigBytesArg htBudArg
  unfold initHtLoopSub
  let fixed := 128 + Spec.align8 (4 * u32At progBytes 2) + Spec.align8 (4 * u32At progBytes 3)
  let rem := avail.toNat - fixed
  have _ : rem = avail.toNat - fixed := rfl
  have _ : 32 * ac ≤ rem := by
    rw [hac_eq]
    exact Nat.le_trans (Nat.mul_le_mul_left 32 (Nat.min_le_left ..)) (Nat.mul_div_le _ 32)
  have hrem_lt64 : rem < 2 ^ 64 := by have := avail.isLt; c0_grind
  have hr2_lt64 : rem / 2 < 2 ^ 64 := by c0_grind
  have _ : ac < 2 ^ 64 := by unfold bvDimacsBound at hac_lt; c0_grind
  refine wp_while_state (α := Nat)
    (fun s => (BitVec.ofNat 64 s, ()))
    (fun s => 0x40000000 - s)
    (fun s ml => ml = m ∧ (∃ p, s = 2 ^ p) ∧
      0 < s ∧ s ≤ 2 ^ 30 ∧ 4 * s ≤ rem / 2 ∧
      bvInitHtSlotsLoop rem s = bvInitHtSlotsLoop rem 1) ?_ ?_
  · intro J2 hJ2_raw
    have hJ2 := HideProp.mk hJ2_raw; clear hJ2_raw
    sym =>
      fsteps
      tactic => exact hJ2.val 1 m ⟨rfl, ⟨0, rfl⟩, by decide, by decide, by c0_grind, rfl⟩
  · rintro J2 s ml ⟨hml, hs_pow, hs_pos, hs_le, hs_bud, hs_loop⟩ ih_raw
    subst ml
    have ih := HideProp.mk ih_raw; clear ih_raw
    have hs_lt64 : s < 2 ^ 64 := by c0_grind
    sym =>
      fsteps_nogrp
      tactic =>
        refine wp_join0 (fun ml' => ml' = m ∧ ¬ (8 * s ≤ rem / 2 ∧ s < 2 ^ 30)) ?_ ?_
        · rintro _ ml' ⟨hml', hnot_step⟩
          subst ml'
          refine wp_blocks_get_here _ _ _ ?_; try dsimp only
          fsplit_wp (bv_init_after_ht_loop_wp Γ hRead hAigInit Q X hp hprog_fit
            hwb_fit hinit_len hm hFits hav_ge hrem_ge hac_eq hac_lt hnum_lt
            hs_pos hs_le hs_bud hs_loop hnot_step)
          all_goals rfl
        · intro J_exit hJ_exit
          sym =>
            fsteps
            · tactic =>
                rename_i hc1
                obtain ⟨p, rfl⟩ := hs_pow
                have h8s : 8 * 2 ^ p ≤ rem / 2 := by
                  clear hc
                  repeat (first
                    | rw [bv64_shl3_toNat (2 ^ p) (by c0_grind)] at hc1
                    | rw [BitVec.toNat_ofNat] at hc1
                    | rw [Nat.mod_eq_of_lt hr2_lt64] at hc1)
                  c0_grind
                have hlt30 : 2 ^ p < 2 ^ 30 := by
                  clear hc1
                  repeat (first
                    | rw [BitVec.toNat_ofNat] at hc
                    | rw [Nat.mod_eq_of_lt hs_lt64] at hc
                    | rw [show BitVec.toNat (1073741824 : BitVec 64) = 2 ^ 30 from rfl] at hc)
                  c0_grind
                clear hc1 hc
                have hs2_eq := bv64_ofNat_shl1 (2 ^ p) hlt30
                have _ : p < 30 := Nat.lt_of_not_le fun hp_ge =>
                  Nat.not_lt_of_ge (Nat.pow_le_pow_right (by c0_grind) hp_ge) hlt30
                have h2p_le : 2 * 2 ^ p ≤ 2 ^ 30 := by
                  rw [Nat.mul_comm, ← Nat.pow_succ]
                  exact Nat.pow_le_pow_right (by c0_grind) (by c0_grind)
                have hs_loop' : bvInitHtSlotsLoop rem (2 * 2 ^ p) = bvInitHtSlotsLoop rem 1 := by
                  rw [← hs_loop]
                  conv => rhs; unfold bvInitHtSlotsLoop
                  split
                  · rfl
                  · rename_i hc_if; exact absurd ⟨h8s, hlt30, hs_pos⟩ hc_if
                rw [hs2_eq]
                exact ih.val (2 * 2 ^ p) m (by c0_grind)
                  ⟨rfl, ⟨p + 1, by rw [Nat.pow_succ, Nat.mul_comm]⟩,
                    by c0_grind, h2p_le, by c0_grind, hs_loop'⟩
            · tactic =>
                rename_i hc1; clear hc1
                repeat (first
                  | rw [BitVec.toNat_ofNat] at hc | rw [Nat.mod_eq_of_lt hs_lt64] at hc
                  | rw [show BitVec.toNat (1073741824 : BitVec 64) = 1073741824 from rfl] at hc)
                try apply hJ_exit
                exact ⟨rfl, by c0_grind⟩
            · tactic =>
                repeat (first
                  | rw [bv64_shl3_toNat s (by c0_grind)] at hc | rw [BitVec.toNat_ofNat] at hc
                  | rw [Nat.mod_eq_of_lt hr2_lt64] at hc)
                try apply hJ_exit
                exact ⟨rfl, by c0_grind⟩

/-- Exact-bytes WP soundness proof for `bv_init_workspace`, preserving every untouched byte
slice of `initBytes` and joining the `[workBase + 128, workBase + avail)` output bytes into
`bvInitOutDataBytes progBytes avail.toNat initBytes`. -/
public theorem bv_init_workspace_bytes_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hCount : Γ.Has "bv_count_atoms" bvCountAtomsSpec)
    (hAigInit : Γ.Has "bv_aig_init" bvAigInitSpec)
    (workBase avail progPtr : BitVec 64)
    (progBytes initBytes : List UInt8) (vars : BinTree VarEntry)
    (cwords : BinTree Nat) (nodes : BinTree ProgNode) (prog : BVLogicalExpr)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprog_fit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hwb_fit : workBase.toNat + avail.toNat < 2 ^ 64)
    (hinit_len : initBytes.length = avail.toNat)
    (hm : (bytes progPtr progBytes ⋆ bytes workBase initBytes ⋆ R) m)
    (hFits : bvInitFitsCond progBytes avail.toNat →
      ∀ (cfg : BVWorkspaceCfg) (hdr : BVHdrState)
        (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
        (htSlots litsPool : List (BitVec 32)) (m' : Mem 64),
        cfg.work_base = workBase →
        cfg.avail = avail.toNat →
        hdr.oom = 0#32 →
        BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr
          ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩
          atomBases sliceOffs aigWords htSlots litsPool 0 →
        (bytes progPtr progBytes ⋆
          bvBlastMem cfg hdr atomBases sliceOffs aigWords htSlots litsPool ⋆ R) m' →
        128 ≤ avail.toNat →
        bvInitCfgExact progBytes avail.toNat cfg hdr →
        (bytes progPtr progBytes ⋆ bvHdrMem workBase hdr ⋆
          bytes (workBase + 128#64) (bvInitOutDataBytes progBytes avail.toNat initBytes) ⋆ R) m' →
        Q (true, ⟨⟩) m')
    (hNotFits_raw : ¬ bvInitFitsCond progBytes avail.toNat → Q (false, ⟨⟩) m) :
    Func.wp Γ bv_init_workspace_body ⟨workBase, workBase, avail, progPtr, ()⟩ m Q X := by
  have hNotFits := HideProp.mk hNotFits_raw; clear hNotFits_raw
  have _ : 32 ≤ progBytes.length := hp.valid.len_ge
  have _ := hp.valid.total_len
  have hpb : m =*> bytes progPtr progBytes :=
    ⟨bytes workBase initBytes ⋆ R, sep_ac hm⟩
  sym =>
    fsteps_nogrp
    · tactic =>
        try rw [show BitVec.toNat (128 : BitVec 64) = 128 from rfl] at hc
        exact hNotFits.val fun ⟨hfix, _⟩ => by c0_grind
    · tactic =>
        try rw [show BitVec.toNat (128 : BitVec 64) = 128 from rfl] at hc
        have hav_ge : 128 ≤ avail.toNat := by c0_grind
        clear hc
        have hrd2 : (2 : BitVec 64).toNat = 2 ∧
            4 * ((2 : BitVec 64).toNat + 1) ≤ progBytes.length :=
          ⟨rfl, by show 4 * (2 + 1) ≤ _; c0_grind⟩
        have hrd3 : (3 : BitVec 64).toNat = 3 ∧
            4 * ((3 : BitVec 64).toNat + 1) ≤ progBytes.length :=
          ⟨rfl, by show 4 * (3 + 1) ≤ _; c0_grind⟩
        have hrd4 : (4 : BitVec 64).toNat = 4 ∧
            4 * ((4 : BitVec 64).toNat + 1) ≤ progBytes.length :=
          ⟨rfl, by show 4 * (4 + 1) ≤ _; c0_grind⟩
        have hrd5 : (5 : BitVec 64).toNat = 5 ∧
            4 * ((5 : BitVec 64).toNat + 1) ≤ progBytes.length :=
          ⟨rfl, by show 4 * (5 + 1) ≤ _; c0_grind⟩
        sym =>
          ftactic => refine drv_read_step hRead hprog_fit hrd2 hpb ?_
          fsteps_nogrp
          ftactic => refine drv_read_step hRead hprog_fit hrd3 hpb ?_
          fsteps_nogrp
          ftactic => refine drv_read_step hRead hprog_fit hrd4 hpb ?_
          fsteps_nogrp
          ftactic => refine drv_read_step hRead hprog_fit hrd5 hpb ?_
          fsteps_nogrp
          tactic =>
            clear hpb
            let nv := u32At progBytes 2
            let nn := u32At progBytes 3
            have hnv_lt : nv < 2 ^ 32 := u32At_lt progBytes 2
            have hnn_lt : nn < 2 ^ 32 := u32At_lt progBytes 3
            refine wp_call_of_spec _ _ (hCount _ _ _ _ ?_)
            try dsimp only [vals, Arg.val]
            refine ⟨progBytes, bytes workBase initBytes ⋆ R, hprog_fit,
              by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv_lt]; c0_grind, by framecalc, ?_⟩
            rw [show (BitVec.ofNat 32 (u32At progBytes 2)).toNat = nv by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv_lt]]
            have hcnt_lt : countAtoms progBytes nv < bvDimacsBound :=
              countAtoms_lt progBytes nv
            have hcnt_64 : countAtoms progBytes nv < 2 ^ 64 := by
              unfold bvDimacsBound at hcnt_lt; c0_grind
            sym =>
              fstep; fstep
              · fsteps
                tactic =>
                  have hz := congrArg BitVec.toNat hc
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt_64] at hz
                  exact absurd hz hp.valid.atoms_ok
              · tactic =>
                  clear hc
                  have hcnt_pos : 1 ≤ countAtoms progBytes nv :=
                    countAtoms_pos_of_ne_zero hp.valid.atoms_ok
                  have hcnt_sub_32 : countAtoms progBytes nv - 1 < 2 ^ 32 := by
                    unfold bvDimacsBound at hcnt_lt; c0_grind
                  have hatom_sub_bv :
                      BitVec.ofNat 64 (countAtoms progBytes nv) - (1 : BitVec 64) =
                        BitVec.ofNat 64 (countAtoms progBytes nv - 1) :=
                    bv64_ofNat_sub1_bv hcnt_pos hcnt_64
                  have hatom_sw32 :
                      (BitVec.ofNat 64 (countAtoms progBytes nv - 1)).setWidth 32 =
                        BitVec.ofNat 32 (countAtoms progBytes nv - 1) :=
                    bv64_ofNat_sw32 hcnt_sub_32
                  let atomB := Spec.align8 (4 * nv)
                  let sliceB := Spec.align8 (4 * nn)
                  let fixed := 128 + atomB + sliceB
                  have _ : atomB < 2 ^ 35 := align8_lt_of_u32 nv hnv_lt
                  have _ : sliceB < 2 ^ 35 := align8_lt_of_u32 nn hnn_lt
                  have hfix_64 : fixed < 2 ^ 64 := by c0_grind
                  have hab_bv :
                      ((BitVec.ofNat 32 (u32At progBytes 2)).setWidth 64 <<<
                        OfNat.ofNat 2 + (7 : BitVec 64) &&& ~~~(7 : BitVec 64)) =
                        BitVec.ofNat 64 atomB := bv64_align8_bv nv hnv_lt
                  have hsb_bv :
                      ((BitVec.ofNat 32 (u32At progBytes 3)).setWidth 64 <<<
                        OfNat.ofNat 2 + (7 : BitVec 64) &&& ~~~(7 : BitVec 64)) =
                        BitVec.ofNat 64 sliceB := bv64_align8_bv nn hnn_lt
                  have hfix_bv :
                      (128 : BitVec 64) + BitVec.ofNat 64 atomB + BitVec.ofNat 64 sliceB =
                        BitVec.ofNat 64 fixed := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_add, BitVec.toNat_add,
                      show (128 : BitVec 64).toNat = 128 from rfl,
                      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind),
                      Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind),
                      Nat.mod_eq_of_lt hfix_64]
                  sym =>
                    fstep; ftactic => rw [hatom_sub_bv]
                    fstep; ftactic => rw [hatom_sw32]
                    fstep; fstep; fstep; fstep; fstep; fstep; ftactic => rw [hab_bv]
                    fstep; fstep; fstep; fstep; fstep; fstep; ftactic => rw [hsb_bv]
                    fstep; fstep
                    ftactic =>
                      rw [hfix_bv]
                      clear hatom_sub_bv hatom_sw32 hab_bv hsb_bv hfix_bv
                    fstep; fstep
                    · fsteps
                      tactic =>
                        try rw [BitVec.toNat_ofNat] at hc
                        rw [Nat.mod_eq_of_lt hfix_64] at hc
                        exact hNotFits.val fun ⟨_, _⟩ => by
                          dsimp only [fixed, atomB, sliceB, nv, nn] at *; c0_grind
                    · tactic =>
                        try rw [BitVec.toNat_ofNat] at hc
                        rw [Nat.mod_eq_of_lt hfix_64] at hc
                        have hc_gt : fixed < avail.toNat := by c0_grind
                        clear hc
                        let rem := avail.toNat - fixed
                        have _ : rem = avail.toNat - fixed := rfl
                        have hrem_lt64 : rem < 2 ^ 64 := by have := avail.isLt; c0_grind
                        have hrem_bv : Unit → avail - BitVec.ofNat 64 fixed =
                            BitVec.ofNat 64 rem := fun _ => by
                          have hle : (BitVec.ofNat 64 fixed).toNat ≤ avail.toNat := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfix_64]; c0_grind
                          rw [bv64_sub_of_le_bv hle, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt hfix_64]
                        sym =>
                          fstep; ftactic => rw [hrem_bv ()]
                          fstep; fstep
                          · fsteps
                            tactic =>
                              clear hrem_bv
                              try rw [BitVec.toNat_ofNat] at hc
                              try rw [Nat.mod_eq_of_lt hrem_lt64] at hc
                              try rw [show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at hc
                              exact hNotFits.val fun ⟨_, _⟩ => by
                                dsimp only [rem, fixed, atomB, sliceB, nv, nn] at *; c0_grind
                          · tactic =>
                              try rw [BitVec.toNat_ofNat] at hc
                              try rw [Nat.mod_eq_of_lt hrem_lt64] at hc
                              try rw [show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at hc
                              have hrem_ge : fixed + 64 ≤ avail.toNat := by c0_grind
                              clear hc
                              sym =>
                                fstep; ftactic => rw [hrem_bv ()]; clear hrem_bv
                                fstep; fstep; ftactic => rw [bv64_ofNat_ushr5 rem hrem_lt64]
                                tactic =>
                                  refine wp_join_state1 (t := i64) (α := Nat)
                                    (fun ac => BitVec.ofNat 64 ac)
                                    (fun ac ml =>
                                      ac = min (rem / 32) (bvDimacsBound - 1) ∧ ml = m) ?_ ?_
                                  · intro _ ac ml ⟨hac_eq, hml⟩; subst ml
                                    have hac_lt : ac < bvDimacsBound := by
                                      rw [hac_eq]; unfold bvDimacsBound; c0_grind
                                    have hac_64 : ac < 2 ^ 64 := by
                                      unfold bvDimacsBound at hac_lt; c0_grind
                                    have _ : 32 * ac ≤ rem := by
                                      rw [hac_eq]
                                      exact Nat.le_trans
                                        (Nat.mul_le_mul_left 32 (Nat.min_le_left ..))
                                        (Nat.mul_div_le _ 32)
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          repeat (first
                                            | rw [BitVec.toNat_setWidth] at hc
                                            | rw [BitVec.toNat_ofNat] at hc
                                            | rw [Nat.mod_eq_of_lt hcnt_sub_32] at hc
                                            | rw [Nat.mod_eq_of_lt hac_64] at hc
                                            | rw [Nat.mod_eq_of_lt (by c0_grind :
                                                countAtoms progBytes nv - 1 < 2 ^ 64)] at hc)
                                          refine hNotFits.val fun ⟨_, hnat⟩ => ?_
                                          rw [hac_eq] at hc
                                          dsimp only [rem, fixed, atomB, sliceB,
                                            nv, nn] at hc hnat
                                          c0_grind
                                      · tactic =>
                                          repeat (first
                                            | rw [BitVec.toNat_setWidth] at hc
                                            | rw [BitVec.toNat_ofNat] at hc
                                            | rw [Nat.mod_eq_of_lt hcnt_sub_32] at hc
                                            | rw [Nat.mod_eq_of_lt hac_64] at hc
                                            | rw [Nat.mod_eq_of_lt (by c0_grind :
                                                countAtoms progBytes nv - 1 < 2 ^ 64)] at hc)
                                          have hnum_lt :
                                              countAtoms progBytes nv - 1 < ac := by c0_grind
                                          clear hc
                                          try dsimp only
                                          try rw [bv64_ofNat_shl3 ac (by c0_grind),
                                            bv64_ofNat_ushr1 rem hrem_lt64]
                                          fsplit_wp (bv_init_ht_loop_wp Γ hRead hAigInit Q X
                                            hp hprog_fit hwb_fit hinit_len hm hFits hav_ge
                                            hrem_ge hac_eq hac_lt hnum_lt)
                                          all_goals rfl
                                  · intro J2 hJ2_raw
                                    have hJ2 := HideProp.mk hJ2_raw; clear hJ2_raw
                                    have hr32_lt64 : rem / 32 < 2 ^ 64 := by c0_grind
                                    sym =>
                                      fstep; fstep
                                      · fstep
                                        ftactic =>
                                          try rw [show (268435456 : BitVec 64) -
                                            (1 : BitVec 64) = 268435455#64 from rfl]
                                        fsteps
                                        tactic =>
                                          repeat (first
                                            | rw [BitVec.toNat_ofNat] at hc
                                            | rw [Nat.mod_eq_of_lt hr32_lt64] at hc
                                            | rw [show BitVec.toNat
                                                (268435456 : BitVec 64) =
                                                bvDimacsBound from rfl] at hc)
                                          exact hJ2.val (bvDimacsBound - 1) m
                                            ⟨by unfold bvDimacsBound at *; c0_grind, rfl⟩
                                      · fsteps
                                        tactic =>
                                          repeat (first
                                            | rw [BitVec.toNat_ofNat] at hc
                                            | rw [Nat.mod_eq_of_lt hr32_lt64] at hc
                                            | rw [show BitVec.toNat
                                                (268435456 : BitVec 64) =
                                                bvDimacsBound from rfl] at hc)
                                          exact hJ2.val (rem / 32) m
                                            ⟨by unfold bvDimacsBound at *; c0_grind, rfl⟩

/-- Canonical `Func.wp` soundness proof for `bv_init_workspace` against `bvInitWorkspaceSpec`. -/
public theorem bv_init_workspace_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hCount : Γ.Has "bv_count_atoms" bvCountAtomsSpec)
    (hAigInit : Γ.Has "bv_aig_init" bvAigInitSpec) :
    bvInitWorkspaceSpec.Le (Func.wp Γ bv_init_workspace_body) := by
  rintro ⟨workBase, workBase', avail, progPtr, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, h_eq, hp, hprog_fit, hwb_fit, hm, hFits, hNotFits⟩
  subst workBase'
  have hm_reg : (region workBase avail.toNat ⋆ (bytes progPtr progBytes ⋆ R)) m := sep_ac hm
  obtain ⟨initBytes, hinit_len, hm_bytes⟩ := region_sep_elim hm_reg
  have hm_b : (bytes progPtr progBytes ⋆ bytes workBase initBytes ⋆ R) m := sep_ac hm_bytes
  refine bv_init_workspace_bytes_wp Γ hRead hCount hAigInit workBase avail progPtr progBytes
    initBytes vars cwords nodes prog R m Q X hp hprog_fit hwb_fit hinit_len hm_b ?_ ?_
  · intro hfc cfg hdr ab so aw ht lp m' hwb hav hoom hinv hm' _ _ _
    exact hFits hfc cfg hdr ab so aw ht lp m' hwb hav hoom hinv hm'
  · intro hnf
    exact (hNotFits hnf).2

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
