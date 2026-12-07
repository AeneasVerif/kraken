/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1AsgnHelpers
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof for `kitten_assign` (`Proofs.Kitten.kitten_assign`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

local macro "ka_let_simp" : tactic => `(tactic|
  simp only [
    LeanQbe.T.op1_eq_mk, LeanQbe.T.op2_eq_mk, LeanQbe.T.op3_eq_mk,
    LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
    LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_neg_eq, LeanQbe.T.wp_let_and_eq,
    LeanQbe.T.wp_let_or_eq, LeanQbe.T.wp_let_xor_eq, LeanQbe.T.wp_let_not_eq,
    LeanQbe.T.wp_let_shl_eq, LeanQbe.T.wp_let_lshr_eq, LeanQbe.T.wp_let_ashr_eq,
    LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_let_select_eq, LeanQbe.T.wp_let_zext_eq,
    LeanQbe.T.wp_let_sext_eq, LeanQbe.T.wp_let_trunc_eq, LeanQbe.T.wp_let_ofBool_eq,
    LeanQbe.T.wp_jump, LeanQbe.T.wp_ret,
    LeanQbe.T.OpCode.eq, LeanQbe.T.OpCode.ne, LeanQbe.T.OpCode.ult, LeanQbe.T.OpCode.ule,
    LeanQbe.T.OpCode.ugt, LeanQbe.T.OpCode.uge, LeanQbe.T.OpCode.slt, LeanQbe.T.OpCode.sle,
    LeanQbe.T.OpCode.sgt, LeanQbe.T.OpCode.sge,
    LeanQbe.T.vals_nil, LeanQbe.T.vals_cons, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm,
    LeanQbe.T.Blocks.get_here, LeanQbe.T.Blocks.get_there,
    LeanQbe.T.Ty.hasFloat,
    LeanQbe.T.evalBits_eq_beq, LeanQbe.T.evalBits_ne_bne,
    LeanQbe.T.evalBits_ult_eq, LeanQbe.T.evalBits_ule_eq, LeanQbe.T.evalBits_ugt_eq,
    LeanQbe.T.evalBits_uge_eq, LeanQbe.T.evalBits_slt_eq, LeanQbe.T.evalBits_sle_eq,
    LeanQbe.T.evalBits_sgt_eq, LeanQbe.T.evalBits_sge_eq,
    LeanQbe.T.evalBool_eq_beq, LeanQbe.T.evalBool_ne_bne,
    LeanQbe.T.lift1, LeanQbe.T.lift2, LeanQbe.T.lift3, LeanQbe.T.liftCmp,
    cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
    BitVec.reduceToNat, BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.reduceAdd,
    BitVec.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLeDiff])

local macro "ka_let1" : tactic => `(tactic| first
  | refine FC.Head.head_wp_zext rfl (by decide) ?_
  | refine FC.Head.head_wp_sext rfl (by decide) ?_
  | refine FC.Head.head_wp_trunc rfl (by decide) ?_
  | refine FC.Head.head_wp_copy rfl ?_
  | refine FC.Head.head_wp_add rfl rfl ?_
  | refine FC.Head.head_wp_sub rfl rfl ?_
  | refine FC.Head.head_wp_mul rfl rfl ?_
  | refine FC.Head.head_wp_and rfl rfl ?_
  | refine FC.Head.head_wp_or rfl rfl ?_
  | refine FC.Head.head_wp_xor rfl rfl ?_
  | refine FC.Head.head_wp_shl_imm rfl rfl ?_
  | refine FC.Head.head_wp_lshr_imm rfl rfl ?_
  | refine FC.Head.head_wp_ashr_imm rfl rfl ?_
  | refine FC.Head.head_wp_shl rfl rfl ?_
  | refine FC.Head.head_wp_lshr rfl rfl ?_
  | refine FC.Head.head_wp_ashr rfl rfl ?_
  | refine FC.Head.head_wp_cmp_eq rfl rfl ?_
  | refine FC.Head.head_wp_cmp_ne rfl rfl ?_
  | refine FC.Head.head_wp_cmp_ult rfl rfl ?_
  | refine FC.Head.head_wp_cmp_ule rfl rfl ?_
  | refine FC.Head.head_wp_cmp_ugt rfl rfl ?_
  | refine FC.Head.head_wp_cmp_uge rfl rfl ?_
  | refine FC.Head.head_wp_cmp_slt rfl rfl ?_
  | refine FC.Head.head_wp_cmp_sle rfl rfl ?_
  | refine FC.Head.head_wp_cmp_sgt rfl rfl ?_
  | refine FC.Head.head_wp_cmp_sge rfl rfl ?_
  | refine FC.Head.head_wp_select rfl rfl rfl ?_
  | refine FC.Head.head_wp_ofBool rfl ?_
  | refine FC.Head.head_wp_neg rfl ?_
  | refine FC.Head.head_wp_not_bits rfl ?_
  | refine FC.Head.head_wp_not_bool rfl ?_
  | (rw [LeanQbe.T.wp_jump]; try dsimp only [LeanQbe.T.vals, LeanQbe.T.Blocks.get_here,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm]))

local macro "ka_cond_h " h:ident : tactic =>
  `(tactic| (try simp only [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, bv_c0,
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, Bool.not_eq_false,
    beq_iff_eq, bne_iff_ne, ne_eq] at $h:ident))

local macro "ka_arm" : tactic => `(tactic| (intro h; ka_cond_h h))

local macro "ka_fast_step" : tactic => `(tactic|
  first
  | ka_let1
  | ((refine wp_jnz_of ?_ ?_) <;> ka_arm))

local macro "ka_fast" : tactic => `(tactic| repeat ka_fast_step)

private def kaHideMem (P : Prop) : Prop := P

private theorem k1_asgn_after_ticks_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn tk' : BitVec 32} {nant : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    {arFin clOff' clSz' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m8 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32) (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hk0 : ks.lvl = 0#32) (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_nc : rsn.toNat < ks.nc.toNat)
    (hrsn_lits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    (hrsn_mem : lit.toNat ∈ kittenClauseLits ks rsn.toNat)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hna_le16k : nant.toNat ≤ 0xFFFF)
    (hal_na_lt : ks.alen.toNat + nant.toNat < E.acap)
    (harFin_len : arFin.length = E.acap)
    (harFin_pre : ∀ i < ks.alen.toNat, arFin[i]? = ks.arena[i]?)
    (harFin_ant : ∀ j < nant.toNat, (arFin[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (harFin_lit : arFin[ks.alen.toNat + nant.toNat]? = some lit)
    (hclOff_def : clOff' = ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat)))
    (hclSz_def : clSz' =
      ks.clSz.set ks.nc.toNat (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)))
    (hm8_u : (array (t := i32) kPtr (kittenHdrWords
      { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                ticks := tk', lvlArr := lvl0, vals := vals0,
                clOff := clOff', clSz := clSz', arena := arFin }) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
        k1AsgnUnitsRest E kPtr ks
          { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                    ticks := tk', lvlArr := lvl0, vals := vals0,
                    clOff := clOff', clSz := clSz', arena := arFin } R)) m8)
    {J2 : Cont [i32]}
    (hJ2 : ∀ ksL m', ksL.max_v = E.mv32 → K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc →
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksL R)))))) m' →
      J2 (ks.nc, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var E.mc32, ()) }
        fun p_121 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_121.fst, Arg.imm 4, ()) } fun p_122 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_122.fst, ()) }
        fun p_123 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.shl i32,
          args := (Arg.var E.mv32, Arg.imm 1, ()) } fun p_124 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_124.fst, ()) }
        fun p_125 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_125.fst, Arg.imm 4, ()) } fun p_126 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p_123.fst, Arg.var p_126.fst, ()) } fun p_127 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) } fun p_128 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_128.fst, Arg.imm 4, ()) } fun p_129 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_129.fst, ()) } fun p_130 =>
      Expr.load i32 (Arg.var p_130.fst) fun ld_9 =>
      Expr.group (sig := [[]])
        (fun _Js_3 => Blocks.cons (fun _p => Expr.jump J2 (Arg.var ks.nc, ())) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
            args := (Arg.var ld_9, Arg.var E.mv32, ()) } fun p_131 =>
        Expr.jnz (Arg.var p_131.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_9, ()) }
            fun p_132 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_132.fst, Arg.imm 4, ()) } fun p_133 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p_127.fst, Arg.var p_133.fst, ()) } fun p_134 =>
          Expr.store (Arg.var (t := i32) ks.nc) (Arg.var p_134.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
              fun p_135 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_135.fst, Arg.imm 4, ()) } fun p_136 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p_136.fst, ()) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var ld_9, Arg.imm 1, ()) } fun p_137 =>
            Expr.store (Arg.var p_137.fst) (Arg.var p.fst) (Expr.jump Js.fst ())))
          (Expr.jump Js.fst ()))
      m8 := by
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have h4b : i32.bytes = 4 := rfl
  obtain ⟨ksT, hksT_def⟩ : ∃ ksT : KittenState, ksT =
      { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                ticks := tk', lvlArr := lvl0, vals := vals0,
                clOff := clOff', clSz := clSz', arena := arFin } := ⟨_, rfl⟩
  rw [← hksT_def] at hm8_u
  have hkhT : (kittenHdrWords ksT).length = 32 := by
    rw [hksT_def]; exact kittenHdrWords_length hsh.hdrTail_len
  have h29 : (kittenHdrWords ksT)[29]'(by omega) = ks.hdrTail[4]?.getD 0#32 := by
    have ht : 4 < ks.hdrTail.length := by rw [hsh.hdrTail_len]; omega
    change ksT.hdrTail[4]'(by rw [hksT_def]; exact ht) = ks.hdrTail[4]?.getD 0#32
    simp only [hksT_def, List.getElem?_eq_getElem ht, Option.getD_some]
  have hptr_h29 : (Arg.var (t := i64) (kPtr + 29#64 * 4#64)).val =
      kPtr + BitVec.ofNat 64 (i32.bytes * 29) := rfl
  ka_let_simp
  refine wp_load_array (by decide) hptr_h29 (by omega) hm8_u ?_
  rw [h29]
  refine wp_join0 (fun m' => ∃ ksL : KittenState,
      ksL.max_v = E.mv32 ∧ K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc ∧
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksL R)))))) m')
    (fun _ m' ⟨ksL, hmvL, hmidL, hm'⟩ => by
      rw [Blocks.get_here]; exact hJ2 ksL m' hmvL hmidL hm')
    (fun J_nu hJ_nu => ?_)
  ka_fast
  · have hnu_lt : (ks.hdrTail[4]?.getD 0#32).toNat < E.mv32.toNat := ‹_›
    have hnu_mv : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV := by
      rwa [kittenSub_mv32_toNat hE] at hnu_lt
    have hnu_u_len : (ks.hdrTail[4]?.getD 0#32).toNat < ks.units.length := by
      rw [hsh.units_len]; exact hnu_mv
    have hptr_u_nu :
        (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oClSz) +
          BitVec.setWidth 64 E.mc32 * 4#64 +
          BitVec.setWidth 64 (E.mv32 <<< 1) * 4#64 +
          BitVec.setWidth 64 (ks.hdrTail[4]?.getD 0#32) * 4#64)).val =
        (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) +
          BitVec.ofNat 64 (i32.bytes * (ks.hdrTail[4]?.getD 0#32).toNat) := by
      have hnu_eq : BitVec.setWidth 64 (ks.hdrTail[4]?.getD 0#32) * 4 =
          BitVec.ofNat 64 (i32.bytes * (ks.hdrTail[4]?.getD 0#32).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [h4b]; have := hev.2.1
        simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      dsimp only [Arg.val]
      rw [show (4#64 : BitVec 64) = 4 from rfl, k1_ptr_units_step kPtr hE, hnu_eq]
    rw [k1_asgn_p1] at hm8_u
    refine wp_store_array (by decide) hptr_u_nu hnu_u_len hm8_u fun m9 hm9_u => ?_
    rw [k1_asgn_p1] at hm9_u
    dsimp only [Arg.val] at hm9_u
    ka_let_simp
    refine wp_store_array (by decide) hptr_h29 (by omega) hm9_u fun m10 hm10_u => ?_
    dsimp only [Arg.val] at hm10_u
    obtain ⟨units', hunits'_def⟩ : ∃ u, u = ks.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc :=
      ⟨_, rfl⟩
    obtain ⟨hdrT', hhdrT'_def⟩ : ∃ h, h = ks.hdrTail.set 4 (ks.hdrTail[4]?.getD 0#32 + 1#32) :=
      ⟨_, rfl⟩
    obtain ⟨ksL, hksL_def⟩ : ∃ ksL : KittenState, ksL =
        { ks with
          nc := ks.nc + 1#32
          alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1)
          ticks := tk'
          hdrTail := hdrT'
          clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat))
          clSz := ks.clSz.set ks.nc.toNat
            (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16))
          units := units'
          arena := arFin } := ⟨_, rfl⟩
    have hhdr_u : (kittenHdrWords ksT).set 29 (ks.hdrTail[4]?.getD 0#32 + 1) =
        kittenHdrWords ksL := by
      rw [hksT_def, k1_asgn_hdr_set29, show (1 : BitVec 32) = 1#32 from rfl, ← hhdrT'_def,
        hksL_def]
      rfl
    rw [hhdr_u, ← hunits'_def] at hm10_u
    have hm10_mid := k1_asgn_units_to_mid
      (by rw [hksT_def]) (by rw [hksT_def])
      (by rw [hksT_def, hksL_def, hclOff_def])
      (by rw [hksT_def, hksL_def, hclSz_def])
      (by rw [hksL_def]) (by rw [hksT_def, hksL_def])
      (by rw [hksT_def]; rfl) hm10_u
    have hmidL_raw := k1_asgn_mid_of_learn (kPtr := kPtr) (tk' := tk') hE hinv hsync hmv hlit hk0
      hrsn_ne hrsn_nc hrsn_lits hrsn_mem hnc_lt hna_le16k hal_na_lt
      harFin_len harFin_pre harFin_ant harFin_lit
      (by rw [hunits'_def, List.length_set, hsh.units_len])
      (by rw [hhdrT'_def, List.length_set, hsh.hdrTail_len])
      (fun i hi hne => by rw [hhdrT'_def, List.getElem?_set_ne hne.symm])
      (Or.inl ⟨hnu_mv, hunits'_def, hhdrT'_def⟩)
    have hmidL : K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc := by rw [hksL_def]; exact hmidL_raw
    have hmvL : ksL.max_v = E.mv32 := by rw [hksL_def]; exact hmv
    exact hJ_nu m10 ⟨ksL, hmvL, hmidL, hm10_mid⟩
  · have hnu_nlt : ¬ (ks.hdrTail[4]?.getD 0#32).toNat < E.mv32.toNat := ‹_›
    have hnu_nmv : ¬ (ks.hdrTail[4]?.getD 0#32).toNat < E.effV := by
      rwa [← kittenSub_mv32_toNat hE]
    obtain ⟨ksL, hksL_def⟩ : ∃ ksL : KittenState, ksL =
        { ks with
          nc := ks.nc + 1#32
          alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1)
          ticks := tk'
          hdrTail := ks.hdrTail
          clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat))
          clSz := ks.clSz.set ks.nc.toNat
            (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16))
          units := ks.units
          arena := arFin } := ⟨_, rfl⟩
    have hhdr_u : kittenHdrWords ksT = kittenHdrWords ksL := by
      rw [hksT_def, hksL_def]; rfl
    rw [hhdr_u] at hm8_u
    have hm8_mid := k1_asgn_units_to_mid
      (by rw [hksT_def]) (by rw [hksT_def])
      (by rw [hksT_def, hksL_def, hclOff_def])
      (by rw [hksT_def, hksL_def, hclSz_def])
      (by rw [hksL_def]) (by rw [hksT_def, hksL_def])
      (by rw [hksT_def]; rfl) hm8_u
    have hmidL_raw := k1_asgn_mid_of_learn (kPtr := kPtr) (tk' := tk') hE hinv hsync hmv hlit hk0
      hrsn_ne hrsn_nc hrsn_lits hrsn_mem hnc_lt hna_le16k hal_na_lt
      harFin_len harFin_pre harFin_ant harFin_lit
      hsh.units_len hsh.hdrTail_len (fun _ _ _ => rfl)
      (Or.inr ⟨hnu_nmv, rfl, rfl⟩)
    have hmidL : K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc := by rw [hksL_def]; exact hmidL_raw
    have hmvL : ksL.max_v = E.mv32 := by rw [hksL_def]; exact hmv
    exact hJ_nu m8 ⟨ksL, hmvL, hmidL, hm8_mid⟩

private theorem k1_asgn_post_while_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn nant : BitVec 32} {rsz : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {arFin : List (BitVec 32)}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32) (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hk0 : ks.lvl = 0#32) (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_nc : rsn.toNat < ks.nc.toNat)
    (hrsn_lits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    (hrsn_mem : lit.toNat ∈ kittenClauseLits ks rsn.toNat)
    (hlvl0_eq : lvl0 = ks.lvlArr.set (lit >>> 1).toNat ks.lvl)
    (hvals0_eq : vals0 = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hrsz_le16k : rsz.toNat ≤ 0x3FFF)
    (hna_le_rsz : nant.toNat ≤ rsz.toNat) (hal_na_lt : ks.alen.toNat + nant.toNat < E.acap)
    (harFin_len : arFin.length = E.acap)
    (harFin_pre : ∀ i < ks.alen.toNat, arFin[i]? = ks.arena[i]?)
    (harFin_ant : ∀ j < nant.toNat, (arFin[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (harFin_lit : arFin[ks.alen.toNat + nant.toNat]? = some lit)
    (hm3_l : (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arFin ⋆
            k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m3)
    {J2 : Cont [i32]}
    (hJ2 : ∀ ksL m', ksL.max_v = E.mv32 → K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc →
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksL R)))))) m' →
      J2 (ks.nc, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks.nc, ()) }
        fun p_100 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_100.fst, Arg.imm 4, ()) }
          fun p_101 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p_101.fst, ()) }
          fun p_102 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var ks.alen, Arg.var nant, ()) }
          fun p_103 =>
        Expr.store (Arg.var p_103.fst) (Arg.var p_102.fst)
          (Expr.group (sig := [[i32]])
            (fun _Js_2 => Blocks.cons (fun p_104 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks.nc, ()) }
                fun p_105 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_105.fst, Arg.imm 4, ()) } fun p_106 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args :=
                    (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_106.fst, ()) }
                fun p_107 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.or i32, args := (Arg.imm 1, Arg.imm 16384, ()) }
                fun p_108 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.shl i32,
                  args := (Arg.var p_104.fst, Arg.imm 16, ()) } fun p_109 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.or i32,
                  args := (Arg.var p_108.fst, Arg.var p_109.fst, ()) } fun p_110 =>
              Expr.store (Arg.var p_110.fst) (Arg.var p_107.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) }
                  fun p_111 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_111.fst, Arg.imm 4, ()) } fun p_112 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p_112.fst, ()) } fun p_113 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var ks.alen, Arg.var nant, ()) } fun p_114 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_114.fst, Arg.imm 1, ()) } fun p_115 =>
                Expr.store (Arg.var p_115.fst) (Arg.var p_113.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) }
                    fun p_116 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_116.fst, Arg.imm 4, ()) } fun p_117 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p_117.fst, ()) } fun p_118 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var ks.nc, Arg.imm 1, ()) } fun p_119 =>
                  Expr.store (Arg.var p_119.fst) (Arg.var p_118.fst)
                    (Expr.call (as := [i64, i64]) (bs := []) "kitten_add_ticks"
                      (Arg.var kPtr, Arg.imm 1, ()) fun _p_120 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var E.mc32, ()) }
                      fun p_121 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_121.fst, Arg.imm 4, ()) } fun p_122 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args :=
                          (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_122.fst, ()) }
                      fun p_123 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.shl i32,
                        args := (Arg.var E.mv32, Arg.imm 1, ()) } fun p_124 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_124.fst, ()) }
                      fun p_125 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_125.fst, Arg.imm 4, ()) } fun p_126 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_123.fst, Arg.var p_126.fst, ()) } fun p_127 =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
                      fun p_128 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_128.fst, Arg.imm 4, ()) } fun p_129 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var kPtr, Arg.var p_129.fst, ()) } fun p_130 =>
                    Expr.load i32 (Arg.var p_130.fst) fun ld_9 =>
                    Expr.group (sig := [[]])
                      (fun _Js_3 =>
                        Blocks.cons (fun _p => Expr.jump J2 (Arg.var ks.nc, ())) Blocks.nil)
                      fun Js =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                          args := (Arg.var ld_9, Arg.var E.mv32, ()) } fun p_131 =>
                      Expr.jnz (Arg.var p_131.fst)
                        (Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_9, ()) }
                          fun p_132 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_132.fst, Arg.imm 4, ()) } fun p_133 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_127.fst, Arg.var p_133.fst, ()) } fun p_134 =>
                        Expr.store (Arg.var (t := i32) ks.nc) (Arg.var p_134.fst)
                          (Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
                            fun p_135 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_135.fst, Arg.imm 4, ()) } fun p_136 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var kPtr, Arg.var p_136.fst, ()) } fun p =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var ld_9, Arg.imm 1, ()) } fun p_137 =>
                          Expr.store (Arg.var p_137.fst) (Arg.var p.fst) (Expr.jump Js.fst ())))
                        (Expr.jump Js.fst ()))))) Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                args := (Arg.var nant, Arg.imm 65535, ()) } fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 65535, ()))
              (Expr.jump Js.fst (Arg.var nant, ()))))
      m3 := by
  have hac_b := kittenSub_acap_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h4b : i32.bytes = 4 := rfl
  have hna_le16k : nant.toNat ≤ 0xFFFF := by omega
  have hnc_co_len : ks.nc.toNat < ks.clOff.length := by rw [hsh.clOff_len]; omega
  have hptr_co_nc :
      (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oClOff) +
        BitVec.setWidth 64 ks.nc * 4#64)).val =
      (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) +
        BitVec.ofNat 64 (i32.bytes * ks.nc.toNat) := by
    simp only [Arg.val, h4b]
    congr 1; apply BitVec.eq_of_toNat_eq
    have := hmc_b
    simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  ka_let_simp
  rw [k1_asgn_p1] at hm3_l
  refine wp_store_array (by decide) hptr_co_nc hnc_co_len hm3_l fun m4 hm4_l => ?_
  rw [k1_asgn_p1] at hm4_l
  dsimp only [Arg.val] at hm4_l
  obtain ⟨clOff', hclOff'_def⟩ : ∃ x, x = ks.clOff.set ks.nc.toNat
      (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat)) := ⟨_, rfl⟩
  have hclOff_eq_bv : ks.alen + nant = BitVec.ofNat 32 (ks.alen.toNat + nant.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := hcl.alen_le; unfold Ref.dimacsBound at hac_b
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hclOff_eq' : ks.clOff.set ks.nc.toNat (ks.alen + nant) = clOff' := by
    rw [hclOff'_def, hclOff_eq_bv]
  rw [hclOff_eq'] at hm4_l
  refine k1_wp_val_group (nant, ()) ?_ ?_
  · intro _
    rw [Blocks.get_here]
    ka_let_simp
    have hnc_csz_len : ks.nc.toNat < ks.clSz.length := by rw [hsh.clSz_len]; omega
    have hptr_csz_nc :
        (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oClSz) +
          BitVec.setWidth 64 ks.nc * 4#64)).val =
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) +
          BitVec.ofNat 64 (i32.bytes * ks.nc.toNat) := by
      simp only [Arg.val, h4b]
      congr 1; apply BitVec.eq_of_toNat_eq
      have := hmc_b
      simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [k1_asgn_p1 (X := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) clOff'),
      k1_asgn_p1] at hm4_l
    refine wp_store_array (by decide) hptr_csz_nc hnc_csz_len hm4_l fun m5 hm5_l => ?_
    rw [← k1_asgn_p1,
      ← k1_asgn_p1 (X := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) clOff')] at hm5_l
    dsimp only [Arg.val] at hm5_l
    have hcsz_eq_bv : ((1 : BitVec 32) ||| (16384 : BitVec 32) ||| nant <<< 16) =
        (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)) := by
      simp [BitVec.ofNat_toNat]
    obtain ⟨clSz', hclSz'_def⟩ : ∃ x, x = ks.clSz.set ks.nc.toNat
        (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)) := ⟨_, rfl⟩
    have hclSz_eq' :
        ks.clSz.set ks.nc.toNat ((1 : BitVec 32) ||| (16384 : BitVec 32) ||| nant <<< 16) =
        clSz' := by
      rw [hclSz'_def, hcsz_eq_bv]
    rw [hclSz_eq'] at hm5_l
    ka_let_simp
    have hptr_h13 : (Arg.var (t := i64) (kPtr + 13#64 * 4#64)).val =
        kPtr + BitVec.ofNat 64 (i32.bytes * 13) := rfl
    have hptr_h1 : (Arg.var (t := i64) (kPtr + 1#64 * 4#64)).val =
        kPtr + BitVec.ofNat 64 (i32.bytes * 1) := rfl
    refine wp_store_array (by decide) hptr_h13 (by omega) hm5_l fun m6 hm6_l => ?_
    dsimp only [Arg.val] at hm6_l
    ka_let_simp
    refine wp_store_array (by decide) hptr_h1 (by simp [hkh]) hm6_l fun m7 hm7_l => ?_
    dsimp only [Arg.val] at hm7_l
    obtain ⟨ksBT, hksBT_def⟩ : ∃ ksBT : KittenState, ksBT =
        { ks with
          nc := ks.nc + 1#32
          alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1)
          lvlArr := lvl0
          vals := vals0
          clOff := clOff'
          clSz := clSz'
          arena := arFin } := ⟨_, rfl⟩
    have hal1 : ks.alen + nant + (1 : BitVec 32) =
        BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1) := by
      rw [hclOff_eq_bv]
      apply BitVec.eq_of_toNat_eq
      have := hcl.alen_le; unfold Ref.dimacsBound at hac_b
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hhdrBT :
        ((kittenHdrWords ks).set 13 (ks.alen + nant + (1 : BitVec 32))).set 1
          (ks.nc + (1 : BitVec 32)) = kittenHdrWords ksBT := by
      rw [hal1, k1_asgn_hdr_set13_1, show (1 : BitVec 32) = 1#32 from rfl, hksBT_def]
      rfl
    rw [hhdrBT] at hm7_l
    have hm7_l' : (array (t := i32) kPtr (kittenHdrWords ksBT) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
              k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m7 := by
      rw [show ksBT.clOff = clOff' by rw [hksBT_def],
        show ksBT.clSz = clSz' by rw [hksBT_def],
        show ksBT.arena = arFin by rw [hksBT_def]]
      exact hm7_l
    have hm7_mem := k1_asgn_learn_to_mem (E := E) (kPtr := kPtr) (ks := ks) (ksBT := ksBT)
      (by rw [hksBT_def]) (by rw [hksBT_def]) (by rw [hksBT_def]) (by rw [hksBT_def])
      (by rw [hksBT_def]) (by rw [hksBT_def]) (by rw [hksBT_def]; rfl) hm7_l'
    clear hm7_l
    have hshBT : ksBT.ShapesOk E := by
      rw [hksBT_def]
      exact
        { hsh with
          lvlArr_len := by rw [hlvl0_eq]; simp [hsh.lvlArr_len]
          vals_len := by rw [hvals0_eq]; simp [hsh.vals_len]
          clOff_len := by rw [hclOff'_def, List.length_set, hsh.clOff_len]
          clSz_len := by rw [hclSz'_def, List.length_set, hsh.clSz_len]
          arena_len := harFin_len }
    refine wp_call_of_spec _ _ (hAddTicks (kPtr, 1#64, ()) _ _ _
      ⟨E, ksBT, R, hE, hshBT, hm7_mem, fun tk' m8 hm8_mem => ?_⟩)
    have hm8_u := k1_asgn_mem_to_units
      (by rw [hksBT_def]) (by rw [hksBT_def]) (by rw [hksBT_def]) hm8_mem
    clear hm8_mem
    rw [hksBT_def] at hm8_u
    exact k1_asgn_after_ticks_wp hE hinv hsync hmv hlit hk0 hrsn_ne hrsn_nc hrsn_lits hrsn_mem
      hnc_lt hna_le16k hal_na_lt harFin_len harFin_pre harFin_ant harFin_lit
      hclOff'_def hclSz'_def hm8_u hJ2
  · intro _ hJenc
    sym => fsteps_nogrp

/-- FrameCalc `Func.wp` proof for `kitten_assign`. -/
public theorem kitten_assign_wp (Γ : Env)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenAssignSpec args m Q X →
      Func.wp Γ kitten_assign_body args m Q X := by
  rintro ⟨kPtr, lit, rsn, ⟨⟩⟩ m Q X
    ⟨E, P, ks, R, hE, hinv, hsync, hmv, hlit, hte, hun, hlvl0, hdec, hrsn_or, hm, hQ⟩
  have hac_b := kittenSub_acap_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h21 : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[92 / 4]'(by omega) = E.mc32 := by
    change ks.max_cl = E.mc32
    rw [hcl.max_cl_eq, ← kittenSub_mc32_toNat hE]; simp
  have h2 : (kittenHdrWords ks)[8 / 4]'(by omega) = ks.lvl := rfl
  have h4 : (kittenHdrWords ks)[16 / 4]'(by omega) = ks.trl_end := rfl
  have hnv_le := hcl.nv_le
  have hv := k1_bv32_div2_lt hlit
  have hnl := k1_bv32_xor1_lt hlit
  have hne_nl : lit.toNat ≠ (lit ^^^ 1#32).toNat := by
    rw [k1_bv32_xor_1]
    rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;>
      (change lit.toNat ≠ lit.toNat ^^^ 1; omega)
  have hvals_len := hsh.vals_len
  have hlvl_len := hsh.lvlArr_len
  have hrsn_len := hsh.rsn_len
  have htrl_len := hsh.trl_len
  have hfl_len := hsh.flags_len
  have hptr_lvl' : kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
  have hptr_rsn := k1_ptr_rsn kPtr hE
  have hptr_trl := k1_ptr_trl kPtr hE
  have hptr_fl := k1_ptr_flags kPtr hE
  have hptr_vals := k1_ptr_vals kPtr hE
  unfold Func.wp kitten_assign_body
  have hm_pre := k1_asgn_mem_to_pre hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      simp only [h21, h23, h4, hptr_rsn, hptr_trl, hptr_fl, hptr_vals]
      rw [h2, hptr_lvl']
    fsteps_nogrp
    ftactic =>
      rename_i m3 pk1_0 pk1_0_h _ hm3 m2 pk1 pk1_h _ hm2 m1 pk pk_h _ hm1
      clear hm3 hm2
      clear_value m3 m2 m1
      clear m3 m2
      let lvl0 : List (BitVec 32) := ks.lvlArr.set (lit >>> 1).toNat ks.lvl
      let vals0 : List (BitVec 8) := (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8
      have hlvl0_eq : lvl0 = ks.lvlArr.set (lit >>> 1).toNat ks.lvl := rfl
      have hvals0_eq : vals0 = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8 := rfl
      have hpk_eq : pk = lvl0 := pk_h
      have hpk1_eq : pk1 = vals0 := by rw [pk1_h, pk1_0_h, hvals0_eq]
      rw [hpk_eq, hpk1_eq] at hm1
      clear_value lvl0 vals0
      refine wp_join_state1 (fun st : KittenState × BitVec 32 => st.2)
        (fun st m' => st.1.max_v = E.mv32 ∧
          K1AsgnMidOk E P kPtr ks st.1 lit rsn st.2 ∧
          (array (t := i32) kPtr (kittenHdrWords st.1) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                    (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                      k1AsgnTailMem E kPtr ks st.1 R)))))) m')
        ?_ ?_
      · intro J ⟨ksB, stored_rsn⟩ m' ⟨hmvB, hmid, hm'⟩
        rw [Blocks.get_here]
        exact k1_asgn_tail_wp hE hlit hte hun hmvB hlvl0_eq hvals0_eq hmid hm' hQ
      · intro J hJ
        have hm1_mid := k1_asgn_pre_to_mid hm1
        clear hm1
        have hmid_self := k1_asgn_mid_self (kPtr := kPtr) hE hinv hsync hmv hlvl0 hdec hrsn_or
        have hfb : ∀ m', (array (t := i32) kPtr (kittenHdrWords ks) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                    (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                      k1AsgnTailMem E kPtr ks ks R)))))) m' → J (rsn, ()) m' :=
          fun m' hm' => hJ (ks, rsn) m' ⟨hmv, hmid_self, hm'⟩
        have hfb_goal : J (rsn, ()) _ := hfb _ hm1_mid
        by_cases hk0 : ks.lvl = 0#32
        · by_cases hrsn_ne : rsn = 0xFFFFFFFF#32
          · sym =>
              fsteps_nogrp
              ftactic => exact hfb_goal
          · obtain ⟨hrsn_nc, hrsn_lits, hrsn_mem⟩ := hrsn_or.resolve_left hrsn_ne
            have hrsz_len : rsn.toNat < ks.clSz.length := by
              rw [hsh.clSz_len]; exact Nat.lt_of_lt_of_le hrsn_nc hcl.nc_le
            have hroff_len : rsn.toNat < ks.clOff.length := by
              rw [hsh.clOff_len]; exact Nat.lt_of_lt_of_le hrsn_nc hcl.nc_le
            have hptr_co := k1_asgn_ptr_cloff kPtr hE
            have hptr_csz := k1_ptr_clsz_step kPtr hE
            have hptr_ar := k1_ptr_arena_step kPtr hE
            have h1 : (kittenHdrWords ks)[4 / 4]'(by omega) = ks.nc := rfl
            have h13 : (kittenHdrWords ks)[52 / 4]'(by omega) = ks.alen := rfl
            have h14 : (kittenHdrWords ks)[56 / 4]'(by omega) = ks.acap := rfl
            have hm1_l := k1_asgn_to_learn hm1_mid
            clear hm1_mid
            refine FC.Head.head_wp_cmp_eq rfl rfl ?_
            refine wp_jnz_of ?_ (fun hne => absurd hk0 (by
              simp only [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm,
                beq_eq_false_iff_ne] at hne; exact hne))
            intro _
            refine FC.Head.head_wp_cmp_ne rfl rfl ?_
            refine wp_jnz_of ?_ (fun _ => by
              rw [LeanQbe.T.wp_jump]; dsimp only; exact hfb_goal)
            intro _
            change kaHideMem _ at hm1_l
            sym =>
              fsteps_nogrp
              ftactic =>
                dsimp only [kaHideMem] at hm1_l
                simp only [hptr_co, hptr_csz, hptr_ar]
              fsteps_nogrp
              ftactic =>
                refine wp_join_group J
                  (fun _ ⟨v, ⟨⟩⟩ m' hv => by rw [Blocks.get_here]; exact hv) ?_
                intro J1 hJ1
                have hfb_goal1 : J1 (rsn, ()) m1 := hJ1 _ _ hfb_goal
                refine FC.Head.head_wp_and rfl rfl ?_
                refine FC.Head.head_wp_cmp_ugt rfl rfl ?_
                refine wp_jnz_of ?_ (fun _ => by
                  rw [LeanQbe.T.wp_jump]; dsimp only; exact hfb_goal1)
                intro h; ka_cond_h h
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group J1
                      (fun _ ⟨v, ⟨⟩⟩ m' hv => by rw [Blocks.get_here]; exact hv) ?_
                    intro J2 hJ2
                    have hfb_goal2 : J2 (rsn, ()) m1 := hJ2 _ _ hfb_goal1
                    refine FC.Head.head_wp_cmp_ult rfl rfl ?_
                    refine wp_jnz_of ?_ (fun _ => by
                      rw [LeanQbe.T.wp_jump]; dsimp only; exact hfb_goal2)
                    intro h_mc; ka_cond_h h_mc
                    refine FC.Head.head_wp_add rfl rfl ?_
                    refine FC.Head.head_wp_add rfl rfl ?_
                    refine FC.Head.head_wp_cmp_ule rfl rfl ?_
                    refine wp_jnz_of ?_ (fun _ => by
                      rw [LeanQbe.T.wp_jump]; dsimp only; exact hfb_goal2)
                    intro h_al; ka_cond_h h_al
                    refine FC.Head.head_wp_add rfl rfl ?_
                    refine FC.Head.head_wp_zext rfl (by decide) ?_
                    refine FC.Head.head_wp_mul rfl rfl ?_
                    refine FC.Head.head_wp_add rfl rfl ?_
                    dsimp only [Arg.val]
                    simp only [h1, h13, h14] at *
                    refine ?_
                    ·
                          let rsz_raw : BitVec 32 := ks.clSz[rsn.toNat]
                          let rsz : BitVec 32 := rsz_raw &&& 16383#32
                          let roff : BitVec 32 := ks.clOff[rsn.toNat]
                          have hrsz_raw : ks.clSz[rsn.toNat]?.getD 0#32 = rsz_raw := by
                            rw [List.getElem?_eq_getElem hrsz_len, Option.getD_some]
                          have hrsz_eq : rsz.toNat = kittenClauseSize ks rsn.toNat := by
                            dsimp only [rsz]; unfold kittenClauseSize; rw [hrsz_raw]
                          have hroff_eq : roff.toNat = kittenClauseOff ks rsn.toNat := by
                            unfold kittenClauseOff
                            rw [List.getElem?_eq_getElem hroff_len, Option.getD_some]
                          have hgt1 :
                              BitVec.toNat 1 < (ks.clSz[rsn.toNat] &&& 16383#32).toNat := ‹_›
                          have hmc_cond : ks.nc.toNat < E.mc32.toNat := ‹_›
                          have hal_cond :
                              (ks.alen.toNat + (ks.clSz[rsn.toNat] &&& 16383#32).toNat +
                                BitVec.toNat 1) % 2^32 ≤ ks.acap.toNat := ‹_›
                          have hrsz_gt1 : 1 < rsz.toNat := hgt1
                          have hrsz_le16k : rsz.toNat ≤ 0x3FFF := by
                            dsimp only [rsz]; rw [BitVec.toNat_and]
                            exact Nat.le_trans Nat.and_le_right (by decide)
                          have hnc_lt : ks.nc.toNat < E.maxCl := by
                            have : ks.nc.toNat < E.mc32.toNat := hmc_cond
                            rwa [kittenSub_mc32_toNat hE] at this
                          have hacap_eq : ks.acap.toNat = E.acap := by
                            rw [hcl.acap_eq, BitVec.toNat_ofNat]
                            exact Nat.mod_eq_of_lt (by unfold Ref.dimacsBound at hac_b; omega)
                          have hal_rsz_le : ks.alen.toNat + rsz.toNat + 1 ≤ E.acap := by
                            have hsum_le :
                                (ks.alen.toNat + rsz.toNat + 1) % 2 ^ 32 ≤ ks.acap.toNat :=
                              hal_cond
                            rw [hacap_eq] at hsum_le
                            have := hcl.alen_le
                            have hlt2 : ks.alen.toNat + rsz.toNat + 1 < 2 ^ 32 := by
                              unfold Ref.dimacsBound at hac_b; omega
                            rwa [Nat.mod_eq_of_lt hlt2] at hsum_le
                          have har_len0 : ks.alen.toNat < ks.arena.length := by
                            rw [hsh.arena_len]; omega
                          have hptr_ar0 := k1_asgn_ptr_off (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                            (idx := ks.alen + 0) (n := ks.alen.toNat)
                            (congrArg BitVec.toNat (BitVec.add_zero ks.alen))
                            (by have := hcl.alen_le; unfold Ref.dimacsBound at hac_b; omega)
                          rw [k1_asgn_p3] at hm1_l
                          refine wp_store_array (by decide) hptr_ar0 har_len0 hm1_l
                            fun m_ar0 hm_ar0 => ?_
                          rw [← k1_asgn_p3] at hm_ar0
                          have hm_w := k1_asgn_learn_to_while hm_ar0
                          dsimp only [Arg.val] at hm_w
                          clear hm_ar0
                          t_wp_unfold
                          let ar0 := ks.arena.set ks.alen.toNat rsn
                          have har0_inv := k1_asgn_ar0_inv (roff := roff) (rsz := rsz)
                            (lit := lit) hsh.arena_len har_len0 hrsn_nc hm_w
                          refine wp_while_state (ts := [i32, i32])
                            (α := BitVec 32 × BitVec 32 × List (BitVec 32))
                            (fun st => (st.1, (st.2.1, ())))
                            (fun st => rsz.toNat - st.2.1.toNat)
                            (K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit) ?_ ?_
                          · intro L2 hL2
                            exact wp_jump_state (proj := fun st => (st.1, (st.2.1, ())))
                              (1#32, 0#32, ar0) rfl (hL2 (1#32, 0#32, ar0) m_ar0 har0_inv)
                          · rintro L2 ⟨nant, ri, ar'⟩ m2 hInv ih
                            rw [Blocks.get_here]
                            obtain ⟨hri_le, hna_ge, hna_le, hseen_w, har'_len, har'_pre,
                              har'_ant, hm2_w⟩ := hInv
                            dsimp only at hri_le hna_ge hna_le hseen_w har'_len har'_pre
                            dsimp only at har'_ant hm2_w
                            refine FC.Head.head_wp_cmp_ult rfl rfl ?_
                            refine wp_jnz_of (fun h_ri => ?_) (fun h_nri => ?_)
                            · ka_cond_h h_ri
                              refine FC.Head.head_wp_add rfl rfl ?_
                              refine FC.Head.head_wp_zext rfl (by decide) ?_
                              refine FC.Head.head_wp_mul rfl rfl ?_
                              refine FC.Head.head_wp_add rfl rfl ?_
                              dsimp only [Arg.val]
                              have hri_lt_n : ri.toNat < rsz.toNat := ‹_›
                              have hcl_wf_r := hcl.cl_wf rsn.toNat hrsn_nc
                              have hri_32 : roff.toNat + ri.toNat < 2 ^ 32 := by
                                unfold Ref.dimacsBound at hac_b; omega
                              have hro_ri_len : (roff + ri).toNat < ar'.length := by
                                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hri_32, har'_len]
                                omega
                              have hptr_ro_ri :=
                                k1_asgn_ptr_off (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                                  (idx := roff + ri) rfl (by
                                    have : (roff + ri).toNat < E.acap := by
                                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hri_32]; omega
                                    unfold Ref.dimacsBound at hac_b; omega)
                              rw [k1_asgn_p1] at hm2_w
                              refine wp_load_array (by decide) hptr_ro_ri hro_ri_len hm2_w ?_
                              rw [k1_asgn_p1] at hm2_w
                              let ol := ar'[(roff + ri).toNat]'hro_ri_len
                              have hol_eq_ar : ol = ks.arena[roff.toNat + ri.toNat]?.getD 0#32 := by
                                have hidx : (roff + ri).toNat = roff.toNat + ri.toNat := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hri_32]
                                have hlt_al : (roff + ri).toNat < ks.alen.toNat := by omega
                                have := har'_pre (roff + ri).toNat hlt_al
                                rw [List.getElem?_eq_getElem hro_ri_len] at this
                                rw [← hidx]; dsimp only [ol]
                                rw [← this, Option.getD_some]
                              have hol_eq : ol =
                                  ks.arena[kittenClauseOff ks rsn.toNat + ri.toNat]?.getD 0#32 := by
                                rw [← hroff_eq]; exact hol_eq_ar
                              have hri1_eq : (ri + 1#32).toNat = ri.toNat + 1 := by
                                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine wp_join_group
                                (fun (p : BitVec 32 × PUnit) m3 =>
                                  ∃ ar'', K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit
                                    (p.1, ri + 1#32, ar'') m3)
                                (fun _ ⟨na', ⟨⟩⟩ m3 ⟨ar'', hInv'⟩ => by
                                  rw [Blocks.get_here]
                                  refine FC.Head.head_wp_add rfl rfl ?_
                                  rw [LeanQbe.T.wp_jump]; dsimp only
                                  exact ih (na', ri + 1#32, ar'') m3
                                    (by dsimp only; rw [hri1_eq]; omega) hInv')
                                (fun J_in hJ_in => ?_)
                              refine FC.Head.head_wp_cmp_ne rfl rfl ?_
                              refine wp_jnz_of ?_ (fun _ => by
                                rw [LeanQbe.T.wp_jump]; dsimp only
                                refine hJ_in (nant, ()) m2 ⟨ar',
                                  by dsimp only; rw [hri1_eq]; exact hri_lt_n,
                                  hna_ge, by dsimp only; rw [hri1_eq]; omega,
                                  fun _ => by dsimp only; rw [hri1_eq]; omega,
                                  har'_len, har'_pre, har'_ant, hm2_w⟩)
                              intro h_ol; ka_cond_h h_ol
                              refine FC.Head.head_wp_lshr_imm rfl rfl ?_
                              refine FC.Head.head_wp_zext rfl (by decide) ?_
                              refine FC.Head.head_wp_mul rfl rfl ?_
                              refine FC.Head.head_wp_add rfl rfl ?_
                              dsimp only [Arg.val]
                              refine ?_
                              ·
                                have hol_ne' : ol ≠ lit := ‹_›
                                obtain ⟨hol_lt, hol_rsn_len, hol_rsn_nc⟩ :=
                                  k1_asgn_orsn_ok hE hinv hsync hmv hrsn_nc hrsn_lits
                                    (by rw [← hrsz_eq]; exact hri_lt_n) hol_eq hol_ne'
                                have hptr_orsn :=
                                  k1_asgn_ptr_off (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
                                    (idx := ol >>> 1) rfl (by
                                      have := hcl.nv_le; have := hev.2.1
                                      have := k1_bv32_div2_lt hol_lt; omega)
                                refine wp_load_array (by decide) hptr_orsn hol_rsn_len hm2_w ?_
                                let orsn := ks.rsn[(ol >>> 1).toNat]'hol_rsn_len
                                have horsn_get :
                                    ks.rsn[(ol >>> 1).toNat]?.getD 0xFFFFFFFF#32 = orsn := by
                                  rw [List.getElem?_eq_getElem hol_rsn_len, Option.getD_some]
                                have hkeep := k1_asgn_keep_inv hri_lt_n hna_ge hna_le hseen_w
                                  har'_len har'_pre har'_ant hm2_w hol_eq_ar hol_ne' hri1_eq
                                refine wp_join_group
                                  (fun (p : BitVec 32 × PUnit) m3 =>
                                    ∃ ar'', K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit
                                      (p.1, ri + 1#32, ar'') m3)
                                  (fun _ ⟨na', ⟨⟩⟩ m3 ⟨ar'', hInv'⟩ => by
                                    rw [Blocks.get_here]; exact hJ_in (na', ()) m3 ⟨ar'', hInv'⟩)
                                  (fun J_or hJ_or => ?_)
                                refine FC.Head.head_wp_cmp_ne rfl rfl ?_
                                refine wp_jnz_of ?_ (fun _ => by
                                  rw [LeanQbe.T.wp_jump]; dsimp only
                                  exact hJ_or (nant, ()) m2 hkeep)
                                intro h_one; ka_cond_h h_one
                                refine FC.Head.head_wp_add rfl rfl ?_
                                refine FC.Head.head_wp_add rfl rfl ?_
                                refine FC.Head.head_wp_cmp_ult rfl rfl ?_
                                refine wp_jnz_of ?_ (fun _ => by
                                  rw [LeanQbe.T.wp_jump]; dsimp only
                                  exact hJ_or (nant, ()) m2 hkeep)
                                intro h_na; ka_cond_h h_na
                                refine FC.Head.head_wp_add rfl rfl ?_
                                refine FC.Head.head_wp_zext rfl (by decide) ?_
                                refine FC.Head.head_wp_mul rfl rfl ?_
                                refine FC.Head.head_wp_add rfl rfl ?_
                                dsimp only [Arg.val]
                                refine ?_
                                ·
                                  have horsn_ne : orsn ≠ 0xFFFFFFFF#32 := ‹_›
                                  have hal_na_lt :
                                      (ks.alen.toNat + nant.toNat + BitVec.toNat 1) % 2^32 <
                                      ks.acap.toNat := ‹_›
                                  have horsn_nc : orsn.toNat < ks.nc.toNat := by
                                    rw [horsn_get] at hol_rsn_nc
                                    exact hol_rsn_nc horsn_ne
                                  have hna_sum_lt : ks.alen.toNat + nant.toNat + 1 < E.acap := by
                                    have hlt_a : (ks.alen.toNat + nant.toNat + 1) % 2 ^ 32 <
                                        ks.acap.toNat := hal_na_lt
                                    rw [hacap_eq] at hlt_a
                                    have hlt32 : ks.alen.toNat + nant.toNat + 1 < 2 ^ 32 := by
                                      have := hcl.alen_le; unfold Ref.dimacsBound at hac_b; omega
                                    rwa [Nat.mod_eq_of_lt hlt32] at hlt_a
                                  have hna_idx_lt : (ks.alen + nant).toNat < ar'.length := by
                                    rw [har'_len, BitVec.toNat_add]
                                    have hlt32 : ks.alen.toNat + nant.toNat < 2 ^ 32 := by
                                      unfold Ref.dimacsBound at hac_b; omega
                                    rw [Nat.mod_eq_of_lt hlt32]; omega
                                  have hptr_al_na :=
                                    k1_asgn_ptr_off (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                                      (idx := ks.alen + nant) rfl (by
                                        have : (ks.alen + nant).toNat < E.acap := by
                                          rw [← har'_len]; exact hna_idx_lt
                                        unfold Ref.dimacsBound at hac_b; omega)
                                  rw [k1_asgn_p1] at hm2_w
                                  refine wp_store_array (by decide) hptr_al_na hna_idx_lt hm2_w
                                    fun m3 hm3_w => ?_
                                  rw [k1_asgn_p1] at hm3_w
                                  dsimp only [Arg.val] at hm3_w
                                  have hal_na_eq :
                                      (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat := by
                                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
                                      unfold Ref.dimacsBound at hac_b; omega)]
                                  have hna1_eq : (nant + 1#32).toNat = nant.toNat + 1 := by
                                    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by omega)]
                                  exact hJ_or (nant + 1#32, ()) m3 (k1_asgn_push_inv hri_lt_n hna_ge
                                    hna_le hseen_w har'_len har'_pre har'_ant hm3_w hri1_eq hna1_eq
                                    hal_na_eq hna_idx_lt hol_eq_ar hol_ne' horsn_nc)
                            · ka_cond_h h_nri
                              refine FC.Head.head_wp_add rfl rfl ?_
                              refine FC.Head.head_wp_zext rfl (by decide) ?_
                              refine FC.Head.head_wp_mul rfl rfl ?_
                              refine FC.Head.head_wp_add rfl rfl ?_
                              dsimp only [Arg.val]
                              have hri_nlt : ¬ ri.toNat < rsz.toNat := ‹_›
                              have hri_eq : ri = rsz := BitVec.eq_of_toNat_eq (by omega)
                              obtain ⟨k_lit, hk_lit_lt, hk_lit_eq⟩ := k1_asgn_seen_of_mem hrsn_mem
                              rw [← hrsz_eq, ← hri_eq] at hk_lit_lt
                              rw [← hroff_eq] at hk_lit_eq
                              have hna_le_rsz : nant.toNat ≤ rsz.toNat := by
                                have := hseen_w ⟨k_lit, hk_lit_lt, hk_lit_eq⟩; omega
                              have hal_na_lt : ks.alen.toNat + nant.toNat < ar'.length := by
                                rw [har'_len]; omega
                              have hal_na_idx :
                                  (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat := by
                                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
                                  unfold Ref.dimacsBound at hac_b; omega)]
                              have hptr_ar_lit :=
                                k1_asgn_ptr_off (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                                  hal_na_idx (by unfold Ref.dimacsBound at hac_b; omega)
                              rw [k1_asgn_p1] at hm2_w
                              refine wp_store_array (by decide) hptr_ar_lit hal_na_lt hm2_w
                                fun m3 hm3_w => ?_
                              rw [k1_asgn_p1] at hm3_w
                              dsimp only [Arg.val] at hm3_w
                              have hm3_l := k1_asgn_while_to_learn hm3_w
                              clear hm3_w
                              let arFin := ar'.set (ks.alen.toNat + nant.toNat) lit
                              have harFin_len : arFin.length = E.acap := by
                                simp [arFin, har'_len]
                              have harFin_pre : ∀ i < ks.alen.toNat, arFin[i]? = ks.arena[i]? :=
                                fun i hi => by
                                  dsimp only [arFin]; rw [List.getElem?_set_ne (by omega)]
                                  exact har'_pre i hi
                              have harFin_ant : ∀ j < nant.toNat,
                                  (arFin[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat :=
                                fun j hj => by
                                  dsimp only [arFin]; rw [List.getElem?_set_ne (by omega)]
                                  exact har'_ant j hj
                              have harFin_lit : arFin[ks.alen.toNat + nant.toNat]? = some lit := by
                                dsimp only [arFin]; exact List.getElem?_set_self hal_na_lt
                              exact k1_asgn_post_while_wp hAddTicks hE hinv hsync hmv hlit hk0
                                hrsn_ne hrsn_nc hrsn_lits hrsn_mem hlvl0_eq hvals0_eq hnc_lt
                                hrsz_le16k hna_le_rsz (by rw [← har'_len]; exact hal_na_lt)
                                harFin_len harFin_pre harFin_ant harFin_lit hm3_l
                                (fun ksL m' hmvL hmidL hmL =>
                                  hJ2 _ _ (hJ1 _ _ (hJ (ksL, ks.nc) _ ⟨hmvL, hmidL, hmL⟩)))
        · sym =>
            fsteps_nogrp
            ftactic => exact hfb_goal

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
