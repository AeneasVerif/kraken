/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# Sort, Symbol, Pool-Bound, and Bool-ID Table WP Proofs (`Cpc.Proofs.Validate.SortSym`)

Proves `<= std3` (`set_option framecalc.check true`) WP soundness for:
- `cpc_check_one_sort`
- `cpc_check_sort_table`
- `cpc_check_pool_lt`
- `cpc_check_one_sym`
- `cpc_check_sym_table`
- `cpc_check_bool_ids`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 0. Private Arithmetic, Loop, & Record-Load Helpers -/

private theorem len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)
private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_succ' b a ▸ Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem forall_lt_succ {P : Nat → Prop} {i : Nat}
    (hprev : ∀ k < i, P k) (hcur : P i) : ∀ k < i + 1, P k := fun k hk =>
  if hki : k = i then hki ▸ hcur else hprev k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki)
private theorem rec16_off_le {off idx len : Nat} (h : off + 16 * (idx + 1) ≤ len) :
    off + 16 * idx + 16 ≤ len := by rw [Nat.add_assoc, ← Nat.mul_succ]; exact h

private theorem wp_loop_same1 {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs} (μ : Val t1 → Nat) (Inv : Val t1 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x : Val t1),
      (∀ y, μ y < μ x → Inv y → J (y, ()) m) → Inv x →
      wp Γ Q X ((bodies (J, ())).get Member.here (x, ())) m)
    (hentry : ∀ (J : Cont [t1]), (∀ x, Inv x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_loop_vars1 μ (fun x ml => ml = m ∧ Inv x)
    (fun J x _ ih ⟨hm, hi⟩ => hm ▸ hbody J x (fun y hlt hi' => ih y m hlt ⟨rfl, hi'⟩) hi)
    (fun J hJ => hentry J fun x hi => hJ x m ⟨rfl, hi⟩)

private theorem ld_rec16_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {a : Arg Val i64}
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base bs ⋆ R) m)
    (hl : bs.length = 16) (hs : bs.take 4 = Int.toBytes 4 v.toInt)
    (ha : a.val = base) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm
  rw [bytes_prefix base bs 4 (by rw [hl]; decide) (by rw [hl]; decide), hs, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]; exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (by decide)

private theorem ld_rec16_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base bs ⋆ R) m)
    (hl : bs.length = 16) (hb : off + 4 ≤ 16)
    (hs : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (ha : a.val = base + BitVec.ofNat 64 off) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm
  rw [bytes_slice base bs off 4 (hl ▸ hb) (by rw [hl]; decide), hs, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]; exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (by decide)

private theorem rec_addr_eq (base : BitVec 64) (off : Nat) (idx : BitVec 32) :
    base + BitVec.ofNat 64 off + (BitVec.setWidth 64 idx <<< (4 : Nat)) =
      base + BitVec.ofNat 64 (off + 16 * idx.toNat) := by
  rw [cpc_bv32_idx_shl4_eq, ptr_add_ofNat_assoc]

/-! ## 1. Sort, Symbol, Pool, & Bool-ID WP Proofs -/

public theorem cpc_check_one_sort_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckOneSortSpec xs m Q X → Func.wp Γ cpc_check_one_sort_body xs m Q X := by
  rintro ⟨sortBase, idx, baseId, ⟨⟩⟩ m Q X ⟨base, bs, sortOff, R, hpre⟩
  have hsb := hpre.1; have hfit := hpre.2.1; have hbid := hpre.2.2.1
  have hlen := hpre.2.2.2.1; have hm := hpre.2.2.2.2.1; have hQ := hpre.2.2.2.2.2
  subst hsb
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let sr := sortRecAt bs (sortOff + 16 * idx.toNat)
  have hmSr := bytes_focus_sortRec (off := sortOff + 16 * idx.toNat)
    (rec16_off_le hlen) (len_le64 hfit) hm
  have haddr := rec_addr_eq base sortOff idx
  dsimp only [Func.wp, cpc_check_one_sort_body]; fsteps_straight
  refine ld_rec16_0 hmSr sr.toBytes_length sr.slice_self_id haddr ?_
  fsteps_straight; fguard_ok herr0 => hselfEq
  have hselfNat : sr.self_id.toNat = baseId.toNat + idx.toNat := by
    rw [hselfEq, BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hbid (by decide))]
  fsteps_straight
  refine ld_rec16_off 12 hmSr sr.toBytes_length (by decide) sr.slice_b
    (congrArg (· + 12#64) haddr) ?_
  fsteps_straight; fguard_ok herr0 => hb0; fsteps_straight
  refine ld_rec16_off 4 hmSr sr.toBytes_length (by decide) sr.slice_kind
    (congrArg (· + 4#64) haddr) ?_
  fsteps_straight
  refine ld_rec16_off 8 hmSr sr.toBytes_length (by decide) sr.slice_a
    (congrArg (· + 8#64) haddr) ?_
  fsteps_straight
  have hok : ∀ P : Prop, (P → sr.kind = 0#32 ∧ sr.a = 0#32 ∨ sr.kind = 1#32 ∧ sr.a = 0#32 ∨
      sr.kind = 3#32 ∧ 1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth ∨ sr.kind = 5#32) →
      P → Q (1#64, ()) m :=
    fun _ h hp => hQ 1#64 (Or.inr rfl) fun _ => ⟨hselfNat, hb0, h hp⟩
  fguard_split hk0 hk0n
  · fsteps_straight; fguard_split ha0 ha0n
    · fsteps_straight; exact hok _ (fun _ => Or.inl ⟨hk0, ha0⟩) trivial
    · fsteps_straight; exact herr0
  · fsteps_straight; fguard_split hk1 hk1n
    · fsteps_straight; fguard_split ha0 ha0n
      · fsteps_straight; exact hok _ (fun _ => Or.inr (Or.inl ⟨hk1, ha0⟩)) trivial
      · fsteps_straight; exact herr0
    · fsteps_straight; fguard_split hk3 hk3n
      · fsteps_straight; fguard_split haGe1 haLt1
        · fsteps_straight; fguard_split haLtMax haGeMax
          · fsteps_straight
            exact hok _ (fun _ => Or.inr (Or.inr (Or.inl ⟨hk3, haGe1, haLtMax⟩))) trivial
          · fsteps_straight; exact herr0
        · fsteps_straight; exact herr0
      · fsteps_straight; fguard_split hk5 hk5n
        · fsteps_straight; exact hok _ (fun _ => Or.inr (Or.inr (Or.inr hk5))) trivial
        · fsteps_straight; exact herr0

public theorem cpc_check_sort_table_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_sort" cpcCheckOneSortSpec) :
    ∀ xs m Q X, cpcCheckSortTableSpec xs m Q X →
      Func.wp Γ cpc_check_sort_table_body xs m Q X := by
  rintro ⟨sortBase, count, baseId, ⟨⟩⟩ m Q X ⟨base, bs, sortOff, R, hpre⟩
  have hsb := hpre.1; have hfit := hpre.2.1; have hbid := hpre.2.2.1
  have hlen := hpre.2.2.2.1; have hm := hpre.2.2.2.2.1; have hQ := hpre.2.2.2.2.2
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_check_sort_table_body]
  fsteps_straight
  refine wp_loop_same1 (fun i => count.toNat - i.toNat)
    (fun i => i.toNat ≤ count.toNat ∧ RawSortTableOk bs sortOff i.toNat baseId.toNat)
    (fun _ i ih hinv => ?_) (fun _ hJ => ?_)
  · fsteps_straight
    fguard_split hi_lt hi_ge
    · fsteps_straight
      have hs1 := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hi_lt count.isLt)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOne
      refine ⟨base, bs, sortOff, R, hsb, hfit, Nat.lt_trans (Nat.add_lt_add_left hi_lt _) hbid,
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hi_lt) sortOff) hlen, hm,
        fun r hr01 hr1 => ?_⟩
      fsteps_straight
      fguard_ok herr0 => hrNe
      fsteps_straight
      exact ih (i + (1 : Val i32)) (by rw [hs1]; exact sub_succ_lt hi_lt)
        ⟨hs1 ▸ hi_lt, hs1 ▸ forall_lt_succ hinv.2 (hr1 (hr01.resolve_left hrNe))⟩
    · fsteps_straight
      exact hQ 1#64 (Or.inr rfl) (fun _ => (Nat.le_antisymm hinv.1 hi_ge) ▸ hinv.2)
  · fsteps_straight
    exact hJ 0#32 ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

public theorem cpc_check_pool_lt_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcCheckPoolLtSpec xs m Q X → Func.wp Γ cpc_check_pool_lt_body xs m Q X := by
  rintro ⟨poolBase, off, count, bound, ⟨⟩⟩ m Q X ⟨base, bs, poolWordOff, R, hpre⟩
  have hpb := hpre.1; have hfit := hpre.2.1; have hlen := hpre.2.2.2.1
  have hm := hpre.2.2.2.2.1; have hQ := hpre.2.2.2.2.2
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_check_pool_lt_body]
  fsteps_straight
  refine wp_loop_same1 (fun j => count.toNat - j.toNat)
    (fun j => j.toNat ≤ count.toNat ∧ RawPoolLt bs (poolWordOff + off.toNat) j.toNat bound.toNat)
    (fun _ j ih hinv => ?_) (fun _ hJ => ?_)
  · fsteps_straight
    fguard_split hj_lt hj_ge
    · fsteps_straight
      have hs1 := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hj_lt count.isLt)
      have hidxEq := cpc_bv64_sw_add_toNat off j
      have hbnd : 4 * (poolWordOff + (BitVec.setWidth 64 off + BitVec.setWidth 64 j).toNat) + 4 ≤
          bs.length := by
        rw [hidxEq, ← Nat.add_assoc, ← Nat.mul_succ]
        exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hj_lt _)) hlen
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨base, bs, poolWordOff, R, hpb, hfit, hbnd, hm, ?_⟩
      rw [hidxEq, ← Nat.add_assoc]
      fsteps_straight
      fguard_ok herr0 => hwLtB
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs _)] at hwLtB
      fsteps_straight
      exact ih (j + (1 : Val i32)) (by rw [hs1]; exact sub_succ_lt hj_lt)
        ⟨hs1 ▸ hj_lt, hs1 ▸ forall_lt_succ hinv.2 hwLtB⟩
    · fsteps_straight
      exact hQ 1#64 (Or.inr rfl) (fun _ => (Nat.le_antisymm hinv.1 hj_ge) ▸ hinv.2)
  · fsteps_straight
    exact hJ 0#32 ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

public theorem cpc_check_one_sym_wp (Γ : Env)
    (hPool : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec) :
    ∀ xs m Q X, cpcCheckOneSymSpec xs m Q X → Func.wp Γ cpc_check_one_sym_body xs m Q X := by
  rintro ⟨symBase, idx, baseId, sortBound, poolBase, nPool, ⟨⟩⟩ m Q X
    ⟨base, bs, symOff, poolWordOff, R, hpre⟩
  have hsb := hpre.1; have hpb := hpre.2.1; have hfit := hpre.2.2.1
  have hbid := hpre.2.2.2.1; have hlenSym := hpre.2.2.2.2.1
  have hlenPool := hpre.2.2.2.2.2.1; have hm := hpre.2.2.2.2.2.2.1; have hQ := hpre.2.2.2.2.2.2.2
  subst hsb
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let yr := symRecAt bs (symOff + 16 * idx.toNat)
  have hmYr := bytes_focus_symRec (off := symOff + 16 * idx.toNat)
    (rec16_off_le hlenSym) (len_le64 hfit) hm
  have haddr := rec_addr_eq base symOff idx
  dsimp only [Func.wp, cpc_check_one_sym_body]; fsteps_straight
  refine ld_rec16_0 hmYr yr.toBytes_length yr.slice_self_id haddr ?_
  fsteps_straight; fguard_ok herr0 => hselfEq
  have hselfNat : yr.self_id.toNat = baseId.toNat + idx.toNat := by
    rw [hselfEq, BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hbid (by decide))]
  fsteps_straight
  refine ld_rec16_off 4 hmYr yr.toBytes_length (by decide) yr.slice_kind_arity
    (congrArg (· + 4#64) haddr) ?_
  fsteps_straight; fguard_ok herr0 => hkind0; fsteps_straight
  refine ld_rec16_off 4 hmYr yr.toBytes_length (by decide) yr.slice_kind_arity
    (congrArg (· + 4#64) haddr) ?_
  fsteps_straight
  refine ld_rec16_off 8 hmYr yr.toBytes_length (by decide) yr.slice_ret_sort
    (congrArg (· + 8#64) haddr) ?_
  fsteps_straight; fguard_ok herr0 => hretLt; fsteps_straight
  refine ld_rec16_off 12 hmYr yr.toBytes_length (by decide) yr.slice_arg_pool_off
    (congrArg (· + 12#64) haddr) ?_
  fsteps_straight; fguard_ok herr0 => hpoolSum
  rw [cpc_bv64_sw_add_toNat, bv32_setWidth64_toNat] at hpoolSum
  have harLt : (yr.kind_arity >>> 8).toNat < noneId.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.lt_trans yr.kind_arity.isLt (by decide))
  fsteps_straight
  refine ld_rec16_off 12 hmYr yr.toBytes_length (by decide) yr.slice_arg_pool_off
    (congrArg (· + 12#64) haddr) ?_
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPool
  refine ⟨base, bs, poolWordOff, R, hpb, hfit, Nat.le_of_lt harLt,
    Nat.add_assoc poolWordOff _ _ ▸
      Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hpoolSum poolWordOff)) hlenPool,
    hm, fun r hr01 hr1 => ?_⟩
  fsteps_straight; exact hQ r hr01 fun h1 => ⟨hselfNat, hkind0, hretLt, hpoolSum, hr1 h1⟩

public theorem cpc_check_sym_table_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_sym" cpcCheckOneSymSpec) :
    ∀ xs m Q X, cpcCheckSymTableSpec xs m Q X →
      Func.wp Γ cpc_check_sym_table_body xs m Q X := by
  rintro ⟨symBase, count, baseId, sortBound, poolBase, nPool, ⟨⟩⟩ m Q X
    ⟨base, bs, symOff, poolWordOff, R, hpre⟩
  have hsb := hpre.1; have hpb := hpre.2.1; have hfit := hpre.2.2.1
  have hbid := hpre.2.2.2.1; have hlenSym := hpre.2.2.2.2.1
  have hlenPool := hpre.2.2.2.2.2.1; have hm := hpre.2.2.2.2.2.2.1; have hQ := hpre.2.2.2.2.2.2.2
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_check_sym_table_body]
  fsteps_straight
  refine wp_loop_same1 (fun i => count.toNat - i.toNat)
    (fun i => i.toNat ≤ count.toNat ∧
      RawSymTableOk bs symOff i.toNat baseId.toNat sortBound.toNat poolWordOff nPool.toNat)
    (fun _ i ih hinv => ?_) (fun _ hJ => ?_)
  · fsteps_straight
    fguard_split hi_lt hi_ge
    · fsteps_straight
      have hs1 := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hi_lt count.isLt)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOne
      refine ⟨base, bs, symOff, poolWordOff, R, hsb, hpb, hfit,
        Nat.lt_trans (Nat.add_lt_add_left hi_lt _) hbid,
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hi_lt) symOff) hlenSym,
        hlenPool, hm, fun r hr01 hr1 => ?_⟩
      fsteps_straight
      fguard_ok herr0 => hrNe
      fsteps_straight
      exact ih (i + (1 : Val i32)) (by rw [hs1]; exact sub_succ_lt hi_lt)
        ⟨hs1 ▸ hi_lt, hs1 ▸ forall_lt_succ hinv.2 (hr1 (hr01.resolve_left hrNe))⟩
    · fsteps_straight
      exact hQ 1#64 (Or.inr rfl) (fun _ => (Nat.le_antisymm hinv.1 hi_ge) ▸ hinv.2)
  · fsteps_straight
    exact hJ 0#32 ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

public theorem cpc_check_bool_ids_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) :
    ∀ xs m Q X, cpcCheckBoolIdsSpec xs m Q X →
      Func.wp Γ cpc_check_bool_ids_body xs m Q X := by
  rintro ⟨in0Ptr, idsBase, count, nNodes, ⟨⟩⟩ m Q X ⟨in0, idsWordOff, R, hpre⟩
  have hdag := hpre.1; have hNodeSorts := hpre.2.1; have hnn := hpre.2.2.1
  have hidsBase := hpre.2.2.2.1; have hlen := hpre.2.2.2.2.2.1
  have hm := hpre.2.2.2.2.2.2.1; have hQ := hpre.2.2.2.2.2.2.2
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hfit : in0Ptr.toNat + in0.length < 2 ^ 64 := hdag.2.1
  dsimp only [Func.wp, cpc_check_bool_ids_body]
  fsteps_straight
  refine wp_loop_same1 (fun k => count.toNat - k.toNat)
    (fun k => k.toNat ≤ count.toNat ∧ RawBoolIdsOk in0 idsWordOff k.toNat nNodes.toNat)
    (fun _ k ih hinv => ?_) (fun _ hJ => ?_)
  · fsteps_straight
    fguard_split hk_lt hk_ge
    · fsteps_straight
      have hs1 := cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt hk_lt count.isLt)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      have hbnd : 4 * (idsWordOff + (BitVec.setWidth 64 k).toNat) + 4 ≤ in0.length := by
        rw [bv32_setWidth64_toNat, ← Nat.mul_succ]
        exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk_lt idsWordOff)) hlen
      refine ⟨in0Ptr, in0, idsWordOff, R, hidsBase, hfit, hbnd, hm, ?_⟩
      rw [bv32_setWidth64_toNat]
      let tid := u32AtBytes in0 (idsWordOff + k.toNat)
      have htidMod : (BitVec.ofNat 32 tid).toNat = tid := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt in0 _)]
      fsteps_straight
      fguard_ok herr0 => htidLt
      rw [htidMod] at htidLt
      have htidPh : tid < (probHdrAt in0).toWire.nNodes.toNat := hnn ▸ htidLt
      fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
      refine ⟨false, in0, [], R, hdag,
        by rw [htidMod]; simpa only [rawNodeBound, Bool.false_eq_true, ↓reduceIte] using htidPh,
        by rw [htidMod]
           simpa only [rawSortBound, Bool.false_eq_true, ↓reduceIte] using hNodeSorts tid htidPh,
        by simpa only [cpcBufs, Bool.false_eq_true, ↓reduceIte] using hm, ?_⟩
      rw [htidMod]
      fsteps_straight
      fguard_ok herr0 => hsp0
      fsteps_straight
      exact ih (k + (1 : Val i32)) (by rw [hs1]; exact sub_succ_lt hk_lt)
        ⟨hs1 ▸ hk_lt, hs1 ▸ forall_lt_succ hinv.2 ⟨htidLt, hsp0⟩⟩
    · fsteps_straight
      exact hQ 1#64 (Or.inr rfl) (fun _ => (Nat.le_antisymm hinv.1 hk_ge) ▸ hinv.2)
  · fsteps_straight
    exact hJ 0#32 ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
